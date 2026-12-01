/* Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
   SPDX-License-Identifier: MIT */

package isabelle.assistant

import isabelle._
import org.gjt.sp.jedit.View

/** Converts apply-style proofs to structured Isar via LLM, with optional I/Q
  * verification and retry.
  */
object RefactorAction {

  private val refactorSchema = StructuredResponseSchema(
    "return_code", "Return the refactored Isar proof code",
    """{"type":"object","properties":{"code":{"type":"string"}},"required":["code"]}"""
  )

  /** Chat command handler: refactor selected proof text. */
  def chatRefactor(view: View): Unit = {
    Option(view.getTextArea.getSelectedText)
      .map(_.trim)
      .filter(_.nonEmpty) match {
      case Some(selectedText) => refactor(view, selectedText)
      case None               => ChatAction.addResponse("Please select proof text to refactor.")
    }
  }

  def refactor(view: View, proofText: String): Unit = {
    ChatAction.addMessage(ChatAction.User, ":refactor selection")
    AssistantDockable.showConversation(ChatAction.getHistory)

    AssistantDockable.setBadge(VerificationBadge.Verifying)

    // Fork immediately to avoid blocking EDT on I/Q MCP calls
    val _ = Isabelle_Thread.fork(name = "assistant-refactor") {
      // Capture buffer and offset on background thread
      val buffer = view.getBuffer
      val offset = view.getTextArea.getCaretPosition
      
      // These I/Q MCP calls are now on background thread (not EDT)
      val goalState = GoalExtractor.getGoalState(buffer, offset)
      val hasCommand =
        CommandExtractor.getCommandAtOffset(buffer, offset).isDefined
      val canVerify = IQAvailable.isAvailable && hasCommand
      try {
        val bundle =
          ProofContextSupport.collect(
            view,
            offset,
            goalState,
            includeDefinitions = true
          )
        val subs = buildPromptSubstitutions(proofText, goalState, bundle)

        val prompt = PromptLoader.load("refactor_to_isar.md", subs)
        val args = BedrockClient.invokeInContextStructured(prompt, refactorSchema)
        val code = ResponseParser.toolValueToString(args.getOrElse("code", ResponseParser.NullValue))

        if (canVerify) {
          val invokeAndExtract: String => String = { retryPrompt =>
            val retryArgs =
              BedrockClient.invokeNoCacheStructured(retryPrompt, refactorSchema)
            ResponseParser.toolValueToString(
              retryArgs.getOrElse("code", ResponseParser.NullValue)
            )
          }
          GUI_Thread.later {
            VerifyWithRetry.verify(
              view,
              code,
              code,
              1,
              retryPrompt = (failed, error) =>
                PromptLoader.load(
                  "refactor_to_isar_retry.md",
                  buildPromptSubstitutions(
                    proofText,
                    goalState,
                    bundle,
                    Map("failed_attempt" -> failed, "error" -> error)
                  )
                ),
              invokeAndExtract = invokeAndExtract,
              showResult = (resp, badge) => showResult(view, resp, badge)
            )
          }
        } else {
          GUI_Thread.later {
            showResult(view, code, VerificationBadge.Unverified)
          }
        }
      } catch {
        case ex: Exception =>
          GUI_Thread.later {
            AssistantDockable.setStatus("Error: " + ex.getMessage)
            GUI.error_dialog(
              title = "Refactor Error",
              message = Seq(ex.getMessage),
              parent = Some(view)
            )
          }
      }
    }
  }

  private def showResult(
      view: View,
      code: String,
      badge: VerificationBadge.BadgeType
  ): Unit = {
    AssistantDockable.setBadge(badge)
    AssistantDockable.respondInChat(
      "Refactored to Isar:",
      Some(
        (
          code,
          () => {
            view.getBuffer.insert(view.getTextArea.getCaretPosition, code)
          }
        )
      )
    )
    AssistantDockable.setStatus(AssistantConstants.STATUS_READY)
  }

  private[assistant] def buildPromptSubstitutions(
      proofText: String,
      goalState: Option[String],
      bundle: ProofContextSupport.ContextBundle,
      extra: Map[String, String] = Map.empty
  ): Map[String, String] =
    Map("proof" -> proofText) ++
      goalState.map("goal_state" -> _) ++
      bundle.localFactsOpt.map("local_facts" -> _) ++
      bundle.relevantTheoremsOpt.map("relevant_theorems" -> _) ++
      bundle.definitionsOpt.map("context" -> _) ++
      extra
}
