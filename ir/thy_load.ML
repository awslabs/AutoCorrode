(* Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
   SPDX-License-Identifier: MIT *)

(* Runtime theory loading for I/R.

   Isabelle2026 dismantled structure Thy_Info.  Theory loading now happens exclusively on the
   Isabelle/Scala side (protocol command "build_session"), so Thy_Info.use_theories has no
   Isabelle/ML replacement: Build.use_thy and Build.build_theories exist but are not exported,
   and Build.use_thy consumes a Resources.thy record that Scala decodes from its own session
   structures.

   This module reinstates just enough of the old loader for Ir.load_theory, built only from
   operations Isabelle still exports.  Loaded theories are kept in a table of our own, because
   Build's theory graph is private (commit_thy / change_thys are not in the BUILD signature), so
   a theory we load here will never appear in Build.get_theory.  The lookup operations below
   therefore consult our table first and fall back to Build.

   Provenance:
     - check_thy  ported from Isabelle2025-2 Pure/Build/resources.ML (removed in Isabelle2026)
     - require    ported from Isabelle2025-2 Pure/Thy/thy_info.ML (require_thys/require_thy),
                  with depth-first traversal and a graph of dependencies loaded at runtime
     - eval_thy   ported from Isabelle2026 Pure/Build/build.ML, which is already written against
                  the new parse_spans / begin_theory / Toplevel.init interfaces
*)

signature THY_LOAD =
sig
  val defined_theory: string -> bool
  val get_theory: string -> theory
  val get_theory_segments: string -> Document_Output.segment list
  val all_theories: unit -> string list
  val use_theories: string list -> string list
end;

structure Thy_Load: THY_LOAD =
struct

(** theories loaded at runtime, keyed by fully qualified name **)

type entry =
 {thy: theory, segments: Document_Output.segment list, file: Path.T, source: string};

val loaded = Synchronized.var "Thy_Load.loaded" (String_Graph.empty: entry String_Graph.T);

fun lookup name = try (String_Graph.get_node (Synchronized.value loaded)) name;

fun defined_theory name = is_some (lookup name) orelse Build.defined_theory name;

fun get_theory name =
  (case lookup name of
    SOME entry => #thy entry
  | NONE => Build.get_theory name);

fun get_theory_segments name =
  (case lookup name of
    SOME entry => #segments entry
  | NONE => Build.get_theory_segments name);

fun all_theories () =
  sort_distinct string_ord (String_Graph.keys (Synchronized.value loaded) @ Build.all_theories ());

fun invalidate name = Synchronized.change loaded (fn graph =>
  if String_Graph.defined graph name then
    fold String_Graph.del_node (String_Graph.all_succs graph [name]) graph
  else graph);


(** read a theory file and its header **)

fun check_thy dir name =
  let
    val base_name = Long_Name.base_name name;
    val master_file =
      (case Resources.find_theory_file name of
        SOME path => File.check_file path
      | NONE => File.check_file (Path.append dir (Path.ext "thy" (Path.basic base_name))));
    val text = File.read master_file;
    val {name = (name', pos), imports, keywords, options} =
      Thy_Header.read (Position.file (File.symbolic_path master_file)) text;
    val _ =
      base_name <> name' andalso
        error ("Bad theory name " ^ quote name' ^ " for file " ^
          Path.print (Path.base master_file) ^ Position.here pos);
  in
   {master_file = master_file, text = text, pos = pos,
    imports = imports, keywords = keywords, options = options}
  end;


(** evaluate a theory body **)

fun eval_thy thy_spec text_pos text parents =
  let
    val {master_dir, ...} = #name thy_spec;
    val keywords =
      fold (curry Keyword.merge_keywords o Thy_Header.get_keywords) parents
        (Keyword.add_keywords (#keywords thy_spec) Keyword.empty_keywords);
    val spans =
      Outer_Syntax.parse_spans (Keyword.command_kind keywords)
        (Token.explode keywords text_pos text);
    val elements = Thy_Element.parse_elements spans;
    val text_id = Position.copy_id text_pos Position.none;

    fun init () =
     {skip_theory = Resources.skip_theory thy_spec,
      theory = Resources.begin_theory thy_spec parents};

    fun element_result span_elem (st, _) =
      let
        fun prepare span =
          let
            val tr =
              Position.setmp_thread_data text_id
                (fn () => Command.read_span keywords st master_dir init span) ();
          in Toplevel.timing (Resources.last_timing tr) tr end;
        val elem = Thy_Element.map_element prepare span_elem;
        val (results, st') = Toplevel.element_result elem st;
        val pos' = Toplevel.pos_of (Thy_Element.last_element elem);
      in (results, (st', pos')) end;

    val (results, (end_state, end_pos)) =
      fold_map element_result elements (Toplevel.make_state NONE, Position.none);
    val thy = Toplevel.end_theory end_pos end_state;

    (* shaped exactly as Build.eval_thy's presentation segments, so Ir.source works *)
    val segments =
      (spans ~~ maps Toplevel.join_results results)
      |> map (fn (span, (st, tr, st')) =>
           {span = span, prev_state = st, command = tr, state = st'});
  in (thy, segments) end;


(** load a theory and its transitive imports, depth first **)

fun show_path names = space_implode " via " (map quote names);

fun require checked initiators qualifier dir name =
  let
    val {master_dir, theory_name, ...} = Resources.import_name qualifier dir name;

    fun load () =
      let
        val {master_file, text, pos, imports, keywords, options} = check_thy master_dir theory_name;
        val qualifier' = Resources.theory_qualifier theory_name;
        val dir' = Path.dir master_file;
        val parent_names =
          map (fn (s, _) => require checked (theory_name :: initiators) qualifier' dir' s) imports;

        fun rebuild () =
          let
            val _ = invalidate theory_name;
            val _ = writeln ("Loading theory " ^ quote theory_name);
            val node = {node = File.symbolic_path master_file, master_dir = dir', theory = theory_name};
            val import_nodes =
              map2 (fn parent_name => fn (_, import_pos) =>
                ({node = "", master_dir = Path.current, theory = parent_name}, import_pos))
                parent_names imports;
            val thy_spec =
             {name = node, pos = pos, imports = import_nodes, options = options,
              keywords = keywords, condition_bad = (false, ""), errors = [], initiators = []};
            val text_pos = Position.file (#node node);
            val parents = map get_theory parent_names;
            val (thy, segments) =
              Options.strict_thread_update (Options.update_no_pos options)
                (fn () => eval_thy thy_spec text_pos text parents) ();
            val _ = Thm.consolidate_theory thy;
            val entry = {thy = thy, segments = segments, file = master_file, source = text};
          in
            Synchronized.change loaded (fn graph =>
              String_Graph.new_node (theory_name, entry) graph
              |> fold (fn parent => String_Graph.add_edge (parent, theory_name))
                  (filter (String_Graph.defined graph) parent_names))
          end;

        (* A rebuilt parent has already invalidated this theory and its descendants. *)
        val _ =
          (case lookup theory_name of
            SOME {file, source, ...} =>
              if file = master_file andalso source = text then () else rebuild ()
          | NONE => rebuild ());
        val _ = Unsynchronized.change checked (Symset.insert theory_name);
      in theory_name end;
  in
    if Build.defined_theory theory_name orelse Symset.member (! checked) theory_name then theory_name
    else if member (op =) initiators theory_name then
      error ("Cyclic dependency of " ^ show_path (rev (theory_name :: initiators)))
    else load () handle ERROR msg =>
      (invalidate theory_name;
       cat_error msg ("While loading theory " ^ quote theory_name))
  end;

val load_lock = Thread.Mutex.mutex ();

fun use_theories names = Multithreading.synchronized "Thy_Load.use_theories" load_lock (fn () =>
  map (require (Unsynchronized.ref Symset.empty) [] Resources.default_qualifier Path.current) names);

end;
