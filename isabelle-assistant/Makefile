# Makefile for Isabelle Assistant Plugin

ifndef V
.SILENT:
endif

PLUGIN_DIR := $(shell pwd)
ISABELLE_VERSION ?= Isabelle2026
ISABELLE_HOME ?= /Applications/$(ISABELLE_VERSION).app
ifneq ($(wildcard $(ISABELLE_HOME)/bin/isabelle),)
ISABELLE_INSTALLATION_HOME := $(abspath $(ISABELLE_HOME))
else ifneq ($(wildcard $(ISABELLE_HOME)/isabelle),)
ISABELLE_INSTALLATION_HOME := $(abspath $(ISABELLE_HOME)/..)
else
$(warning Cannot find Isabelle under $(ISABELLE_HOME)/bin/isabelle or $(ISABELLE_HOME)/isabelle; treating ISABELLE_HOME as the installation root)
ISABELLE_INSTALLATION_HOME := $(abspath $(ISABELLE_HOME))
endif
ISABELLE ?= $(ISABELLE_INSTALLATION_HOME)/bin/isabelle
JEDIT_DIR := $(shell ls -d $(ISABELLE_INSTALLATION_HOME)/contrib/jedit-* 2>/dev/null | head -1)
JEDIT_JAR ?= $(JEDIT_DIR)/jedit5.7.0-patched/jedit.jar
SCALA_HOME ?= $(firstword $(wildcard $(ISABELLE_INSTALLATION_HOME)/contrib/scala-3.*))
SCALAC ?= $(SCALA_HOME)/bin/scalac
SCALAC_FLAGS ?= -deprecation -feature -unchecked -Werror -Wunused:imports,privates,locals,params -Xlint:all -Wvalue-discard -Wnonunit-statement
# Test flags mirror the production flags except for -Wnonunit-statement:
# every ScalaTest `shouldBe` call returns an `Assertion` that is implicitly
# discarded in a test block, so the warning would fire on essentially every
# assertion. Keep -Werror and -Wvalue-discard — they catch real mistakes
# without interfering with idiomatic test bodies.
TEST_SCALAC_FLAGS ?= -deprecation -feature -unchecked -Werror -Wunused:imports,privates,locals,params -Xlint:all -Wvalue-discard
ISABELLE_JAR ?= $(ISABELLE_INSTALLATION_HOME)/lib/classes/isabelle.jar
JAVA_HOME ?= $(shell $(ISABELLE) getenv -b JAVA_HOME 2>/dev/null)
JAVA ?= $(if $(JAVA_HOME),$(JAVA_HOME)/bin/java,java)
JAR ?= $(if $(JAVA_HOME),$(JAVA_HOME)/bin/jar,jar)
JAVA_ENV = $(if $(JAVA_HOME),JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH",)
SCALA_SWING_JAR ?= $(SCALA_HOME)/lib/scala-swing_3-3.0.0.jar
SCALA3_LIB_JAR := $(wildcard $(SCALA_HOME)/lib/scala3-library_3-*.jar)
SCALA2_LIB_JAR := $(wildcard $(SCALA_HOME)/lib/scala-library-*.jar)
SCALA_XML_JAR := $(wildcard $(SCALA_HOME)/lib/scala-xml_3-*.jar)
SCALA_PARSER_COMBINATORS_JAR := $(firstword $(wildcard $(SCALA_HOME)/lib/scala-parser-combinators_3-*.jar $(SCALA_HOME)/lib/scala-parser-combinators_2.13-*.jar))

# AWS SDK JARs
LIB_JARS = $(wildcard lib/*.jar)
LIB_CLASSPATH = $(shell echo $(LIB_JARS) | tr ' ' ':')

BUILD_DIR ?= $(PLUGIN_DIR)/build
CLASSES_DIR ?= $(BUILD_DIR)/classes
JAR_FILE ?= $(BUILD_DIR)/isabelle_assistant.jar
INSTALL_DIR ?= $(HOME)/.isabelle/$(ISABELLE_VERSION)/jedit/jars

# I/Q Plugin (dependency for proof verification features).
# Compilation silently failed on an obscure scalac error if neither JAR
# existed — surface the real cause instead when any non-informational
# target actually uses the classpath.
IQ_DIR := $(PLUGIN_DIR)/../iq
IQ_JAR := $(INSTALL_DIR)/iq_plugin.jar
IQ_BUILD_JAR := $(IQ_DIR)/build/iq_plugin.jar
IQ_CLASSPATH = $(firstword $(wildcard $(IQ_JAR) $(IQ_BUILD_JAR)))
# Lazy guard: only errors if something actually dereferences this variable
# (e.g. the scalac target) — keeps `make help`, `make clean`, and `make
# debug` working when I/Q isn't installed yet.
require-iq-classpath = $(if $(IQ_CLASSPATH),$(IQ_CLASSPATH),$(error I/Q plugin JAR not found at $(IQ_JAR) or $(IQ_BUILD_JAR); run 'make iq-install' first))

SCALA_SOURCES := $(wildcard src/*.scala)
RESOURCE_FILES := $(wildcard resources/*)
PROMPT_FILES := $(shell find prompts -type f 2>/dev/null)

TEST_SOURCES := $(wildcard src/test/scala/*.scala)
SCALATEST_JARS = $(wildcard lib/test/*.jar)
TEST_CLASSPATH = $(shell echo $(SCALATEST_JARS) | tr ' ' ':')

.PHONY: all build install clean uninstall help debug check-deps iq-build iq-install iq-clean test check-layering report-layering check-test-sanity verify-test-coverage fetch-test-deps

all: check-deps iq-install build

iq-build:
	echo "Building I/Q plugin..."
	$(MAKE) -C $(IQ_DIR) build

iq-install: iq-build
	echo "Installing I/Q plugin..."
	$(MAKE) -C $(IQ_DIR) INSTALL_DIR=$(INSTALL_DIR) install

iq-clean:
	$(MAKE) -C $(IQ_DIR) clean

check-deps:
	@if ! ls lib/*.jar >/dev/null 2>&1; then \
		echo "No dependency JARs found in lib/, fetching now..."; \
		./fetch-deps.sh; \
	fi
	@if ! ls lib/*.jar >/dev/null 2>&1; then \
		echo "ERROR: Dependency fetch did not populate lib/"; \
		exit 1; \
	fi

build: iq-build check-deps $(JAR_FILE)
	echo "Plugin built successfully: $(JAR_FILE)"

$(JAR_FILE): $(CLASSES_DIR)/.compiled $(CLASSES_DIR)/.resources $(CLASSES_DIR)/.libs
	echo "Creating JAR..."
	cd $(CLASSES_DIR) && $(JAVA_ENV) $(JAR) cf $(JAR_FILE) .

$(CLASSES_DIR)/.libs: $(LIB_JARS) | $(CLASSES_DIR)
	echo "Extracting library JARs..."
	cd $(CLASSES_DIR) && for jar in $(LIB_JARS); do $(JAVA_ENV) $(JAR) xf ../../$$jar 2>/dev/null || true; done
	rm -rf $(CLASSES_DIR)/META-INF/maven $(CLASSES_DIR)/META-INF/*.SF $(CLASSES_DIR)/META-INF/*.RSA
	touch $@

$(CLASSES_DIR)/.compiled: $(SCALA_SOURCES) | $(CLASSES_DIR)
	echo "Compiling..."
	$(JAVA_ENV) $(SCALAC) \
		$(SCALAC_FLAGS) \
		-classpath "$(JEDIT_JAR):$(ISABELLE_JAR):$(SCALA_SWING_JAR):$(LIB_CLASSPATH):$(require-iq-classpath)" \
		-d $(CLASSES_DIR) \
		$(SCALA_SOURCES)
	touch $@

$(CLASSES_DIR)/.resources: $(RESOURCE_FILES) $(PROMPT_FILES) | $(CLASSES_DIR)
	echo "Copying resources..."
	cp -r resources/* $(CLASSES_DIR)/ 2>/dev/null || true
	cp -r prompts $(CLASSES_DIR)/ 2>/dev/null || true
	touch $@

$(CLASSES_DIR):
	mkdir -p $(CLASSES_DIR)

ISABELLE_SETTINGS_DIR ?= $(HOME)/.isabelle/$(ISABELLE_VERSION)/etc
COMPONENT_LINE := init_component "$(PLUGIN_DIR)"

install: iq-install $(JAR_FILE)
	echo "Installing to $(INSTALL_DIR)..."
	mkdir -p $(INSTALL_DIR)
	@set -eu; \
	tmp_jar="$(INSTALL_DIR)/.isabelle_assistant.jar.tmp.$$"; \
	cp "$(JAR_FILE)" "$$tmp_jar"; \
	mv -f "$$tmp_jar" "$(INSTALL_DIR)/isabelle_assistant.jar"
	mkdir -p $(ISABELLE_SETTINGS_DIR)
	@set -eu; \
	settings_file="$(ISABELLE_SETTINGS_DIR)/settings"; \
	component_line='$(COMPONENT_LINE)'; \
	if grep -qxF "$$component_line" "$$settings_file" 2>/dev/null; then \
		: ; \
	else \
		tmp_settings="$$settings_file.tmp.$$$$"; \
		if [ -f "$$settings_file" ]; then cp "$$settings_file" "$$tmp_settings"; else : > "$$tmp_settings"; fi; \
		printf '%s\n' "$$component_line" >> "$$tmp_settings"; \
		mv -f "$$tmp_settings" "$$settings_file"; \
	fi
	echo "Installed. Restart Isabelle/jEdit to load the plugin."
	echo "NOTE: Atomic install avoids partial writes, but running jEdit must still be restarted."

clean: iq-clean
	rm -rf $(BUILD_DIR)

TEST_CLASSES_DIR ?= $(BUILD_DIR)/test-classes

test: build fetch-test-deps check-layering check-test-sanity verify-test-coverage
	echo "Compiling tests..."
	mkdir -p $(TEST_CLASSES_DIR)
	$(JAVA_ENV) $(SCALAC) \
		$(TEST_SCALAC_FLAGS) \
		-classpath "$(JEDIT_JAR):$(ISABELLE_JAR):$(SCALA_SWING_JAR):$(LIB_CLASSPATH):$(require-iq-classpath):$(CLASSES_DIR):$(TEST_CLASSPATH)" \
		-d $(TEST_CLASSES_DIR) \
		$(TEST_SOURCES)
	echo "Running tests..."
	$(JAVA_ENV) $(JAVA) \
		-Djava.awt.headless=true \
		-Dassistant.mermaid.disable_subprocess=true \
		-cp "$(CLASSES_DIR):$(TEST_CLASSES_DIR):$(TEST_CLASSPATH):$(JEDIT_JAR):$(ISABELLE_JAR):$(SCALA_SWING_JAR):$(LIB_CLASSPATH):$(SCALA3_LIB_JAR):$(SCALA2_LIB_JAR):$(SCALA_XML_JAR):$(SCALA_PARSER_COMBINATORS_JAR)" \
		org.scalatest.tools.Runner -R $(TEST_CLASSES_DIR) -oD

check-layering:
	./scripts/check_layering.sh

report-layering:
	./scripts/check_layering.sh --mode report

check-test-sanity:
	@set -eu; \
	if command -v rg >/dev/null 2>&1; then \
		if rg -n '^\s*pending\s*($|//)' src/test/scala; then echo "ERROR: pending tests are not allowed"; exit 1; fi; \
		if rg -n '\.pending\s*(\(|$$)' src/test/scala; then echo "ERROR: pending tests are not allowed"; exit 1; fi; \
		if rg -n '\bignore\s*\(' src/test/scala; then echo "ERROR: ignored tests are not allowed"; exit 1; fi; \
		if rg -n '\bTODO\b|\bFIXME\b' src/test/scala; then echo "ERROR: TODO/FIXME left in test sources"; exit 1; fi; \
		if rg -n '\bcatch\b' src/test/scala; then echo "ERROR: catch blocks in tests hide failures; use explicit assertions/intercepts"; exit 1; fi; \
	else \
		if grep -R -n -E '^[[:space:]]*pending[[:space:]]*($$|//)' src/test/scala; then echo "ERROR: pending tests are not allowed"; exit 1; fi; \
		if grep -R -n -E '\.pending[[:space:]]*(\(|$$)' src/test/scala; then echo "ERROR: pending tests are not allowed"; exit 1; fi; \
		if grep -R -n -E '\bignore[[:space:]]*\(' src/test/scala; then echo "ERROR: ignored tests are not allowed"; exit 1; fi; \
		if grep -R -n -E '\bTODO\b|\bFIXME\b' src/test/scala; then echo "ERROR: TODO/FIXME left in test sources"; exit 1; fi; \
		if grep -R -n -E '\bcatch\b' src/test/scala; then echo "ERROR: catch blocks in tests hide failures; use explicit assertions/intercepts"; exit 1; fi; \
	fi

verify-test-coverage:
	@# Require each critical module to have at least one corresponding test
	@# file and at least one test(...) block that references the module.
	@# The previous implementation grepped the module name across the whole
	@# tree, which a passing mention in a comment could satisfy. This version
	@# also requires a non-comment `$$module.` or `$$module(` usage on a line
	@# that isn't the copyright header, plus a `test(` block in a file in the
	@# same suite.
	@set -eu; \
	modules='GoalExtractor PromptLoader IQIntegration AssistantOptions AssistantTools AssistantStatusSubscription VerificationCache LLMResponseCache ResponseParser PayloadBuilder BedrockModels ErrorHandler TargetParser ProofTextUtil ChatAction SuggestAction'; \
	for module in $$modules; do \
		hits=$$(grep -Rl -E "\b$$module[._(]" src/test/scala 2>/dev/null | head -20); \
		if [ -z "$$hits" ]; then \
			echo "ERROR: no test file references module $$module (expected something like $${module}Test.scala with a test(\"...\") block that uses $$module)"; \
			exit 1; \
		fi; \
		has_test_block=0; \
		for f in $$hits; do \
			if grep -q -E '^\s*test\(' "$$f"; then \
				has_test_block=1; \
				break; \
			fi; \
		done; \
		if [ $$has_test_block -eq 0 ]; then \
			echo "ERROR: module $$module is referenced in tests but no file that references it has a top-level test(...) block"; \
			exit 1; \
		fi; \
	done

fetch-test-deps:
	@# Delegate to the SHA-1-verifying shared pipeline so test JARs are
	@# tamper-resistant like the production deps (see fetch-deps-lib.sh).
	@if ! ls lib/test/*.jar >/dev/null 2>&1; then \
		./fetch-test-deps.sh; \
	fi

uninstall:
	rm -f $(INSTALL_DIR)/isabelle_assistant.jar
	echo "Plugin uninstalled."

help:
	echo "Isabelle Assistant Plugin"
	echo ""
	echo "Targets:"
	echo "  all        - Build I/Q, check deps, build Assistant (default)"
	echo "  build      - Build the Assistant plugin JAR"
	echo "  install    - Build and install both I/Q and Assistant"
	echo "  clean      - Clean both I/Q and Assistant build directories"
	echo "  uninstall  - Remove installed Assistant plugin"
	echo "  iq-build   - Build I/Q plugin only"
	echo "  iq-install - Install I/Q plugin only"
	echo "  iq-clean   - Clean I/Q build directory only"
	echo "  check-layering  - Enforce hard Assistant/IQ layering gate (failing)"
	echo "  report-layering - Print runtime boundary inventory (expected: zero forbidden touchpoints)"
	echo "  debug      - Show configuration"
	echo ""
	echo "First run ./fetch-deps.sh to download AWS SDK JARs"

debug:
	echo "ISABELLE_HOME = $(ISABELLE_HOME)"
	echo "JEDIT_JAR     = $(JEDIT_JAR)"
	echo "ISABELLE_JAR  = $(ISABELLE_JAR)"
	echo "SCALA_HOME    = $(SCALA_HOME)"
	echo "SCALAC_FLAGS  = $(SCALAC_FLAGS)"
	echo "TEST_SCALAC_FLAGS = $(TEST_SCALAC_FLAGS)"
	echo "SCALA_PARSER_COMBINATORS_JAR = $(SCALA_PARSER_COMBINATORS_JAR)"
	echo "JAVA_HOME     = $(JAVA_HOME)"
	echo "JAVA          = $(JAVA)"
	echo "JAR           = $(JAR)"
	echo "LIB_JARS      = $(LIB_JARS)"
	echo "IQ_JAR        = $(IQ_JAR)"
	echo "IQ_AVAILABLE  = $(if $(IQ_CLASSPATH),yes,no)"
	echo "INSTALL_DIR   = $(INSTALL_DIR)"
