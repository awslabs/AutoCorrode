# Makefile for I/Q Plugin

# Verbose control
ifndef V
.SILENT:
endif

# Paths (configurable via environment variables)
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
SCALA ?= $(SCALA_HOME)/bin/scala
SCALA_PARSER_JAR := $(wildcard $(SCALA_HOME)/lib/scala-parser-combinators_3-*.jar)
XZ_JAR := $(firstword $(wildcard $(ISABELLE_INSTALLATION_HOME)/contrib/xz-java-*/lib/xz-*.jar $(ISABELLE_INSTALLATION_HOME)/contrib/xz-java-*/lib/xz.jar))
ZSTD_JAR := $(firstword $(wildcard $(ISABELLE_INSTALLATION_HOME)/contrib/zstd-jni-*/lib/zstd-jni-*.jar))
ISABELLE_JAR ?= $(ISABELLE_INSTALLATION_HOME)/lib/classes/isabelle.jar
JAVA_HOME ?= $(shell $(ISABELLE) getenv -b JAVA_HOME 2>/dev/null)
JAVA ?= $(if $(JAVA_HOME),$(JAVA_HOME)/bin/java,java)
JAR ?= $(if $(JAVA_HOME),$(JAVA_HOME)/bin/jar,jar)
JAVA_ENV = $(if $(JAVA_HOME),JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH",)

# Output directories (configurable via environment variables)
BUILD_DIR ?= $(PLUGIN_DIR)/build
CLASSES_DIR ?= $(BUILD_DIR)/classes
TEST_CLASSES_DIR ?= $(BUILD_DIR)/test-classes
JAR_FILE ?= $(BUILD_DIR)/iq_plugin.jar
INSTALL_DIR ?= $(HOME)/.isabelle/$(ISABELLE_VERSION)/jedit/jars

# Source files
SCALA_SOURCES := $(wildcard src/*.scala)
RESOURCE_FILES := $(wildcard resources/*)
TEST_SOURCES := $(wildcard test/*.scala) $(wildcard src/test/scala/*.scala)
TEST_RUN_CLASSPATH = $(CLASSES_DIR):$(TEST_CLASSES_DIR):$(JEDIT_JAR):$(ISABELLE_JAR):$(SCALA_PARSER_JAR):$(XZ_JAR):$(ZSTD_JAR)

# Default target
.PHONY: all
all:
	echo "Building I/Q Plugin..."
	$(MAKE) build

# Build target
.PHONY: build
build: $(JAR_FILE)
	echo "Plugin built successfully!"
	echo "JAR file: $(JAR_FILE)"

# Test target
.PHONY: test
test: build $(TEST_CLASSES_DIR)/.compiled
	echo "Running I/Q line/offset tests..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALA) \
		-classpath "$(TEST_RUN_CLASSPATH)" \
		IQLineOffsetUtilsTest
	echo "Running I/Q argument tests..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALA) \
		-classpath "$(TEST_RUN_CLASSPATH)" \
		IQArgumentUtilsTest
	echo "Running I/Q security tests..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALA) \
		-classpath "$(TEST_RUN_CLASSPATH)" \
		IQSecurityTest
	echo "Running I/Q normalization tests..."
	$(ISABELLE) scala \
		-classpath "$(CLASSES_DIR):$(TEST_CLASSES_DIR)" \
		IQNormalizationTest
	echo "Running generic MCP server tests..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALA) \
		-classpath "$(TEST_RUN_CLASSPATH)" \
		McpServerTest
	echo "Running I/Q server auth/authorization tests..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALA) \
		-classpath "$(TEST_RUN_CLASSPATH)" \
		IQServerAuthTest
	echo "Running I/Q path resolution tests..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALA) \
		-classpath "$(TEST_RUN_CLASSPATH)" \
		IQUtilsPathResolutionTest
	echo "Running I/Q UI settings tests..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALA) \
		-classpath "$(TEST_RUN_CLASSPATH)" \
		IQUISettingsTest
	echo "Running I/Q scope resolution tests..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALA) \
		-classpath "$(TEST_RUN_CLASSPATH)" \
		IQScopeResolutionTest
	echo "Running I/Q bridge framing tests..."
	python3 -m unittest discover -s test -p 'test_*.py'
	echo "I/Q tests passed."

# Documentation checks
.PHONY: check-docs
check-docs:
	./scripts/check_docs.sh

# Create JAR file
$(JAR_FILE): $(CLASSES_DIR)/.compiled $(CLASSES_DIR)/.resources
	echo "Creating JAR file..."
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" cd $(CLASSES_DIR) && $(JAR) cf $(JAR_FILE) .

# Compile Scala sources. scala-parser-combinators is needed because
# Resources.check_thy's reader type (Scan.char_reader -> CharSequenceReader)
# surfaces from that library — see IRLauncher.ensureLoaded.
$(CLASSES_DIR)/.compiled: $(SCALA_SOURCES) | $(CLASSES_DIR)
	echo "Compiling Scala sources..."
	$(JAVA_ENV) $(SCALAC) \
		$(SCALAC_FLAGS) \
		-classpath "$(JEDIT_JAR):$(ISABELLE_JAR):$(SCALA_PARSER_JAR)" \
		-d $(CLASSES_DIR) \
		$(SCALA_SOURCES)
	touch $@

# Copy resources
$(CLASSES_DIR)/.resources: $(RESOURCE_FILES) | $(CLASSES_DIR)
	echo "Copying resources..."
	cp -r resources/* $(CLASSES_DIR)/
	touch $@

# Create build directories
$(CLASSES_DIR):
	mkdir -p $(CLASSES_DIR)

$(TEST_CLASSES_DIR):
	mkdir -p $(TEST_CLASSES_DIR)

$(TEST_CLASSES_DIR)/.compiled: $(TEST_SOURCES) $(CLASSES_DIR)/.compiled | $(TEST_CLASSES_DIR)
	echo "Compiling I/Q tests..."
	if [ -z "$(strip $(TEST_SOURCES))" ]; then echo "No test sources found."; touch $@; exit 0; fi
	JAVA_HOME="$(JAVA_HOME)" PATH="$(JAVA_HOME)/bin:$$PATH" $(SCALAC) \
		$(SCALAC_FLAGS) \
		-classpath "$(CLASSES_DIR):$(JEDIT_JAR):$(ISABELLE_JAR):$(SCALA_PARSER_JAR)" \
		-d $(TEST_CLASSES_DIR) \
		$(TEST_SOURCES)
	touch $@

# Install target
.PHONY: install
install: $(JAR_FILE)
	echo "Installing I/Q plugin to $(INSTALL_DIR)..."
	mkdir -p $(INSTALL_DIR)
	@set -eu; \
	tmp_jar="$(INSTALL_DIR)/.iq_plugin.jar.tmp.$$"; \
	cp "$(JAR_FILE)" "$$tmp_jar"; \
	mv -f "$$tmp_jar" "$(INSTALL_DIR)/iq_plugin.jar"
	echo "Plugin built and installed successfully!"
	echo "JAR file: $(JAR_FILE)"
	echo "Installed to: $(INSTALL_DIR)/iq_plugin.jar"
	echo ""
	echo "NOTE: If Isabelle/jEdit is currently running, restart it now to reload the updated plugin JAR."
	echo "      Atomic install avoids partial writes, but a running classloader keeps old JAR state."
	echo ""
	echo "To use the plugin:"
	echo "1. Start Isabelle/jEdit: $(ISABELLE_INSTALLATION_HOME)/bin/isabelle jedit"
	echo "2. Go to Utilities -> Global Options -> Plugin Manager"
	echo "3. The I/Q Plugin should be listed and active"
	echo "4. Go to Utilities -> I/Q Server Log to open the dockable"

# Clean target
.PHONY: clean
clean:
	echo "Cleaning build directory..."
	rm -rf $(BUILD_DIR)

# Uninstall target
.PHONY: uninstall
uninstall:
	echo "Uninstalling I/Q plugin..."
	rm -f $(INSTALL_DIR)/iq_plugin.jar
	echo "Plugin uninstalled."

# Help target
.PHONY: help
help:
	echo "I/Q Plugin Makefile"
	echo ""
	echo "Available targets:"
	echo "  all        - Build the plugin (default)"
	echo "  build      - Build the plugin JAR file"
	echo "  test       - Build and run I/Q regression tests"
	echo "  check-docs - Validate docs (tool list + internal links)"
	echo "  install    - Build and install the plugin"
	echo "  clean      - Remove build directory"
	echo "  uninstall  - Remove installed plugin"
	echo "  help       - Show this help message"
	echo "  debug      - Show build configuration variables"
	echo ""
	echo "Configurable environment variables:"
	echo "  V             - Show individual commands (default: off)"
	echo "  INSTALL_DIR   - Installation directory (default: $(INSTALL_DIR))"
	echo "  ISABELLE_HOME - Isabelle installation path (default: $(ISABELLE_HOME))"
	echo "  SCALA_HOME    - Scala installation path (default: $(SCALA_HOME))"
	echo "  SCALAC        - Scala compiler path (default: $(SCALAC))"
	echo "  SCALAC_FLAGS  - Scala compiler warning/error flags (default: $(SCALAC_FLAGS))"
	echo "  SCALA         - Scala runner path (default: $(SCALA))"
	echo "  BUILD_DIR     - Build output directory (default: $(BUILD_DIR))"
	echo ""
	echo "Examples:"
	echo "  make                              # Build with quiet output"
	echo "  V=1 make                          # Build with verbose output"
	echo "  INSTALL_DIR=/tmp make install     # Install to custom directory"
	echo "  ISABELLE_HOME=/opt/isabelle make  # Use different Isabelle installation"

# Debug target to show variables
.PHONY: debug
debug:
	echo "Build configuration:"
	echo "  PLUGIN_DIR    = $(PLUGIN_DIR)"
	echo "  ISABELLE_HOME = $(ISABELLE_HOME)"
	echo "  JEDIT_JAR     = $(JEDIT_JAR)"
	echo "  JAVA_HOME     = $(JAVA_HOME)"
	echo "  SCALA_HOME    = $(SCALA_HOME)"
	echo "  SCALAC        = $(SCALAC)"
	echo "  SCALA         = $(SCALA)"
	echo "  ISABELLE_JAR  = $(ISABELLE_JAR)"
	echo "  JAVA          = $(JAVA)"
	echo "  JAR           = $(JAR)"
	echo "  BUILD_DIR     = $(BUILD_DIR)"
	echo "  CLASSES_DIR   = $(CLASSES_DIR)"
	echo "  JAR_FILE      = $(JAR_FILE)"
	echo "  INSTALL_DIR   = $(INSTALL_DIR)"
	echo "  SCALA_SOURCES = $(SCALA_SOURCES)"
	echo "  RESOURCE_FILES = $(RESOURCE_FILES)"
	echo "  TEST_SOURCES  = $(TEST_SOURCES)"
