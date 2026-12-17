# Each result supplies its own build and verification targets.
RESULT ?= beyond-ecdlp
RESULTS := $(sort $(patsubst scripts/%/targets.mk,%,$(wildcard scripts/*/targets.mk)))

ifneq ($(words $(RESULT)),1)
$(error Select one result at a time with RESULT=name)
endif
ifeq ($(filter $(RESULTS),$(RESULT)),)
$(error Unknown result "$(RESULT)". Available results are $(RESULTS))
endif

PROJECT_SCRIPTS := scripts/$(RESULT)
PROJECT_EXPERIMENTS := experiments/$(RESULT)
PROJECT_LEAN := lean/$(RESULT)
include $(PROJECT_SCRIPTS)/targets.mk

.PHONY: list
list:
	@printf '%s\n' $(RESULTS)
