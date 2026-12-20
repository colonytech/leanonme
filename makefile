.PHONY: verify lean audit lowercase

verify: lean audit lowercase

lean:
	python3 tools/verify-lean.py

audit:
	python3 tools/colony-strip-gate audit .

lowercase:
	python3 tools/colony-strip-gate lowercase .
