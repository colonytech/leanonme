.PHONY: verify lean audit cavity lowercase

verify: lean audit cavity lowercase

lean:
	python3 tools/verify-lean.py

audit:
	python3 tools/colony-strip-gate audit .

cavity:
	python3 tools/colony-strip-gate cavity .

lowercase:
	python3 tools/colony-strip-gate lowercase .
