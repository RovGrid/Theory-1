# Strict graph workstream

Pinned candidate b1e4c06. Preserve all theorem sources and all strict gates. Extract exact expression DAG, declaration references, recursor rules, universe/binder nodes and verify closure and local de Bruijn scope. No assertion that a syntactic graph proves semantic discharge of local hypotheses. Existing independent Z3 and SymLean regressions run in distinct jobs. No change to strict/check.py. MM full dependent-type semantic translation and Legacy runtime policy remain open. This is an audit candidate until actual results are available.
