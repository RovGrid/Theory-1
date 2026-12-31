"""Synthetic ledger tests. No test substitutes for a semantic certificate."""
import hashlib
import json
import unittest
from unittest.mock import patch
import coverage_gate as gate


class Coverage(unittest.TestCase):
    def setUp(self):
        rows = []
        h = hashlib.sha256()
        for i in range(9975):
            root = dict(audited=i < 8245, display=str(i), identity_verified=True,
                        module='fixture', name=[str(i)])
            h.update(('ROOT|' + json.dumps(root, separators=(',', ':')) + '\n').encode())
            rows.append(dict(root, occurrence=i, declaration_kind='thm' if i < 8245 else 'def',
                             status='DEPENDENT_PROOF' if i < 8245 else 'VALIDATED_DECLARATION',
                             mm_label='p', target='x'))
        self.rows = rows
        self.summary = dict(source_commit=gate.SOURCE, export_sha256=gate.RAW,
                            modules=226, exported_declarations=69855, root_occurrences=9975,
                            audited_rows=8245, nonproof_root_occurrences=1730,
                            blocked_audited_rows=0, blocked_nonproof_rows=0,
                            closed_fragment_rows=0, full_semantic_correspondence=True)
        mock = patch.object(gate, 'ROOTS', h.hexdigest())
        mock.start()
        self.addCleanup(mock.stop)

    def run_gate(self, verify='success'):
        counts = gate.validate(self.summary, self.rows, {'p':'x'})
        gate.accept(self.summary, counts, 'success', verify)

    def test_complete_nonzero_total(self):
        self.run_gate()

    def test_missing(self):
        self.rows.pop()
        self.assertRaises(ValueError, self.run_gate)

    def test_replaced(self):
        self.rows[-1] = dict(self.rows[-2], occurrence=9974)
        self.assertRaisesRegex(ValueError, 'identity', self.run_gate)

    def test_bad_summary(self):
        for key in ('nonproof_root_occurrences','blocked_nonproof_rows','export_sha256'):
            with patch.dict(self.summary, {key:1}):
                self.assertRaises(ValueError, self.run_gate)

    def test_blocked(self):
        for index, key in [(0,'blocked_audited_rows'),(-1,'blocked_nonproof_rows')]:
            with patch.dict(self.rows[index], status='BLOCKED', reason='fixture'):
                self.assertRaises(ValueError, self.run_gate)
                with patch.dict(self.summary, {key:1}):
                    self.assertRaisesRegex(ValueError, 'blocked proofs=', self.run_gate)

    def test_certificate(self):
        for key in ('status','mm_label','target'):
            with patch.dict(self.rows[-1], {key:'invented'}):
                self.assertRaises(ValueError, self.run_gate)

    def test_engines_and_semantics(self):
        self.assertRaises(ValueError, self.run_gate, 'failure')
        self.summary['full_semantic_correspondence'] = False
        self.assertRaises(ValueError, self.run_gate)


if __name__ == '__main__':
    unittest.main()
