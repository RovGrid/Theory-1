"""Check the exact occurrence ledger separately from full proof acceptance."""
import hashlib
import json
import os
import sys
from pathlib import Path

SOURCE = '158d5fa7fea6e1a24f0ccd83ed8b0da7e72f2d07'
RAW = 'c1f5b209e1393e4b34adae0d6a8e35731ec36d791488ca0953b096923cdfc9bf'
# Ordered ROOT lines from the pinned export.log, including duplicate occurrences.
ROOTS = '510ae14132914ea5e4754fcccbbbfe9c19b39771741c872637fe94da4950e078'


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1048576), b''):
            h.update(block)
    return h.hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def validate(summary, rows, labels):
    require(summary['source_commit'] == SOURCE and summary['export_sha256'] == RAW,
            'wrong export identity')
    expected = dict(modules=226, exported_declarations=69855, root_occurrences=9975,
                    audited_rows=8245, nonproof_root_occurrences=1730)
    for key, value in expected.items():
        require(summary[key] == value, key)
    require(len(rows) == expected['root_occurrences'], 'missing or extra occurrence')
    h = hashlib.sha256()
    proof = nonproof = closed = 0
    for i, row in enumerate(rows):
        require(row['occurrence'] == i and row['declaration_kind'], 'bad occurrence')
        root = {k: row[k] for k in ('audited','display','identity_verified','module','name')}
        data = json.dumps(root, ensure_ascii=False, separators=(',', ':'))
        h.update(('ROOT|' + data + '\n').encode())
        if row['status'] == 'BLOCKED':
            require(bool(row['reason']), 'missing blocker')
            if row['audited']:
                proof += 1
            else:
                nonproof += 1
        else:
            allowed = ('CLOSED_FRAGMENT_PROOF','DEPENDENT_PROOF') if row['audited'] else ('VALIDATED_DECLARATION',)
            require(row['status'] in allowed, 'unexpected status')
            require(row.get('target') and labels.get(row.get('mm_label')) == row['target'],
                    'missing or mismatched certificate')
            closed += row['status'] == 'CLOSED_FRAGMENT_PROOF'
    require(h.hexdigest() == ROOTS, 'source occurrence identity mismatch')
    require(closed == summary['closed_fragment_rows'], 'closed fragment count')
    require(proof == summary['blocked_audited_rows'], 'blocked proof count')
    require(nonproof == summary['blocked_nonproof_rows'], 'blocked nonproof count')
    return proof, nonproof


def accept(summary, counts, translate, verify):
    require(translate == verify == 'success', 'translation or engine checks failed')
    require(counts == (0, 0), 'blocked proofs=%d, blocked nonproof occurrences=%d' % counts)
    require(summary['full_semantic_correspondence'] is True, 'semantic correspondence missing')


def main(folder):
    summary = json.loads((folder/'summary.json').read_text())
    rows = json.loads((folder/'rows.json').read_text())
    with (folder/'translated.mm').open() as db:
        labels = {}
        for line in db:
            # The generator emits one complete statement per line.
            lhs, separator, _ = line.partition(' $= ')
            label, marker, target = lhs.partition(' $p |- ')
            if separator and marker:
                require(label not in labels, 'duplicate proof label')
                labels[label] = target
    counts = validate(summary, rows, labels)
    print('Manifest checked. Blocked proofs=%d, blocked nonproof occurrences=%d' % counts)
    accept(summary, counts, os.getenv('TRANSLATE'), os.getenv('VERIFY'))


if __name__ == '__main__':
    main(Path(sys.argv[1]))
