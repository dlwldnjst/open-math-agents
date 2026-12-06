#!/usr/bin/env python3
"""Summarise tools/check.sh verdicts: one line per proof file, plus a totals line."""
import glob
import json
import os
import sys


def main(directory):
    rows = []
    for path in sorted(glob.glob(os.path.join(directory, '*.json'))):
        try:
            data = json.load(open(path))
        except Exception:
            data = {}
        name = os.path.basename(path)[:-5]
        reason = (data.get('reason') or '').replace('\n', ' ')[:300]
        rows.append((name, data.get('verdict'), reason))
        print(name, '=>', data.get('verdict'), '|', reason)
    ok = [r for r in rows if r[1] == 'accepted']
    lines = '\n'.join('%s\t%s\t%s' % r for r in rows)
    open(os.path.join(directory, 'summary.txt'), 'w').write(
        lines + '\n%d/%d accepted\n' % (len(ok), len(rows)))
    print('summary: %d/%d accepted' % (len(ok), len(rows)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else 'verdicts'))
