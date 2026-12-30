"""Check the supplied finite examples. Run from the extracted checks folder."""
import subprocess as sp
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sup=here/'supplement'
def compare(cmd,expected):
    actual=sp.check_output(cmd,cwd=sup)
    if actual.replace(b'\r\n',b'\n')!=expected.read_bytes().replace(b'\r\n',b'\n'):
        raise ValueError('Output differs from '+expected.name)
    print('PASS',expected.name,flush=True)
for name in ['payments.json', 'reports.json', 'selections.json', 'common.json', 'higher.json', 'orders.json', 'deficit.json', 'regroup.txt']:
    target=sup/name
    compare([sys.executable,'-E','-B',str(target.with_suffix('.py'))],target)
