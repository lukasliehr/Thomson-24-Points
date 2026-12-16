from fractions import Fraction as Q
import json
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions required')
for path,a,d in [('mixed9_.516_.54.json',5160,5400),("5210-8110-9f.json",5210,5210),("mixed9_.509_.542.json",5090,5420)]:
    obj=json.loads(Path(__file__).with_name(path).read_text())
    assert obj['geometry'][:3]==[24,a,8110] and obj.get('a2',a)==d
b=Q('.811')
r=Q('.77')
assert r>b*b
t=2*r/(1+(b-r)**2/(r-b*b))-1
assert t>Q('.516')
print('PASS. Nonexposed product at least .54 would force a crossing with product above',t)
