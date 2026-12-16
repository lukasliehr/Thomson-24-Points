"""Optional comparison of direct integer control rows to CAP's table generators."""
import argparse
from fractions import Fraction as Q
import json
import os
from pathlib import Path
import sys
from controls import PASS_PARAMETERS, parameters, table


def compare(cap):
    cap = cap.resolve()
    F = parameters(cap)["F"]
    # The reference code in controls.py is independent of these two imports.
    # This optional comparison executes the CAP generators only in memory.
    sys.path[:0] = [str(cap/"bulk"), str(cap/"area")]
    import tables
    import certify
    assert Path(tables.__file__).resolve()==cap/"bulk"/"tables.py"
    assert Path(certify.__file__).resolve()==cap/"area"/"certify.py"
    old = Path.cwd()
    os.chdir(cap/"area")
    try:
        shared = individual = 0
        for name,n in (("main",30),("harder",50),("long2",50)):
            data = json.loads((cap/"bulk"/(name+".json")).read_bytes())
            assert len(data["uniform"])==6 and all(type(z) is int and -32768<=z<32768 for z in data["uniform"])
            assert len(data["mat"])==6 and all(len(row)==n for row in data["mat"])
            assert all(type(u) is int and abs(u)<=10**11 for row in data["mat"] for u in row)
            assert type(data["weight"]) is int and 0<=data["weight"]<=10**7
            weight = Q(data["weight"],10**6)
            for depth in (3,5):
                rows = table(F,weight,depth,False)
                assert rows==tables.make(depth,weight,cap/"bulk"/"val.1.json")
                shared += len(rows)
                print(name,"depth",depth,"weight",weight,"rows",len(rows))
        for index,(wt,depth) in enumerate(PASS_PARAMETERS):
            target,n = certify.coefficients(wt,depth)
            rows = table(F,Q(wt,100),depth,True)
            assert len(rows)==5*n and [z for r in rows for z in r]==list(target)
            individual += len(rows)
            print("Pass",index,"depth",depth,"weight",Q(wt,100),"rows",len(rows))
        print("PASS. Exact equality for",shared,"shared and",individual,"individual control rows.")
    finally:
        os.chdir(old)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cap",type=Path,help="Extracted CAP directory")
    compare(parser.parse_args().cap)
