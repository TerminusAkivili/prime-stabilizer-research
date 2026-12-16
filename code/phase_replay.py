"""Replay every infinite-order policy, including corrections, with no NumPy."""
import csv
from fractions import Fraction
from collections import defaultdict
from replay import DATA,simulate,trip,apply_correction
from strange import sq,rotate,add3,fourier

def spectrum(v):
    # Compute the Pauli probabilities by an ordinary basis change.
    # For distinguishing conjugates use the corrected vector itself.
    vals=[]
    for u in [v]+[fourier(v,t) for t in range(3)]:
        a,b,c=map(sq,u)
        vals.append(Fraction(a*a+b*b+c*c-a*b-a*c-b*c,(a+b+c)**2))
    return sorted(vals)

def run():
    tables=defaultdict(dict)
    with (DATA/'phase_protocols.csv').open(newline='') as fp:
        for row in csv.DictReader(fp):
            data=tables[row['target'],row['schedule']]
            syn=trip(row['syndrome'][1:])
            assert syn not in data
            data[syn]=row
    values={'xi':((7,0),(-3,-8),(7,0)),
            'conjugate':((7,0),(5,8),(7,0))}
    a,b=values["xi"][1]
    assert sq((a,b)) == 49 and values["conjugate"][1] == (a-b,-b)
    assert Fraction(2*a-b,7) == Fraction(2,7)
    assert len(tables)==6
    for (tag,role),table in sorted(tables.items()):
        plan={}
        assert len(table)==243 and tag in ('xi','conjugate','either')
        assert role in ('fixed','adaptive')
        for path,row in table.items():
            seq=row['directions'].split('|')
            assert len(seq)==5
            for i,d in enumerate(seq):
                assert plan.setdefault(path[:i],trip(d))==trip(d)
        if role=='fixed':
            for k in range(5):assert len({d for h,d in plan.items() if len(h)==k})==1
        P=Fraction(0)
        for s,p,ok,cor,ds,ray in simulate(6,plan):
            r=table[s]
            assert p==Fraction(int(r['mass']),int(r['denominator']))
            assert ray==r['output_ray']
            if r['accepted']=='0':continue
            assert r['accepted']=='1' and p>0 and ok and cor is None
            assert r['orbit']==tag or tag=='either'
            v=tuple(tuple(map(int,pair.split(','))) for pair in ray.split())
            assert spectrum(v)==[Fraction(x,49) for x in (0,4,9,36)]
            correction=tuple(map(int,r['correction'].split(',')))
            assert apply_correction(v,correction)==values[r['orbit']]
            P+=p
        assert P==(Fraction(21,32) if role=='adaptive' else Fraction(7,48 if tag=='either' else 96))
        print('Exact paths:',tag,role,P)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not disable assertions.')
    run()
