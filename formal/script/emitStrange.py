"""Read only the supplied measurement settings and corrections, with no amplitudes."""
import csv,collections
from pathlib import Path
p=Path(__file__).resolve().parents[1]
data=p/'frozen/deposit/data'
def read(f):
    with open(data/f,'r',newline='') as h:return list(csv.DictReader(h))
extra={(r['directions'],r['syndrome']):r['correction'] for r in read('phase_protocols.csv') if r['target']=='either' and r['schedule']=='fixed' and r['accepted']=='1'}
def axis(s):
    assert s.strip('0') and s.lstrip('0')[0]=='1'
    return f'⟨{int(s[::2][::-1],3)},{int(s[1::2][::-1],3)},{s.index("1")//2}⟩'
def term(data,key):
    assert data
    if len(data)==1:
        r=data[0]
        assert r['syndrome']==key
        if r['accepted']=='0':return '.reject'
        c=r['correction']
        if c=='none':c=extra[r['directions'],r['syndrome']]
        f,l,k,j=map(int,c.split(','))
        return f'(.accept ⟨{f+1},{l},{k},{j}⟩)'
    t=len(key)-1
    a={r['directions'].split('|')[t] for r in data}
    assert len(a)==1
    choices=[term([r for r in data if r['syndrome'].startswith(key+v)],key+v) for v in '012']
    if set(choices)=={'.reject'}:return '.reject'
    return '(.measure '+axis(a.pop())+' '+' '.join(choices)+')'
groups=collections.defaultdict(list)
for fil in ['protocols.csv','phase_protocols.csv']:
    for r in read(fil):
        n=int(r.get('copies',6))
        g=r.get('target','flat' if n==6 and r['schedule']=='fixed' else 'reflection')
        groups[n,'fixed' if 'fixed' in r['schedule'] else 'adaptive',g].append(r)
for n in [4,5,6]:
    out=['''/-
This is a policy certificate, not a stored list of probabilities.
Rejected subtrees need no measurement. Trit strings and corrections
are obtained from protocols.csv and phase_protocols.csv.
-/
import StrangePlan
open StrangePlan
namespace StrangeWitness'''+str(n)+'''
set_option maxHeartbeats 35000000
set_option maxRecDepth 22000
''']
    for (m,t,g),rows in groups.items():
        if m!=n:continue
        name=f'{g}_{t}'
        out.append(f'def {name} : Plan := {term(rows,"s")}')
        if t=='fixed':
            assert len(set(r['directions'] for r in rows))==1
            dirs=', '.join(map(axis,rows[0]['directions'].split('|')))
            out.append(f'theorem {name}_schedule : fixed {name} [{dirs}] = true := by decide +kernel')
        num=({4:[486,810],5:[2916,4860]}[n] if n!=6 else
             {'reflection':[19440,40338],'flat':[19926,40338],
              'xi':[3402,30618],'conjugate':[3402,30618],'either':[6804,30618]}[g])[int(t=='adaptive')]
        out.append(f'theorem {name}_mass : score {n} .{g} {name} = some {num} := by decide +kernel')
        out.append(f'#print axioms {name}_mass\n')
    out.append(f'end StrangeWitness{n}\n')
    (p/f'lean/StrangeWitness{n}.lean').write_text('\n'.join(out))
