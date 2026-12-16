"""Generate all qutrit measurement certificates. Use --write to save or run to compare."""
from flags import (np, it, time, sys, B3, score2, generate6, summarize6, summarize5,
                   eval6, residual, table, fibres, lines, lines4, magic, Fraction)
from replay import DATA, trits, simulate, read
import strange, wigner, io, csv

def csv_check(name,fields,rows,save):
    f=io.StringIO()
    out=csv.writer(f,lineterminator='\n')
    out.writerow(fields.split())
    out.writerows(rows)
    raw=f.getvalue().encode('utf-8')
    path=DATA/(name+'.csv')
    if save:
        path.write_bytes(raw)
    assert path.read_bytes()==raw, 'regeneration mismatch for '+name
    print(name,len(rows),'records')

def last_two(v):
    return np.stack([score2(x.tobytes()) for x in v[B3].sum(axis=-1).reshape(-1,81)]).reshape(364,3,40)

def penultimate(policy,key,v):
    scores=last_two(v)
    j=int(scores.max(axis=-1).sum(axis=-1).argmax())
    policy[key]=lines(3)[j]
    for t in range(3):
        policy[key+(t,)]=lines(2)[int(scores[j,t].argmax())]
    return scores[j].max(axis=-1).sum()

def common(dirs):
    return {s:d for j,d in enumerate(dirs) for s in it.product(range(3),repeat=j)}

def small(n,mode):
    # A one-site prefix discards a spare copy for n=5.
    policy={}
    if n==5:
        policy[()]=(0,1)+(0,0)*4
    for start in it.product(range(3),repeat=n-4):
        policy[start]=(0,1)*4
        for a in range(3):
            # Symmetric Weyl labels. Syndromes are minus the eigenvalue exponents.
            policy[start+(a,)]=(0,0,0,1,1,0) if a==0 and mode=='adaptive' else (0,0,0,1,0,2)
            for b in range(3):
                policy[start+(a,b)]=(1,0,0,2) if a==0 and mode=='adaptive' else (1,0,2,0)
    return policy

def policy6(D,tree,tail_fixed,layers):
    j=int(tail_fixed.argmax())
    start=D.bases[j][0]
    W=residual(start)
    G=sum(last_two(W[s]).sum(axis=1) for s in np.ndindex(3,3,3))
    p,q=np.unravel_index(G.argmax(),G.shape)
    assert G[p,q]==tail_fixed.max()
    fixed=common((*start,lines(3)[p],lines(2)[q]))
    best={}
    for w in range(1,7):
        opts=[r for r in layers if r[0]==w]
        gains=np.array([r[3].sum(axis=1) for r in opts])
        best[w]=int(gains.max(axis=0).sum()),opts,gains.argmax(axis=0)
    wt=max(best,key=lambda w:best[w][0])
    _,opts,selected=best[wt]
    policy={():opts[0][1]}
    for s,idx in enumerate(selected):
        _,d,e,A,_,choices=opts[int(idx)]
        policy[(s,)]=e
        state=residual((d,e))[s]
        for t in range(3):
            third=lines4[int(choices[s,t])]
            policy[(s,t)]=third
            kids=state[t,fibres(third)].sum(axis=-1)
            check=sum(penultimate(policy,(s,t,u),kids[u]) for u in range(3))
            assert check==A[s,t],(s,t,check,A[s,t])
    return fixed,policy

def records(n,tag,policy):
    rows=[]
    success=0
    reflection=0
    for s,prob,ok,corr,ds,vec in simulate(n,policy):
        assert (prob*6**n).denominator==1
        rows.append([n,tag,'s'+trits(s),'|'.join(map(trits,ds)),int(prob*6**n),6**n,ok,
                     int(corr is not None),','.join(map(str,corr)) if corr else 'none',vec])
        success+=ok*prob
        if corr: reflection+=prob
    print('Policy',n,tag,success,reflection)
    return rows

def build(D,tree,values,fixed,save=True):
    tree6=summarize6(D,tree,values,fixed)
    policies=policy6(D,tree,fixed,tree6)
    records_all=[]
    for n in (4,5,6):
        for j,mode in enumerate(('fixed','adaptive')):
            policy=small(n,mode) if n<6 else policies[j]
            records_all.extend(records(n,mode,policy))
    reflection=common([tuple(map(int,x)) for x in ('010100000000','0001010000','10100000','010101','1010')])
    records_all.extend(records(6,'reflection-fixed',reflection))
    csv_check('protocols','copies schedule syndrome directions mass denominator accepted reflection correction output_ray',records_all,save)
    read()
    tree5=summarize5()
    csv_check('prefix_values','copies weight second_directions adaptive_mass0 adaptive_mass1 adaptive_mass2 adaptive_total fixed_total denominator',
              table(5,tree5)+table(6,tree6),save)
    sub,desc=[],[]
    for i,((a,b,c),key) in enumerate(D.bases):
        arr=residual((a,b,c))
        desc.append([i,'v'+trits(a),'v'+trits(b),'v'+trits(c),' '.join(map(str,key)),int(fixed[i]),6**6])
        for j,s in enumerate(it.product(range(3),repeat=3)):
            sub.append([i,'s'+trits(s),int(arr[s].sum()),int(values[i,j]),6**6])
    csv_check('triple_classes','orbit first second third site_types fixed_mass denominator',desc,save)
    csv_check('continuations','orbit syndrome branch_mass adaptive_mass denominator',sub,save)
    nodes=[]
    for n,buf in [(5,tree5),(6,tree6)]:
        for j,(w,d,e,V,f,choices) in enumerate(buf):
            W=residual((d,e))
            for s,t in it.product(range(3),repeat=2):
                k='v'+trits(lines4[int(choices[s,t])]) if n==6 else 'terminal-block'
                nodes.append([n,w,j,'v'+trits(e),'s'+str(s)+str(t),int(W[s,t].sum()),int(V[s,t]),k,int(f),6**n])
    csv_check('pairs','copies weight index second syndrome mass adaptive_mass next_direction fixed_total denominator',nodes,save)
    hist=wigner.run()
    csv_check('histograms','weight schedule first_outcome success_mass reference_mass count',hist,save)
    rows=strange.run(4)
    csv_check('amplitudes','copies weight pauli optimal_probability weight0 weight1 weight2 continuation0 continuation1 continuation2',rows,save)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not disable assertions.')
    D,tree=generate6()
    assert (len(tree),len(D.bases),len(D.table))==(256,234,318864)
    vals,fx=eval6(D)
    build(D,tree,vals,fx,'--write' in sys.argv)

