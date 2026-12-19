"""Run from certificates/. Check explicit isomorphisms to the Lean cyclic plane."""
import contextlib, io, runpy
from collections import Counter
from itertools import combinations
with contextlib.redirect_stdout(io.StringIO()):
    data = runpy.run_path('prove_case_L.py')
P = range(13)
target = {frozenset((i+d)%13 for d in (0,1,3,9)) for i in P}
universe = set(map(frozenset,combinations(P,4)))
def maximal(lines, candidates, excluded):
    if not candidates and not excluded:
        yield lines
    while candidates:
        x = min(candidates,key=sorted)
        candidates.remove(x)
        adj = {y for y in candidates|excluded if len(x&y)==1}
        yield from maximal(lines|{x}, candidates&adj, excluded&adj)
        excluded.add(x)
def trace(lines, order):
    return Counter(tuple(i in line for i in order) for line in lines)
def match(lines, images):
    if len(images)==13:
        return images
    need = trace(lines,range(len(images)+1))
    for i in P:
        if i in images: continue
        trial = images+[i]
        if trace(target,trial)==need:
            out = match(lines,trial)
            if out is not None: return out
for name,expected in [('A',8),('B',2),('C',0)]:
    seed = {frozenset(i for i in P if m>>i&1) for m in data['seed_'+name]}
    opts = {x for x in universe if all(len(x&y)==1 for y in seed)}
    if name=='C' and opts: raise ValueError('unexpected extension')
    total=0
    for lines in maximal(seed,opts,set()):
        if name=='C': continue
        a=match(lines,[])
        if not a or sorted(a)!=list(P) or {frozenset(a[i] for i in l) for l in lines}!=target:
            raise ValueError(lines)
        total+=1
        print(name,total,'source coordinates 0..12 map to',a)
    if total!=expected: raise ValueError(total)
print('PASS. All ten complete planes match the cyclic line family. Seed C has no extension.')
