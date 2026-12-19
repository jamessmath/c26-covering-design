from itertools import combinations
from collections import Counter
for filename in ['cover_26_9_3_39.txt','cover_39_unstructured.txt']:
    rows=[tuple(map(int,line.split())) for line in open(filename)]
    blocks=set(map(frozenset,rows))
    points=set(range(1,27))
    if len(rows)!=39 or len(blocks)!=39 or any(len(r)!=9 for r in rows) or any(len(b)!=9 or not b<=points for b in blocks):
        raise ValueError(filename)
    hist=Counter(sum(set(t)<=b for b in blocks) for t in combinations(points,3))
    print(filename,hist)
    if hist[0] or sum(hist.values())!=2600: raise ValueError(filename)
lines=[sum(1<<((i+j)%13) for j in (0,1,3,9)) for i in range(13)]
def sig(m):
    s=0
    for l in lines: s=s*3+(m&l).bit_count()%3
    return s
masks=[6496,6560,6692]
assert all(m.bit_count()==5 and all(m&l!=l for l in lines) for m in masks)
assert all(a&b for a,b in combinations(masks,2))
assert all((sum((m&l).bit_count() for m in masks+[256]))%3==1 for l in lines)
assert sig(masks[0])>sig(masks[1])
print('Case 9 skipped candidate',masks,list(map(sig,masks)))
