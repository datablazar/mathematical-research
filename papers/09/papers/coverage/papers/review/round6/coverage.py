"""Seven-row interval example. Exact integer checks, no solver required."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")

rows = [
    [(32,192),(-96,0),None],
    [None,(32,192),(-96,0)],
    [(-96,0),None,(32,192)],
    [(0,1),(-31,-30),(-62,32)],
    [(0,90),(58,61),(29,32)],
    [(0,7),(-25,57),(25,32)],
    [(0,15),(-17,-2),(-34,32)]
]
assert all(l < u for row in rows for a in row if a for l,u in [a])

def fits(row, y, omit):
    intervals = [(a[0]+y[j],a[1]+y[j]) for j,a in enumerate(row) if a and j != omit]
    return max(l for l,_ in intervals) <= min(u for _,u in intervals)

for col,y in enumerate([(0,0,32),(0,-32,-32),(0,32,0)]):
    assert all(fits(row,y,col) for row in rows)
print("Three column deletions fit")
# Entries give one-based omitted columns in each row. Zero retains the row.
draws = [(0,-64,-32),(0,2,34),(0,32,-32),(0,32,-18)]
omissions = [(1,0,0,1,1,1,1),(2,0,3,2,0,3,0),(0,2,0,3,2,2,2),(0,3,1,0,3,0,3)]
for j,row in enumerate(rows):
    assert sorted(o[j] for o in omissions if o[j]) == [i+1 for i,a in enumerate(row) if a]
    for y,o in zip(draws,omissions):
        assert fits(row,y,o[j]-1)
print("Four equal draws omit each cell once")
# Eliminate x. Check a positive forward cycle in each necessary case.
def bounds(idx):
    return tuple(max(rows[r][i][0]-rows[r][k][1] for r in idx
                     if rows[r][i] and rows[r][k]) for i,k in [(0,1),(1,2),(2,0)])

assert [bounds(sub) for sub in combinations(range(3,7),3)] == [
    (30,26,18),(30,26,-49),(30,-49,18),(2,26,18)]
families = [a+b for count,full in [(3,0),(2,1),(1,3)]
            for a in combinations(range(3),count)
            for b in combinations(range(3,7),full)]
assert len(families)==25 and min(sum(bounds(s)) for s in families)==1
print("25 positive cycles certify missed weight >= 6 of 24, Q = 3/4")
# Negative controls: changing one integer destroys the proposed
# certificate or makes a claimed positive cycle only tight.
assert not fits(rows[3], (0,-65,-32), 0)
assert min(sum(bounds(s))-1 for s in families)==0
print("Moving one offset violates a retained pair. Expanding by 1/6 exhausts the smallest strict margin.")
