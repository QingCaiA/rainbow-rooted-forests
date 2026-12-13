"""Finite graph diagnostics independent of Lean. Python 3.12, no packages."""
from itertools import product
from collections import deque
import hashlib
from pathlib import Path

# Build unlabelled simple edges, then derive structural certificates from edges only.
def build(edges, lengths, extra):
    g = {i: set() for i in range(len(lengths))}
    def edge(u, v):
        assert u != v and u not in g[v]
        g[u].add(v)
        g[v].add(u)
    for a,b in edges:
        edge(a,b)
    for v,row in enumerate(lengths):
        for length in list(row) + [s for i,s in extra if i == v for _ in range(2)]:
            x = v
            for _ in range(length):
                y = len(g)
                z = y + 1
                g[y],g[z] = set(),set()
                edge(x,y)
                edge(x,z)
                edge(y,z)
                x = z
    return g

def certificate(g):
    edges = {(u,v) for u in g for v in g[u] if u < v}
    faces = {tuple(sorted((u,v,w))) for u,v in edges for w in g[u] & g[v]}
    bridge = {(u,v) for u,v in edges if not (g[u] & g[v])}
    assert len(edges) == len(bridge)+3*len(faces)
    base = set().union(*bridge)
    tree = {u: set() for u in base}
    for u,v in bridge:
        tree[u].add(v)
        tree[v].add(u)
    assert len(bridge)+1 == len(base)
    q = deque([min(base)])
    done = set()
    while q:
        u = q.popleft()
        if u not in done:
            done.add(u)
            q.extend(tree[u]-done)
    assert done == base
    # Connected components of triangles, forbidding transitions through a base vertex.
    rows = {u: [] for u in base}
    while faces:
        part = {faces.pop()}
        while True:
            vertices = set().union(*part)
            grow = {f for f in faces if set(f) & (vertices-base)}
            if not grow: break
            faces -= grow
            part |= grow
        u, = vertices & base
        assert len(vertices)==2*len(part)+1
        assert sum(u in f for f in part)==1
        assert all(sum(not set(f).isdisjoint(t) for t in part if f!=t)<=2 for f in part)
        rows[u].append(len(part))
    r = max(map(max,rows.values()))
    assert all(len(row)>=2 for row in rows.values())
    full = {v for v,L in rows.items() if L.count(r)>=2}
    assert full and all(max(rows[v])<r for v in base-full)
    # Strip all short leaves simultaneously until only the span of full vertices remains.
    keep = set(base)
    while True:
        drop = {v for v in keep-full if len(tree[v]&keep)<=1}
        if not drop: break
        keep -= drop
    # In the short-span case separately certify the bound on exits.
    exits = sum(len(tree[u]-keep) for u in keep)
    if len(keep)<=2:
        assert exits <= 1
    return 2*r+(2 if len(keep)>=3 else 1), len(keep)-1, exits

def checks():
    prereg = Path(__file__).with_name("PREDICTION.md")
    print("Frozen file SHA-256",hashlib.sha256(prereg.read_bytes()).hexdigest())
    cases = [
      ("path",[(i,i+1) for i in range(6)],[(3,3),(2,1),(2,1),(1,1),(2,2),(1,2),(1,1)],
       {None:7,0:7,1:7,2:8,4:8,6:8}),
      ("fork",[(0,1),(1,2),(2,3),(2,4),(4,5),(2,6),(6,7),(7,8)],
       [(4,4)]+[(1+i%3,1) for i in range(1,9)],{None:9,1:9,2:10,4:10,5:10,8:10})]
    for tag,edges,rows,expected in cases:
        r = max(rows[0])
        for site,d in expected.items():
            g = build(edges,rows,[] if site is None else [(site,r)])
            c,span,exits = certificate(g)
            print(tag,site,len(g),"vertices; span edges",span,"exits",exits,"expected",d,"certificate",c)
            assert d==c
        requests = list(product(range(len(rows)), range(1,r+1)))
        for u,v in product(requests,repeat=2):
            c = certificate(build(edges,rows,[u,v]))[0]
            assert c==2*r+1+int(any(i>=2 and s==r for i,s in [u,v]))
        print(tag,len(requests)**2,"ordered two-step checks")
    print("PASS finite diagnostics only; no thresholds inferred numerically")

if __name__=="__main__":
    checks()
