"""Draw both exact targets in the r=3 comparison, using the same coordinates."""
from pathlib import Path
def draw():
    parts=['<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="474" viewBox="0 0 1120 474" role="img" aria-labelledby="title desc">',
           '<title id="title">Identical radius-two balls, different growth rates</title>',
           '<desc id="desc">Each panel has a four-vertex horizontal path. Two chains of length three are added at site one on the left and site two on the right. Gold edges mark the new chains.</desc>',
           '<rect width="1120" height="474" fill="#f8f7f2"/>',
           '<path d="M560 28 V446" stroke="#d9d6cc"/>']
    def put(x,y,t,size=16,col='#1b3244',weight=500):
        parts.append(f'<text x="{x}" y="{y}" text-anchor="middle" font-family="Arial,sans-serif" font-weight="{weight}" font-size="{size}" fill="{col}">{t}</text>')
    def line(x,y,u,v,color,w=2):
        parts.append(f'<path d="M{x:.1f} {y:.1f}L{u:.1f} {v:.1f}" fill="none" stroke="{color}" stroke-width="{w}" stroke-linecap="round"/>')
    def dot(x,y,c,r=3.3):
        parts.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{c}"/>')
    def arm(x,y,L,dx,dy,c):
        for _ in range(L):
            xx,yy=x+dx,y+dy
            side = (-1 if dx and dy<0 else 1)*.38
            u,v=x+dx/2+dy*side,y+dy/2-dx*side
            line(x,y,u,v,c)
            line(u,v,xx,yy,c)
            line(x,y,xx,yy,c)
            dot(u,v,c)
            dot(xx,yy,c)
            x,y=xx,yy
    for s in [1,2]:
        off=(s-1)*560
        put(off+280,39,f"Root {s}     /     exponent "+("8/7" if s==1 else "9/8"),22,weight=700)
        put(off+280,66,"One bridge" if s==1 else "Two bridges",15,'#406476')
        for i in range(4):
            x,y=off+74+137*i,252
            if i<3:
                line(x,y,x+137,y,"#1a3549" if i<s else "#a7b8bd",4)
            for side in [-1,1]:
                arm(x,y,3 if i==0 else 2,0,side*48,"#117969" if i==0 else "#638393")
                if i==s:
                    arm(x,y,3,29,side*40,"#b45017")
        for i in range(4):
            x,y=off+74+137*i,252
            dot(x,y,'#b45017' if i==s else '#1b3244',13)
            put(x,y+5,str(i),15,'white',700)
        put(off+280,442,"Two new 3-triangle arms in orange",15,"#994413")
    return '\n'.join(parts+['</svg>',''])
if __name__=="__main__":
    Path(__file__).with_name("comparison.svg").write_bytes(draw().encode())
