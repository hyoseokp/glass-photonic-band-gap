# Common part of the programs of this folder: the dense plane-wave solver of the package (independent/planewaves.py), the short
# names of the crystals, the saved Fourier coefficients and the folder for new results (work/, or the environment variable CHECK_DIR).
import os, sys
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.dirname(os.path.dirname(HERE)); sys.path.insert(0,ROOT)
import independent.planewaves as pw
from independent.planewaves import *
D=os.path.join(os.path.abspath(os.environ.get('CHECK_DIR',os.path.join(HERE,'work'))),''); os.makedirs(D,exist_ok=True)
NPROC=int(os.environ.get('CHECK_PROCS','8'))
FILES={'f152':'index_1.52','f1444':'silica_1.444','f1400':'index_1.40'}
def path(name): return os.path.join(ROOT,'crystals',FILES[name]+'.json')
class Level(pw.Level):
    def __init__(s,name): super().__init__(path(name))
class Crystal(pw.Crystal):
    def __init__(s,name=None,**kw): super().__init__(path(name),**kw)
class Saved(pw.Crystal):
    """Crystal from the coefficients written by fc_save.py"""
    def __init__(s,file):
        z=np.load(D+file); s.A=z['A']; s.R=float(z['R']); s.n=int(z['n']); s.fill=float(z['fill']); s.mm=int(z['mm']); s.K=2*s.mm+1; s.f=z['f']
        s.N={(a,b):z['N%d%d'%(a,b)] for a in range(3) for b in range(a,3)}; s.G=2*np.pi*np.linalg.inv(s.A).T; s.V=abs(np.linalg.det(s.A)); s.kn2=(3*np.pi**2*s.n/s.V)**(2/3)
def channels():
    """The three channels of the silica crystal in the form that channel_level() needs (centre in primitive coordinates)."""
    d=json.load(open(os.path.join(ROOT,'crystals','channels_silica_1.444.json'),encoding='utf-8'))
    return dict(A=A_BCC.tolist(),radius=d['radius'],holes=[dict(c=(np.array(h['centre'])@np.linalg.inv(A_BCC)).tolist(),ends=h['vectors']) for h in d['holes']])
