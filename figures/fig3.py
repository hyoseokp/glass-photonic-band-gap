"""Figure 4 of the article (Fig. 3 of version 1): (a) largest transmission over all lateral Bloch vectors, (b),(c) section through a slab of 16 cells lit by a beam, below and at the centre of the complete gap"""
import os,sys
G='_G1' if 'G1' in sys.argv[1:] else ''  # python fig3.py G1: the crystal silica_1.444_G1
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/'
import json,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap as C
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.direction':'in','ytick.direction':'in','xtick.top':True,'ytick.right':True,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.minor.width':.4,'ytick.minor.width':.4,'pdf.fonttype':42,'mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic'})
S=ROOT+'data/slabs/';SH={10:'#9db4f7',20:'#1f4fe0',30:'#0a1f66'};O='#e3171f';INK='#191919'
r=next(v for v in json.load(open(S+f'silica_1.444{G}.json')) if v['N']==64);mid=sum(r['gap'])/2;x=np.array(r['f'])/mid
fig=plt.figure(figsize=(7.0,2.4));p=fig.add_axes([.066,.165,.385,.755]);u=(lambda v:1.55/v) if G else (lambda v:v)  # G1: wavelength in um with the gap centered at 1.55 um
p.axvspan(*[u(g/mid) for g in r['gap']],color=O,alpha=.18,lw=0,zorder=0)
for L,T in zip(r['L'],r['largest']):p.plot(u(x),T,color=SH[L],lw=1.4,label=f'{L} cells')
p.set(yscale='log',xlabel='Wavelength (µm)' if G else 'Relative frequency',ylabel='Largest transmittance',xlim=(u(1.011),u(.988)) if G else (.988,1.011),ylim=(5e-8 if G else 1e-7,1));p.set_xticks(*(([1.54,1.55,1.56],) if G else ([.99,.995,1,1.005,1.01],['0.990','0.995','1.000','1.005','1.010'])));p.set_yticks([1e-6,1e-4,1e-2,1]);p.yaxis.set_minor_locator(matplotlib.ticker.LogLocator(numticks=12));p.yaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
p.legend(loc='lower right',frameon=False,labelcolor=INK,handlelength=1.5,labelspacing=.3);p.set_title('Silica, index 1.444',fontsize=8,pad=4);fig.text(.066,.962,'(a)',va='center',color=INK)
d=np.load(D+f'beam_silica{G}.npz');i=json.loads(str(d['info']));Z,X=d['depth'],d['x'];th=(i['z1']-i['z0'])/i['lam'];fr=d['frequency'];J=d['intensity'].astype(float)
cm=C.from_list('k',[(0,'#05060f'),(.3,'#1a2f8f'),(.55,'#1f4fe0'),(.78,'#e3171f'),(.93,'#ff9a8a'),(1,'#ffffff')])
for q,k in enumerate((0,1)):
    I=np.log10(np.maximum(J[k],1e-7));a=fig.add_axes([.52,.56-.395*q,.395,.36]);h=a.imshow(I[::-1],extent=(Z[0],Z[-1],X[0],X[-1]),cmap=cm,vmin=-5,vmax=0,aspect='auto',interpolation='antialiased');a.set_xlim(-13,53);a.set_ylim(-10.3,10.3)
    for v in (0,th):a.axvline(v,color='w',lw=.5,ls=(0,(4,3)))
    a.set_yticks([]);a.set_xticks([0,20,40]);a.tick_params(color='w',labelbottom=q==1,top=False);a.text(.915,.08,'Frequency %.3f'%(fr[k]/mid),transform=a.transAxes,color='w',ha='right',fontsize=7,bbox=dict(fc='#05060f',ec='none',alpha=.65,pad=1.2));fig.text(.49,.9-.395*q,'(%s)'%'bc'[q],color=INK,va='center')
a.set_xlabel('Depth / wavelength');c=fig.colorbar(h,cax=fig.add_axes([.924,.165,.01,.755]));c.set_ticks([-4,-2,0],labels=['10$^{-4}$','10$^{-2}$','1']);c.ax.tick_params(size=2);c.set_label('Intensity',labelpad=0);c.outline.set_linewidth(.5)
H=OUT+'fig3'+G;fig.savefig(H+'.png',dpi=400);fig.savefig(H+'.pdf',dpi=600);print({L:min(T) for L,T in zip(r['L'],r['largest'])})
