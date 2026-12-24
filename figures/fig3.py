"""Figure 3: largest transmission of slabs over all lateral Bloch vectors; (a) index 1.52, (b) silica"""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/';
import json,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.direction':'in','ytick.direction':'in','xtick.top':True,'ytick.right':True,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.minor.width':.4,'ytick.minor.width':.4,'pdf.fonttype':42,'mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic'})
S=ROOT+'data/slabs/';SH={10:'#9db4f7',20:'#1f4fe0',30:'#0a1f66'};O='#e3171f';INK='#191919';fig,ax=plt.subplots(1,2,figsize=(6.8,2.4),sharey=True)
for p,(f,lab,n) in zip(ax,((S+'index_1.52.json','Index 1.52','a'),(S+'silica_1.444.json','Silica, index 1.444','b'))):
    r=json.load(open(f))[0];c0=sum(r['gap'])/2;x=np.array(r['f'])/c0;p.axvspan(*[g/c0 for g in r['gap']],color=O,alpha=.18,lw=0,zorder=0)
    for L,T in zip(r['L'],r['largest']):T=np.array(T);p.plot(x,T,color=SH[L],lw=1.3,label=f'{L} cells');w=np.abs(x-1)<.003;n=='b' or p.text(1.0001,T[w].min()/2,f'{L} cells',ha='center',va='top',color=INK,fontsize=7.5)
    p.set(yscale='log',xlabel='Frequency / mid-gap frequency',xlim=(.988,1.011),ylim=(2e-11,1));p.set_xticks([.99,.995,1,1.005,1.01],['0.990','0.995','1.000','1.005','1.010']);p.text(.03,.05,lab,transform=p.transAxes,ha='left',va='bottom');p.set_yticks([1e-9,1e-6,1e-3,1]);p.yaxis.set_minor_locator(matplotlib.ticker.LogLocator(numticks=12));p.yaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
    print(lab,'N',r['N'],'lateral',r['m'],{L:'%.1e'%min(T) for L,T in zip(r['L'],r['largest'])})
ax[1].legend(loc='lower right',bbox_to_anchor=(1.,.16),frameon=False,fontsize=7.5,labelcolor=INK,handlelength=1.5,labelspacing=.3,borderpad=0);ax[0].set_ylabel('Largest transmission');fig.tight_layout(pad=.4,rect=(0,0,1,.955))
for p,s in zip(ax,'ab'):b=p.get_position();fig.text(b.x0-.03,.962,f'({s})',ha='left',va='center',color=INK)
fig.savefig(OUT+'fig3.png',dpi=400);fig.savefig(OUT+'fig3.pdf')
