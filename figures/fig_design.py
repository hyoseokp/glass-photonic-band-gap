"""Figure 3 (version 2 of the article): design of the silica crystal, (a) one step of the optimization, drawn with data of the crystal silica_1.444 (section z=0, bands, |E|^2 of the edge modes from figures/edge_fields.py) and of its successor G1, (b) path from random coefficients to the crystal, sections of the stored crystals (repository search_history/, crystals/)"""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/'
import json,sys,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
from matplotlib.colors import ListedColormap,LinearSegmentedColormap
P=ROOT;sys.path.insert(0,P);from crystal import load,level
plt.rcParams.update({'font.size':8,'font.family':'Arial','pdf.fonttype':42,'mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic','mathtext.bf':'Arial:bold'})
B,O,INK,W,HT='#1f4fe0','#e3171f','#191919',3.4,3.78
old=load(P+'crystals/silica_1.444.json');new=load(P+'crystals/silica_1.444_G1.json');low=load(P+'crystals/near_closing/index_1.3835.json');h=np.array(old['hkl'])
def rec(f,i):    # record of the search: y = (y0, 2^.5 Re, -2^.5 Im), pairs in the order of the crystal file; the fraction of silica is checked against the record
    r=json.loads(open(P+'search_history/'+f+'.jsonl').read().split('\n')[i-1]);y=np.array(r['y']);n=(len(y)-1)//2;return dict(hkl=h[:n],re=y[1:1+n]/2**.5,im=-y[1+n:]/2**.5,y0=y[0],fill=r['fill'])
C=[rec('stage1_scalar_start/records/R208_0',1),rec('stage4_silica_479_pairs/records/H1444',5),old,new,low];Lv=[level(c,192) for c in C]
for c,l in zip(C,Lv):print(len(c['re']),'pairs, silica %.4f'%(l>0).mean(),'record',c.get('fill'));assert 'fill' not in c or abs((l>0).mean()-c['fill'])<.003
f=plt.figure(figsize=(W,HT));A=f.add_axes([0,0,1,1]);A.set(xlim=(0,W),ylim=(0,HT));A.axis('off')
T=lambda x,y,t,va='center',**k:A.text(x,y,t,ha=k.pop('ha','center'),va=va,color=INK,**{'fontsize':8,**k})
arr=lambda p,q:A.annotate('',q,p,arrowprops=dict(arrowstyle='-|>,head_width=.14,head_length=.28',color=INK,lw=1.1,shrinkA=0,shrinkB=0))
def pic(x,y,s,sy=None):
    q=f.add_axes([(x-s/2)/W,y/HT,s/W,(sy or s)/HT]);q.set(xticks=[],yticks=[]);[z.set(lw=.7,color=INK) for z in q.spines.values()];return q
# (a)
s=.76;xl,xr,yt,yb=.86,2.5,2.69,1.6;z=slice(0,97);e=(0,.5,0,.5)
S=lambda l:l[z,z,0].T
q=pic(xl,yt,s);u=np.linspace(0,.5,97);q.contourf(u,u,S(Lv[2]),[0,9],colors=[B]);T(xl,yt+s+.09,'Geometry $L(\\mathbf{r})>0$')
d=np.load(P+'data/figures/bands_silica_1.444.npz',allow_pickle=True);a=(3*208/(4*np.pi))**(1/3);w=np.sqrt(d['bands'])*a;j=w.shape[1]//2;x=d['x'];lo,up=w[:,j-1].max(),w[:,j].min();m=(lo+up)/2
q=pic(xr,yt,s);[q.plot(x,w[:,i],color='#c4c4c4',lw=.4) for i in range(w.shape[1]) if i not in(j-1,j)];q.plot(x,w[:,j-1],color=B,lw=1);q.plot(x,w[:,j],color=O,lw=1);i,k=w[:,j-1].argmax(),w[:,j].argmin()
q.plot(x[i],lo,'o',ms=3.6,color=B,mec='w',mew=.5,clip_on=False,zorder=5);q.plot(x[k],up,'o',ms=3.6,color=O,mec='w',mew=.5,zorder=5);q.axhspan(lo,up,color=O,alpha=.15,lw=0);q.set(xlim=(x[0],x[-1]),ylim=(m*.9945,m*1.0055))
q.text(.97,.9,'$\\omega_{N+1}$',transform=q.transAxes,ha='right',va='center',color=O,fontsize=8,bbox=dict(fc='w',ec='none',pad=.6));q.text(.97,.1,'$\\omega_N$',transform=q.transAxes,ha='right',va='center',color=B,fontsize=8,bbox=dict(fc='w',ec='none',pad=.6));T(xr-.02,yt+s+.155,'Band edges over the\nfull Brillouin zone',linespacing=1.05)
g=np.load(P+'data/figures/edge_fields_silica_1.444.npz');D=(g['209']-g['208'])[:81,:81].T;v=np.percentile(abs(D),98);print('field difference scale',v)
q=pic(xr,yb,s);q.imshow(D,origin='lower',extent=e,cmap=LinearSegmentedColormap.from_list('d',[B,'w',O]),vmin=-v,vmax=v,interpolation='bilinear');q.contour(np.linspace(0,.5,97),np.linspace(0,.5,97),S(Lv[2]),[0],colors=INK,linewidths=.6);T(xr,yb-.12,'$\\partial\\omega_N/\\partial c_\\mathbf{h}$,  $\\partial\\omega_{N+1}/\\partial c_\\mathbf{h}$')
q=pic(xl,yb,s);q.contourf(u,u,S(Lv[3]),[0,9],colors=['#a9bdf6']);q.contour(u,u,S(Lv[2]),[0],colors=INK,linewidths=.6);q.contour(u,u,S(Lv[3]),[0],colors=O,linewidths=.9);T(xl,yb-.12,'$c_\\mathbf{h}\\rightarrow c_\\mathbf{h}+\\delta c_\\mathbf{h}$')
g=.05;arr((xl+s/2+g,yt+s/2),(xr-s/2-g,yt+s/2));arr((xr,yt-g),(xr,yb+s+g));arr((xr-s/2-g,yb+s/2),(xl+s/2+g,yb+s/2));arr((xl,yb+s+g),(xl,yt-g))
xm,ym=(xl+xr)/2,(yt+yb+s)/2;T(xm,ym+.24,r'Maximize $\Delta\omega$',fontsize=8);T(xm,ym-.02,r'$\Delta\omega=\min_\mathbf{k}\,\omega_{N+1}(\mathbf{k})-\max_\mathbf{k}\,\omega_N(\mathbf{k})$',fontsize=8)
q=f.axes[2];q.annotate('',(.42,up),(.42,lo),xycoords=('axes fraction','data'),arrowprops=dict(arrowstyle='<|-|>,head_width=.1,head_length=.18',color=INK,lw=.7,shrinkA=0,shrinkB=0));q.text(.48,m,r'$\Delta\omega$',transform=q.get_yaxis_transform(),ha='left',va='center',color=INK,fontsize=8)
# (b)
X=[.355+.6725*i for i in range(5)];v=.54;y=1.14;s=.54;y0=.265;bh=.36
for x,t in zip(X,('Scalar-wave\ninitialization','Electro-\nmagnetic\noptimization','Cutoff\nraised to\n$4.0k_0$','Cutoff\nraised to\n$7.7k_0$','Further\nindex\nreduction')):A.add_patch(FancyBboxPatch((x-v/2,y-bh/2),v,bh,boxstyle='round,pad=0,rounding_size=.05',fc=O+'18',ec=O,lw=.8));T(x,y,t,fontsize=7,linespacing=1.1)
for x,l,t in zip(X,Lv,('$n=1.73$','$n=1.444$\ngap 0.23%','$n=1.444$\ngap 0.31%','$n=1.444$\ngap 0.375%','$n=1.3835$\ngap 0.007%')):
    q=pic(x,y0,s);q.imshow((l[:,:,0]>0).T,origin='lower',cmap=ListedColormap(['w',B]),interpolation='nearest');T(x,y0-.04,t,va='top',fontsize=7,linespacing=1.2)
ar=dict(arrowstyle='-|>,head_width=.12,head_length=.2',color=INK,lw=.9,shrinkA=0,shrinkB=0)
for p,q in zip(X,X[1:]):A.annotate('',(q-v/2-.005,y),(p+v/2+.005,y),arrowprops=ar)
for x in X:A.annotate('',(x,y0+s+.015),(x,y-bh/2-.005),arrowprops=ar)
for x,y,t in((.03,3.69,'(a)'),(.03,1.46,'(b)')):T(x,y,t,ha='left',fontsize=8)
o=ROOT+'figures/fig_design';f.savefig(o+'.png',dpi=400);f.savefig(o+'.pdf',dpi=600)
