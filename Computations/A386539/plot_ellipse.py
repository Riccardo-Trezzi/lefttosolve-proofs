from pathlib import Path
import math
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Ellipse, Polygon
from verify_ellipse import verify, CENTERED, SHIFTED

ROOT=Path(__file__).resolve().parent
verify()
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':12})
fig,axes=plt.subplots(1,2,figsize=(12,5.9),layout='constrained')
fig.patch.set_facecolor('#f7f8fb')
for ax,center,vertices,title,color in zip(axes,[(0,0),(.5,.25)],[CENTERED,SHIFTED],
    ['Centro sulla griglia\nArea massima 28','Centro (½, ¼)\nArea del poligono 30'],['#405e84','#008b74']):
    ax.set_facecolor('#f7f8fb')
    cx,cy=center
    ax.add_patch(Ellipse(center,8,6,fill=False,lw=2,color='#718096'))
    ax.add_patch(Polygon(vertices,closed=True,facecolor=color,edgecolor=color,alpha=.28,lw=2))
    gx=[];gy=[]
    for x in range(-4,6):
        for y in range(-3,5):
            gx.append(x);gy.append(y)
    ax.scatter(gx,gy,s=8,color='#a0a9b8',zorder=1)
    ax.scatter(*zip(*vertices),s=35,color=color,zorder=3)
    ax.scatter([cx],[cy],marker='+',s=150,color='#c24747',linewidths=2,zorder=4)
    ax.set(xlim=(-4.7,5),ylim=(-3.7,4),aspect='equal',xticks=range(-4,6),yticks=range(-3,5))
    ax.grid(alpha=.2)
    ax.set_title(title,fontsize=17,pad=14,fontweight='semibold')
    for spine in ax.spines.values():spine.set_visible(False)
fig.suptitle('A386539     •     Semiassi 4 e 3     •     30 > 28',fontsize=20,fontweight='bold')
fig.savefig(ROOT/'A386539_controesempio.png',dpi=160,facecolor=fig.get_facecolor())
fig.savefig(ROOT/'A386539_controesempio.svg',facecolor=fig.get_facecolor())
