"""Draw a rank-three cut on a four-label path."""

# Standard Library
from pathlib import Path

# Third Party
from matplotlib import pyplot as plt
from matplotlib.patches import Circle

navy, teal, gold = '#153457', '#007c76', '#b14c1d'
fig, ax = plt.subplots(figsize=(10.8, 2.85))
fig.subplots_adjust(left=0, right=1, top=1, bottom=0)
ax.set(xlim=(0, 10.8), ylim=(0, 2.85), aspect='equal')
ax.axis('off')


def label(x, y, text, color=navy, weight='normal'):
    ax.text(x, y, text, ha='center', va='center', fontsize=14,
            color=color, weight=weight)


label(2.55, 2.43, 'A cut of rank three', weight='bold')
label(8, 2.43, 'Label counts above the cut', weight='bold')
for i, h in enumerate((1.38, 1.24, 1.08, .44)):
    x = 1.03 + 1.01 * i
    ax.bar(x, h, width=.56, bottom=.52, color=navy if i < 3 else '#a1b6c7')
    label(x, .26, str(i))
ax.plot([.35, 4.7], [1.27, 1.27], '--', color=gold, lw=2)
ax.plot([5, 5], [.3, 2.54], color='#c5d1da')
for i, color in enumerate((teal, navy, gold)):
    x = 5.9 + 1.4 * i
    ax.plot([x, x + 1.4], [1.44]*2, color=color, lw=3,
            ls='--' if i == 1 else '-')
for i in range(4):
    x = 5.9 + 1.4 * i
    ax.add_patch(Circle((x, 1.44), .27, ec=navy, fc='white', lw=2,
                        zorder=3))
    label(x, 1.44, str(int(i < 3)), weight='bold')
    label(x, .9, str(i))
label(8, .3, 'Only edge (2, 3) is unbalanced', gold)
fig.savefig(Path(__file__).with_name('hero.png'), dpi=250)
