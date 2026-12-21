# A weighted profile restriction at terminal size 25

**PROVEN, independently reviewed hand proof.** Let A⊆[1,546] be saturated
and sum-free, contain 546, and have |A|=25. Put

    p = |A∩[1,90]|,  h = |A∩[274,545]|,  q = |A∩[364,545]|.

Then

    215p + 75h + 200q < 4392.

This is a necessary condition on the profile, not an exclusion of every
25-site terminal set. It does not close `Large` or S(6).

## Weighted estimate

Use the [weighted count](two-insertions.md#weighted-count) with t=π/364,
w(x)=1−cos(tx), and W=∑ₓ₌₁⁵⁴⁶ w(x)>662. Saturation makes the admissible
insertion set empty, so its weighted coverage inequality gives

    W ≤ k²+k+1/4 + ∑_{b∈A} f(b),
    f(b) = 1_{b≤273 or b=546} sin²(tb) − cos(tb/2) + sin(tb).

Here k=25 and k²+k+1/4=650.25. The weighted argument allows doubled
summands, and the endpoint 546 is treated once as in the linked count.
The following bounds apply to the remaining 24 elements:

* f(b)≤11/8 generally;
* f(b)≤3/10 on [1,90];
* f(b)≤1 on [274,363];
* f(b)≤0 on [364,545].

Also f(546)=√2/2<0.71. For the low interval, put u=πb/364<π/4.
Then sin²u≤1/2, sin u≤√2/2<0.71, and cos(u/2)≥cos(π/8)>0.92;
therefore f(b)<0.29<3/10. For the highest interval the indicator vanishes
and sin u−cos(u/2)≤0. The general and remaining high bounds follow from
the linked weighted estimate.

Starting from 11/8 for each of the 24 non-endpoint elements, the low
interval saves at least 215/200 per site, the high interval [274,545] at
least 75/200, and its subinterval [364,545] a further 200/200. Hence

    662 < W < 683.96 − (215p + 75h + 200q)/200,

which gives the stated strict inequality. The three intervals are counted
with the indicated overlap: q is a subset of h.
