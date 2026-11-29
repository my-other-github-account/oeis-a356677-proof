import EveryRight40
namespace OMA.S_oeis_a356677
open private NoSq center from UnitedLeft
private theorem span33 {Z H : List ℕ} (w : List ℕ) (ew : w = (H++center)++H)
 (long : 4*Z.length < w.length) (left : NoSq (Z++w)) (right : NoSq (w++Z))
 (ground : ∀ j, w[j]?=some 1 → w[j+1]?≠some 2)
 (end1 : Z[Z.length-2]?=some 1) (end2 : Z[Z.length-1]?=some 2)
 (start : Z.take 9=[0,1,0,2,0,3,0,1,2]) : NoSq ((Z++w)++Z) := by
 intro a p hp hb hs
 let L := Z.length; let N := w.length
 have hz : 9 ≤ L := by have t:=congrArg List.length start;simp [L] at t ⊢;omega
 have wn : N=2*H.length+10 := by simp [N,ew,center];omega
 change 4*L<N at long
 simp only [List.length_append] at hb
 change a+2*p ≤ L+N+L at hb
 by_cases h : a+2*p ≤ L+N
 · apply left a p hp (by simpa [L,N] using h);intro i hi hj
   simpa only [List.getElem?_append_left (l₁:=Z++w) (show i<(Z++w).length by simp only [List.length_append]; change i<L+N;omega), List.getElem?_append_left (l₁:=Z++w) (show i+p<(Z++w).length by simp; change i+p<L+N;omega)] using hs i hi hj
 by_cases k : L ≤ a
 · rw [List.append_assoc] at hs; apply right (a-L) p hp (by simp;change a-L+2*p≤N+L;omega);intro i hi hj
   have e:=hs (L+i) (by omega) (by omega)
   rw [List.getElem?_append_right (l₁:=Z) (by change L≤_;omega),List.getElem?_append_right (l₁:=Z) (by change L≤_;omega)] at e;simpa [L,Nat.add_assoc] using e
 let u:=(Z++w)++Z
 have leftAt (j) (hj:j<L) : u[j]?=Z[j]? := by simp only [u,List.getElem?_append_left (l₁:=Z++w) (show j<(Z++w).length by simp;change j<L+N;omega),List.getElem?_append_left hj]
 have midAt (j) (hj:L≤j) (hj':j<L+N) : u[j]?=w[j-L]? := by simp only [u,List.getElem?_append_left (l₁:=Z++w) (show j<(Z++w).length by simpa [L,N] using hj'),List.getElem?_append_right hj];rfl
 have endAt (j) (hj:L+N≤j) : u[j]?=Z[j-(L+N)]? := by simpa only [u,List.length_append,L,N] using (List.getElem?_append_right (l₁:=Z++w) (l₂:=Z) (by simpa [L,N] using hj))
 change ∀ i, _ → _ → u[i]?=u[i+p]? at hs
 have aa : a=L-1 := by
   by_contra! ne
   have e:=hs (L-2) (by omega) (by omega);have f:=hs (L-1) (by omega) (by omega)
   rw [leftAt _ (by omega),midAt _ (by omega) (by omega),end1] at e
   rw [leftAt _ (by omega),midAt _ (by omega) (by omega),end2] at f
   exact ground _ e.symm (by rw [show L-2+p-L+1=L-1+p-L by omega];exact f.symm)
 have getZ (j) (hj:j<9) : Z[j]?=([0,1,0,2,0,3,0,1,2]:List ℕ)[j]? := by rw [←start,List.getElem?_take_of_lt hj]
 have transfer (j) (hj : L+N+j<a+2*p) : w[N+j-p]?=Z[j]? := by
   have e:=hs (L+N+j-p) (by omega) (by omega)
   rw [midAt _ (by omega) (by omega),endAt _ (by omega)] at e
   simpa only [show L+N+j-p-L=N+j-p by omega,show L+N+j-p+p-(L+N)=j by omega] using e
 have bound : a+2*p≤L+N+8 := by
   by_contra! neg;have e:=transfer 7 (by omega);have f:=transfer 8 (by omega)
   rw [getZ 7 (by decide)] at e;rw [getZ 8 (by decide)] at f
   exact ground _ e (by rw [show N+7-p+1=N+8-p by omega];exact f)
 have midC (j) (lo:H.length≤j) (hi:j<H.length+10) : w[j]?=center[j-H.length]? := by
   rw [ew,List.getElem?_append_left (by simpa [center] using hi),List.getElem?_append_right lo]
 have e:=hs a (by omega) (by omega)
 rw [leftAt _ (by omega),aa,end2,midAt _ (by omega) (by omega),midC _ (by omega) (by omega)] at e
 let d:=p-H.length
 have ed : L-1+p-L-H.length=d-1 := by dsimp [d];omega
 rw [ed] at e
 have r : 6≤d ∧ d≤9 := by dsimp [d];omega
 have dd : d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
 rcases dd with hd|hd|hd|hd <;> rw [hd] at e <;> contradiction
#print axioms span33
end OMA.S_oeis_a356677
