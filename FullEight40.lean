import HalfEight40
namespace OMA.S_oeis_a356677
open private NoSq liftLast big B ruler Z baseD bd37 allRaised37 frontD center TopEnd top_only last_cat_at unraisedSucc38 pk_pairs pk_code top_ruler ruler_le38 big_step from UnitedLeft
open private halfEight40 from HalfEight40
set_option maxRecDepth 64000
set_option maxHeartbeats 1200000
private theorem short40 {A B t : List ℕ} {m : ℕ} (ta : TopEnd A m) (tb : TopEnd B m)
 (len : B.length ≤ A.length) (hm : m ∉ center) (ht : m ∉ t) (tl : t.length<10)
 (hw : NoSq (((A++B)++center)++(A++B))) (hs : NoSq ((A++B)++t)) : NoSq ((((A++B)++center)++(A++B))++t) := by
 let H:=A++B;let U:=H++center;let w:=U++H
 change NoSq (w++t);change NoSq w at hw;change NoSq (H++t) at hs
 intro a p hp hb eq
 simp only [List.length_append] at hb
 have ulen : U.length=H.length+10 := by simp [U,center]
 have wlen : w.length=U.length+H.length := List.length_append
 have hlen : H.length=A.length+B.length := List.length_append
 by_cases small : a+2*p ≤ w.length
 · apply hw a p hp small;intro i hi hj
   simpa only [List.getElem?_append_left (show i<w.length by omega),List.getElem?_append_left (show i+p<w.length by omega)] using eq i hi hj
 by_cases inside : U.length ≤ a
 · have ee : w++t = U++(H++t) := List.append_assoc ..
   rw [ee] at eq
   apply hs (a-U.length) p hp (by simp;omega);intro i hi hj
   have e:=eq (U.length+i) (by omega) (by omega)
   rw [List.getElem?_append_right (l₁:=U) (by omega),List.getElem?_append_right (l₁:=U) (by omega)] at e;simpa [Nat.add_assoc] using e
 have last : (w++t)[w.length-1]?=some m := by
   rw [List.getElem?_append_left (by omega)];change (U++H)[(U++H).length-1]?=_
   have pos : B.length>0 := by obtain ⟨v,h,_⟩ := tb;simp [h]
   rw [List.getElem?_append_right (by simp;omega),show (U++H).length-1-U.length=H.length-1 by simp;omega];exact last_cat_at tb
 have mid : a+p ≤ w.length-1 := by
   by_contra! e;have h:=eq (w.length-1) (by omega) e
   rw [last,List.getElem?_append_right (by omega)] at h;exact ht (List.mem_of_getElem? h.symm)
 let j:=w.length-1-p
 have jj : j+p=w.length-1 := by dsimp [j];omega
 have e:=eq j (by dsimp [j];omega) (by dsimp [j];omega)
 rw [jj,last,List.getElem?_append_left (by omega)] at e
 change (U++H)[j]?=some m at e
 have bound : H.length ≤ j := by omega
 have inH : U.length ≤ j := by
   by_contra! h;rw [List.getElem?_append_left h] at e;change (H++center)[j]?=_ at e
   rw [List.getElem?_append_right bound] at e;exact hm (List.mem_of_getElem? e)
 rw [List.getElem?_append_right inH] at e
 change (A++B)[j-U.length]?=some m at e
 by_cases x : j-U.length<A.length
 · rw [List.getElem?_append_left x] at e;have := top_only ta e;omega
 · rw [List.getElem?_append_right (by omega)] at e;have := top_only tb e;omega
private theorem fullEight40 (n : ℕ) : NoSq (big B (n+1) ++ Z.take 8) := by
 have eB : B = frontD ++ [1,2,0,1,0,3] := (show B=baseD from rfl).trans bd37
 have hB : ∀ x ∈ frontD ++ [1,2,0,1,0,3], x ≤ 3 := by
   have h : (frontD ++ [1,2,0,1,0,3]).all (· ≤ 3) := by decide
   exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
 have ih := allRaised37 n
 rw [bd37] at ih
 have base : 32 ≤ (big B 0).length := by decide
 have hw : NoSq (big B (n+1)) := by
   rw [eB] at base ⊢; exact unraisedSucc38 _ _ hB base ih
 have hs := halfEight40 n
 rw [big_step] at hw ⊢
 apply short40 (m:=n+5) _ (top_ruler _) (ruler_le38 B base n) (by simp [center]) _ _ hw hs
 · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
   change big _ n = _ at e
   rw [eB,e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
   exact ⟨t,rfl,fun x hx => by have := ht x hx;omega⟩
 · rw [show Z.take 8=[0,1,0,2,0,3,0,1] by decide];simp
 · exact lt_of_le_of_lt (List.length_take_le ..) (by decide : 8<10)
#print axioms fullEight40
end OMA.S_oeis_a356677
