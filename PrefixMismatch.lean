import ChainAlignment
namespace OMA.S_oeis_a356677
open private Z B big big_step stable39 pk_pairs pk_code liftLast center ruler from UnitedLeft
set_option maxRecDepth 64000
private theorem Bbound (x) (hx : x ∈ B) : x ≤ 3 := by
 have hb : B.all (· ≤ 3) := by decide
 exact of_decide_eq_true (List.all_eq_true.mp hb x hx)
private theorem largerMismatch (n k : ℕ) : ∃ j, j<(big B n).length ∧ j<(big B (n+1+k)).length ∧
 (big B n)[j]? ≠ (big B (n+1+k))[j]? := by
 obtain ⟨t,ht,_⟩ := pk_pairs (pk_code Bbound n)
 change big B n = t++[n+3+1] at ht
 have step : big B (n+1) = ((t++[n+3+1+1]) ++ ruler (n+5)) ++ center ++ ((t++[n+3+1+1]) ++ ruler (n+5)) := by
   rw [big_step,ht];rw [show liftLast (t++[n+3+1])=t++[n+3+1+1] from List.modifyLast_concat _ _ _]
 have b : t.length+1 < (big B (n+1)).length := by rw [step];simp only [List.length_append,List.length_singleton];omega
 obtain ⟨h,b'⟩:=stable39 Bbound b k
 refine ⟨t.length,by rw [ht];simp,by omega,?_⟩
 have e:=congrArg (fun w : List ℕ => w[t.length]?) h
 simp only [List.getElem?_take_of_lt (Nat.lt_succ_self _)] at e
 rw [e,ht,step];simp only [List.append_assoc,List.getElem?_append_right (le_refl t.length),Nat.sub_self,List.cons_append,List.nil_append,List.getElem?_cons_zero,ne_eq,Option.some.injEq];omega
#print axioms largerMismatch
end OMA.S_oeis_a356677
