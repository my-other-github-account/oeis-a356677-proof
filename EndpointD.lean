import PrefixMismatch
namespace OMA.S_oeis_a356677
open private Z B big from UnitedLeft
open private beforeLast from PositiveAlias
open private largerMismatch from PrefixMismatch
private def D (n : ℕ) := Z ++ big B n
private theorem posBig (n : ℕ) : 0 < (big B n).length := by
 have h:=beforeLast n
 by_contra! bad
 rw [List.getElem?_eq_none (by omega)] at h; contradiction
private theorem endD (n : ℕ) : (D n)[(D n).length-1]?=some (n+4) := by
 have h:=posBig n
 simp only [D,List.length_append]
 rw [List.getElem?_append_right (by omega),show Z.length+(big B n).length-1-Z.length=(big B n).length-1 by omega,beforeLast]
private theorem symMis (m n : ℕ) (ne : m ≠ n) : ∃ j, j<(big B m).length ∧ j<(big B n).length ∧ (big B m)[j]? ≠ (big B n)[j]? := by
 rcases lt_or_gt_of_ne ne with h|h
 · obtain ⟨k,hk⟩ : ∃ k, n=m+1+k := ⟨n-(m+1),by omega⟩;subst n;exact largerMismatch _ _
 · obtain ⟨k,hk⟩ : ∃ k, m=n+1+k := ⟨m-(n+1),by omega⟩;subst m
   obtain ⟨j,h₁,h₂,h₃⟩:=largerMismatch n k;exact ⟨j,h₂,h₁,Ne.symm h₃⟩
private theorem prefixD (m n : ℕ) (v w : List ℕ) (eq : D m ++ v = D n ++ w) : m=n := by
 by_contra ne
 obtain ⟨j,hj,hk,bad⟩:=symMis _ _ ne
 simp [D,List.append_assoc] at eq
 have e:=congrArg (fun t : List ℕ => t[j]?) eq
 exact bad (by simpa only [List.getElem?_append_left hj,List.getElem?_append_left hk] using e)
private theorem suffixD (m n : ℕ) (v w : List ℕ) (eq : v ++ D m = w ++ D n) : m=n := by
 have len:=congrArg List.length eq
 simp only [List.length_append] at len
 have hm : 0<(D m).length := by simp [D]; have := posBig m;omega
 have hn : 0<(D n).length := by simp [D]; have := posBig n;omega
 have e:=congrArg (fun t : List ℕ => t[v.length+(D m).length-1]?) eq
 change (v++D m)[v.length+(D m).length-1]? = (w++D n)[v.length+(D m).length-1]? at e
 rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show v.length+(D m).length-1-v.length=(D m).length-1 by omega,show v.length+(D m).length-1-w.length=(D n).length-1 by omega,endD,endD] at e
 simp_all
#print axioms prefixD
#print axioms suffixD
end OMA.S_oeis_a356677
