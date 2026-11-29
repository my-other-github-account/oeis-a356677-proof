import UnitedLeft
namespace OMA.S_oeis_a356677
open private NoSq liftLast big B ruler Z baseD bd37 allRaised37 frontD stepTwo37 center noSq_prefix suffix38 from UnitedLeft
set_option maxRecDepth 64000
set_option maxHeartbeats 1200000
private theorem halfEight40 (n : ℕ) : NoSq ((liftLast (big B n) ++ ruler (n+5)) ++ Z.take 8) := by
 have eb : B = baseD := rfl
 rw [eb,bd37]
 have ih := allRaised37 n
 rw [bd37] at ih
 have hB : ∀ x ∈ frontD ++ [1,2,0,1,0,3], x ≤ 3 := by
   have h : (frontD ++ [1,2,0,1,0,3]).all (· ≤ 3) := by decide
   exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
 have h := stepTwo37 frontD n hB ih
 have ez : center = Z.take 8 ++ [0,2] := by decide
 apply noSq_prefix (v:=[0,2])
 apply suffix38 (u:=center)
 simpa only [List.append_assoc,← ez] using h
#print axioms halfEight40
end OMA.S_oeis_a356677
