import Span33
namespace OMA.S_oeis_a356677
open private NoSq Z big B center ruler liftLast lift_len38 big_step everyLeft grounded39 from UnitedLeft
open private everyRight from EveryRight40
open private span33 from Span33
set_option maxRecDepth 64000
set_option maxHeartbeats 1200000
private theorem doubleSeam33 (n : ℕ) : NoSq ((Z ++ big B (2+n)) ++ Z) := by
 have long : 4*Z.length < (big B (2+n)).length := by
   induction n with
   | zero =>
     have z : Z.length=3226 := by decide
     have l : (big B 0).length=3186 := by decide
     have l1 : (big B 1).length=6446 := by rw [big_step B 0];simp only [List.length_append,lift_len38,l];decide
     have l2 : (big B 2).length=13030 := by rw [big_step B 1];simp only [List.length_append,lift_len38,l1];decide
     change 4*Z.length<(big B 2).length;omega
   | succ n ih => rw [show 2+(n+1)=(2+n)+1 by omega,big_step];simp only [List.length_append,lift_len38];omega
 have zl : Z.length=3226 := by decide
 have e1 : Z[Z.length-2]?=some 1 := by rw [zl];decide
 have e2 : Z[Z.length-1]?=some 2 := by rw [zl];decide
 have e9 : Z.take 9=[0,1,0,2,0,3,0,1,2] := by decide
 apply span33 (Z:=Z) (big B (2+n)) (H:=liftLast (big B (1+n)) ++ ruler (1+n+5)) _ long (everyLeft n) _ (grounded39 _) e1 e2 e9
 · rw [show 2+n=(1+n)+1 by omega,big_step]
 · rw [show 2+n=(1+n)+1 by omega];exact everyRight _
#print axioms doubleSeam33
end OMA.S_oeis_a356677
