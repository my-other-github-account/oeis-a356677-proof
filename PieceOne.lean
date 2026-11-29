import UnitedLeft
import SeamCore1
open private cert target t233x t122x t287x t312x t324x t330x t333x t334x t335x t336x t337x t338x t339x t340x t341x t370x t391x t417x t425x t430x t431x t432x t433x t434x t435x t436x t437x t438x t439x t440x t441x t442x t443x t444x t445x t451x t452x t461x t462x t488x t489x t512x t519x t524x t526x t527x t528x t529x t530x t531x t532x t533x t534x t580x t603x t610x t615x t616x t617x t618x t619x t620x t621x t622x t623x t624x t625x t626x from SeamCore1
namespace OMA.S_oeis_a356677
open private Z B big pairs ruler center liftLast NoSq big_step lift_zero39 from UnitedLeft
set_option maxHeartbeats 900000
set_option maxRecDepth 64000
private def slice1562 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private def slice1572 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem split1562 : t334x = slice1562 ++ slice1572 := rfl
private def slice1587 : List ℕ := [4]
private def slice1588 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
private def slice1598 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem split1587 : t335x = slice1587 ++ slice1588 ++ slice1598 := rfl
private def slice3148 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private def slice3170 : List ℕ := [0, 1, 0]
private theorem split3148 : t431x = slice3148 ++ slice3170 := rfl
private def slice3173 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
private def slice3186 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem split3173 : t433x = slice3173 ++ slice3186 := rfl
private def slice3198 : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
private def slice3218 : List ℕ := [0, 1, 0, 2, 0]
private theorem split3198 : t434x = slice3198 ++ slice3218 := rfl
private def slice3223 : List ℕ := [3, 0, 1, 0, 2]
private def slice3228 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem split3223 : t122x = slice3223 ++ slice3228 := rfl
private def slice4785 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private def slice4800 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem split4785 : t527x = slice4785 ++ slice4800 := rfl
private def slice4810 : List ℕ := [0, 2, 0, 1, 0, 4]
private def slice4816 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
private def slice4826 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem split4810 : t528x = slice4810 ++ slice4816 ++ slice4826 := rfl
private def slice6396 : List ℕ := [0, 4]
private def slice6398 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
private def slice6414 : List ℕ := [0, 1, 0, 2, 0, 1, 0]
private theorem split6396 : t617x = slice6396 ++ slice6398 ++ slice6414 := rfl
private def range0 := t287x ++ t312x ++ t324x ++ t330x ++ t333x ++ slice1562
private theorem meaning0 : pairs B = range0 := rfl
private def range1 := slice1572 ++ slice1587
private theorem meaning1 : ruler 4 = range1 := rfl
private def range2 := slice1588
private theorem meaning2 : center = range2 := rfl
private def range3 := slice1598 ++ t391x ++ t417x ++ t425x ++ t430x ++ t370x ++ slice3148
private theorem meaning3 : pairs B = range3 := rfl
private def range4 := slice3170 ++ slice3173
private theorem meaning4 : liftLast (ruler 4) = range4 := rfl
private def range5 := slice3186 ++ slice3198
private theorem meaning5 : ruler 5 = range5 := rfl
private def range6 := slice3218 ++ slice3223
private theorem meaning6 : center = range6 := rfl
private def range7 := slice3228 ++ t442x ++ t444x ++ t451x ++ t461x ++ t488x ++ t512x ++ t519x ++ t524x ++ t526x ++ slice4785
private theorem meaning7 : pairs B = range7 := rfl
private def range8 := slice4800 ++ slice4810
private theorem meaning8 : ruler 4 = range8 := rfl
private def range9 := slice4816
private theorem meaning9 : center = range9 := rfl
private def range10 := slice4826 ++ t580x ++ t603x ++ t610x ++ t615x ++ t616x ++ slice6396
private theorem meaning10 : pairs B = range10 := rfl
private def range11 := slice6398
private theorem meaning11 : liftLast (ruler 4) = range11 := rfl
private def range12 := slice6414 ++ t618x
private theorem meaning12 : ruler 5 = range12 := rfl
private theorem zword : Z = t233x := rfl
private theorem assembled : t626x = range0 ++ range1 ++ range2 ++ range3 ++ range4 ++ range5 ++ range6 ++ range7 ++ range8 ++ range9 ++ range10 ++ range11 ++ range12 := by simp only [t626x, t441x, t341x, t340x, t339x, t338x, t337x, t336x, split1562, split1587, t440x, t439x, t438x, t437x, t436x, t432x, split3148, t435x, split3173, split3198, t625x, t534x, t489x, t462x, t452x, t445x, t443x, split3223, t533x, t532x, t531x, t530x, t529x, split4785, split4810, t624x, t623x, t622x, t621x, t620x, t619x, split6396, range0, range1, range2, range3, range4, range5, range6, range7, range8, range9, range10, range11, range12, List.append_assoc]
private theorem smallLocal1 : NoSq ((Z++big B 1)++Z) := by
  have e : ((Z++big B 1)++Z) = target := by
    rw [big_step,lift_zero39]
    simp only [target,assembled,zword,←meaning0,←meaning1,←meaning2,←meaning3,←meaning4,←meaning5,←meaning6,←meaning7,←meaning8,←meaning9,←meaning10,←meaning11,←meaning12,List.append_assoc]
  rw [e];exact cert
#print axioms smallLocal1
end OMA.S_oeis_a356677
