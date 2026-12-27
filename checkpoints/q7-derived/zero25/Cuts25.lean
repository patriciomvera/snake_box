import Apply25
import Lit3_00
import Lit3_01
import Lit3_02
import Lit3_03
import Lit3_04
import Lit3_05
import Lit3_06
import Lit3_07
import Lit3_08
import Lit3_09
import Lit3_10
import Lit3_11
import Lit3_12
import Lit3_13
import Lit3_14
import Lit3_15
import Lit3_16
import Lit3_17
import Lit3_18
import Lit3_19
import Lit3_20
import Lit3_21
open Q6TwoAxis.Pair26.Solo Cert26.L3
theorem cuts25 : ∀ p ∈ targets, Reject p.1 p.2 := by
  intro p hp
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun g f => Lit3_00 g f
  · exact fun g f => Lit3_01 g f
  · exact fun g f => Lit3_02 g f
  · exact fun g f => Lit3_03 g f
  · exact fun g f => Lit3_04 g f
  · exact fun g f => Lit3_05 g f
  · exact fun g f => Lit3_06 g f
  · exact fun g f => Lit3_07 g f
  · exact fun g f => Lit3_08 g f
  · exact fun g f => Lit3_09 g f
  · exact fun g f => Lit3_10 g f
  · exact fun g f => Lit3_11 g f
  · exact fun g f => Lit3_12 g f
  · exact fun g f => Lit3_13 g f
  · exact fun g f => Lit3_14 g f
  · exact fun g f => Lit3_15 g f
  · exact fun g f => Lit3_16 g f
  · exact fun g f => Lit3_17 g f
  · exact fun g f => Lit3_18 g f
  · exact fun g f => Lit3_19 g f
  · exact fun g f => Lit3_20 g f
  · exact fun g f => Lit3_21 g f
#print axioms cuts25
