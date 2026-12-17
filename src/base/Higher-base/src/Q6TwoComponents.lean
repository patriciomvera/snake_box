import CertifiedCrossings
import ForestCert
import ForestFinal14
import ForestFinal15
import ForestFinal16
import ForestFinal17
import ForestFinal18
import ForestFinal19
import ForestFinal20
import ForestFinal21
import ForestFinal22
import ForestFinal23
import ForestFinal24
import ForestFinal25
import ForestFinal26
open SnakeCut SnakeTwoForest SnakeForestCert
theorem q6TwoComponents : ∀ a c, Separate (@wordAdj 6) a c → a+c≤26 := by
  apply cap_from_splits CertifiedCrossings.q6Cap
  intro a c total positive short bound
  have cases : c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 ∨ c=19 ∨ c=20 ∨ c=21 ∨ c=22 ∨ c=23 ∨ c=24 ∨ c=25 ∨ c=26 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : a=13 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes14 (separated_symmetric x)
  · have h : a=12 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes15 (separated_symmetric x)
  · have h : a=11 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes16 (separated_symmetric x)
  · have h : a=10 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes17 (separated_symmetric x)
  · have h : a=9 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes18 (separated_symmetric x)
  · have h : a=8 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes19 (separated_symmetric x)
  · have h : a=7 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes20 (separated_symmetric x)
  · have h : a=6 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes21 (separated_symmetric x)
  · have h : a=5 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes22 (separated_symmetric x)
  · have h : a=4 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes23 (separated_symmetric x)
  · have h : a=3 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes24 (separated_symmetric x)
  · have h : a=2 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes25 (separated_symmetric x)
  · have h : a=1 := by omega
    subst a
    rintro ⟨x⟩
    exact forestExcludes26 (separated_symmetric x)
#print axioms q6TwoComponents
