import CompletedCharts
open scoped Classical
namespace Q6TwoAxis.Mid25
theorem countPositive (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x) :
    1 ≤ count u x := by
  by_contra h
  let f (j : Fin 25) : ℤ := if j.val ≠ u ∧ x j.castSucc 0 ≠ x j.succ 0 then 1 else 0
  have top : ∑ j, f j ≤ ∑ _ : Fin 25, (0:ℤ) := by
    rw [Finset.sum_const_zero]
    change count u x ≤ 0
    omega
  have zero := sharpZ (fun _ : Fin 25 => 0) f (by intro i; unfold f; split <;> omega) top
  have fixed (n : Nat) (hn : n ≤ 25) : x ⟨n,by omega⟩ 0 = x 0 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 25 := ⟨n,by omega⟩
      have e : x i.castSucc 0 = x i.succ 0 := by
        by_contra d
        have z := zero i
        unfold f at z
        rw [if_pos ⟨show i.val ≠ u from by dsimp [i]; omega,d⟩] at z
        omega
      exact e.symm.trans (ih (by omega))

  have same (i j : Fin 26) : x i 0 = x j 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  have deg (v : W) : A (mass x) v ≤ 2 + 8 * hole x v := by
    by_cases hv : ∃ i, q x i = v
    · obtain ⟨i,rfl⟩ := hv
      have localEdge (j : Fin 26) : edge (q x i) (q x j) ↔ seq u i j := by
        rw [adj u x hx]; simp [same i j]
      have hv : occ x (q x i) = 1 := if_pos ⟨i,rfl⟩
      unfold mass hole
      rw [adjPush,hv]
      simp only [localEdge, degree u hu]
      unfold last
      split_ifs <;> omega
    · have ht : A (mass x) v ≤ A (fun _ => 1) v + A (fun _ => 1) v := by
        unfold A
        rw [← Finset.sum_add_distrib]
        apply monotoneZ
        intro w
        have ty := columnTypes u x hx w
        split
        · change mass x w ≤ (1:ℤ) + 1
          omega
        · omega
      rw [five] at ht
      unfold hole occ
      rw [if_neg hv]
      omega
  have totalA : (∑ v, A (mass x) v) = 130 := by
    unfold mass
    simp only [adjPush]
    rw [Finset.sum_comm]
    have sym (v w : W) : edge v w ↔ edge w v := by
      constructor <;> rintro ⟨a,d,e⟩ <;> exact ⟨a,Ne.symm d,fun b ne => (e b ne).symm⟩
    have each (i : Fin 26) : (∑ v, if edge v (q x i) then (1:ℤ) else 0) = 5 := by
      simp_rw [fun v => sym v (q x i)]
      exact five _
    simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    decide
  have hsum := monotoneZ _ _ deg
  have card : Fintype.card W = 32 := by unfold W; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; rfl
  rw [totalA,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
    ← sumL 8 (hole x),(total u x hx).2] at hsum
  omega

theorem rotateByCount (u : Nat) (x : X) (hu : u = 26) (hx : ordered u x) :
    ∃ p : Fin 6 ≃ Fin 6, let y : X := fun i j => x i (p j); ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ (flips u x) Finset.univ_nonempty
  have b := monotoneZ (fun _ => flips u x a) (flips u x) (fun i => h i (Finset.mem_univ i))
  rw [allFlips u x hu hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  let p := Equiv.swap (0:Fin 6) a
  let y : X := fun i j => x i (p j)
  have hy : ordered u y := by
    constructor
    · intro i j eq
      apply hx.1
      funext k
      obtain ⟨l,rfl⟩ := p.surjective k
      exact congrFun eq l
    · intro i j
      rw [← hx.2]
      constructor
      · rintro ⟨k,d,g⟩
        refine ⟨p k,d,fun b ne => ?_⟩
        obtain ⟨l,rfl⟩ := p.surjective b
        exact g l (fun e => ne (congrArg p e))
      · rintro ⟨k,d,g⟩
        obtain ⟨l,rfl⟩ := p.surjective k
        exact ⟨l,d,fun b ne => g _ (fun h => ne (p.injective h))⟩
  refine ⟨p,hy,countPositive u y hu hy,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by change count u y ≤ 4; omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩


theorem coverByCount (z : X)
    (inj : Function.Injective z)
    (induced : ∀ i j, edge6 (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) :
    ∃ p : Fin 6 ≃ Fin 6, let x : X := fun i j => z i (p j);
      ordered 26 x ∧ 1 ≤ count 26 x ∧ count 26 x ≤ 4 ∧
      (∀ a, count 26 x ≤ flips 26 x a) ∧
      ∃ D ∈ charts (count 26 x), ∃ E : N ≃ W,
        (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
        (∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) ∧
        ∃ l ∈ menu D (count 26 x), ∀ i, i ∈ l ↔ hole x (E i) = 1 := by
  have hz : ordered 26 z := by
    refine ⟨inj,fun i j => ?_⟩
    rw [induced,seq]
    omega
  obtain ⟨p,hx,lo,hi,mins⟩ := rotateByCount 26 z rfl hz
  let x : X := fun i j => z i (p j)
  obtain ⟨D,hd,E,iso,ports,shape,balance,top⟩ := atlasMid 26 x rfl hx lo hi
  exact ⟨p,hx,lo,hi,mins,D,hd,E,iso,ports,menuMem D _ _ ⟨lo,hi⟩ shape balance top⟩

open Cert26.L.Pair25
theorem unionByCount
    (routes : ∀ k : ℤ, 1 ≤ k → k ≤ 4 → ∀ d ∈ charts k, RoutedChart d k)
    (z : X) (hz : Middle z) : HasChart z := by
  obtain ⟨p,hx,lo,hi,_,d,hd,E,hE,db,l,mem,holes⟩ := coverByCount z hz.1 hz.2
  exact routes _ lo hi d hd z hz p E hE l mem hx db holes
#print axioms countPositive

theorem assembleByCount
    (routes : ∀ k : ℤ, 1 ≤ k → k ≤ 4 → ∀ d ∈ charts k, RoutedChart d k) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 := by
  intro a b c sum mid short
  rintro ⟨l,m,r,z,start,hl,hm,hr,lm,mr,sep⟩
  exact applied25 a b c sum mid short l m r z start hl hm hr lm mr sep
    (unionByCount routes)

theorem allByCount
    (one : RoutedChart 1 1)
    (a : RoutedChart 22 3)
    (b : RoutedChart 8201 3)
    (c : RoutedChart 268435465 3)
    (x : RoutedChart 134217750 4)
    (y : RoutedChart 268443657 4) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 := by
  apply assembleByCount
  intro k lo hi d hd
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · simp [charts] at hd
    subst d
    exact one
  · exact twoSites d hd
  · simp [charts] at hd
    rcases hd with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  · simp [charts,charts4] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact route278
    · exact D105.route105
    · exact D32790.route32790
    · exact D16777238.route16777238
    · exact x
    · exact D24585.route24585
    · exact D2105353.route2105353
    · exact y
    · exact route2415919113

theorem closedChartTarget :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 :=
  allByCount D1.route1 D22.route22 D8201.route8201
    D268435465.route268435465 D134217750.route134217750 D268443657.route268443657
#print axioms closedChartTarget
end Q6TwoAxis.Mid25
