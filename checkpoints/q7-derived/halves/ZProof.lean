import ZCert
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Zero
open Area
open Triple
def packEven (n : N) : Fin 5 ≃ Fin 5 :=
  if n = 5 then (Equiv.refl (Fin 5)).trans (Equiv.swap 2 1) else
  if n = 6 then (Equiv.refl (Fin 5)).trans (Equiv.swap 2 0) else
  if n = 9 then (Equiv.refl (Fin 5)).trans (Equiv.swap 3 1) else
  if n = 10 then (Equiv.refl (Fin 5)).trans (Equiv.swap 3 0) else
  if n = 12 then (Equiv.swap 2 0).trans (Equiv.swap 3 1) else
  if n = 17 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 1) else
  if n = 18 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 0) else
  if n = 20 then (Equiv.swap 2 0).trans (Equiv.swap 4 1) else
  if n = 23 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 3) else
  if n = 24 then (Equiv.swap 3 0).trans (Equiv.swap 4 1) else
  if n = 27 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 2) else
  if n = 29 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 1) else
  if n = 30 then (Equiv.refl (Fin 5)).trans (Equiv.swap 4 0) else
  Equiv.refl _
theorem how : ∀ n : N, n ≠ 0 → color (bits n) = false →
    ∃ j ∈ ([3,15] : List N), ∀ i : Fin 5, bits j (packEven n i) = bits n i := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem coverZero (x : X) (hx : ordered 13 x) (hz : count 13 x = 0) :
    ∃ H, (0,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy 0 H i = mass x (G i) := by
  obtain ⟨d,h,ct,ch,cp,need,_⟩ := bounds 13 x (by decide) hx (by omega)
  have none := sharpZ (fun _ : W => (0:ℤ)) (doubl x) (fun i => (d i).1) (by simp [ct,hz])
  obtain ⟨a,ha⟩ := chooseOne _ h (by omega)
  have eq (i : Fin 27) (h : i.val ≠ 13) : tone (q x i.castSucc) + tone (q x i.succ) = 0 := by
    rcases (adj 13 x hx i.castSucc i.succ).mp (.inl ⟨rfl,h⟩) with ⟨_,e⟩|⟨_,e⟩
    · rw [toneFlip e]; omega
    · have z := dblSteps 13 x hx (q x i.castSucc)
      have y := sharpZ (fun _ : Fin 27 => (0:ℤ)) (fun j : Fin 27 => if j.val ≠ 13 ∧ x j.castSucc 0 ≠ x j.succ 0 then (1:ℤ) else 0)
        (by intro j; split <;> omega) (by rw [Finset.sum_const_zero]; exact hz.le)
      have zz := y i
      rw [if_pos ((crossing 13 x hx i).mp e)] at zz
      omega
  have charge0 := charge 13 x (by decide) hx
  have totalTone : (∑ v, hole x v * tone v) = 0 := by
    have a0 := eq 0 (by decide)
    change tone (q x 0) + tone (q x 1) = 0 at a0
    have a1 := eq 1 (by decide)
    change tone (q x 1) + tone (q x 2) = 0 at a1
    have a2 := eq 2 (by decide)
    change tone (q x 2) + tone (q x 3) = 0 at a2
    have a3 := eq 3 (by decide)
    change tone (q x 3) + tone (q x 4) = 0 at a3
    have a4 := eq 4 (by decide)
    change tone (q x 4) + tone (q x 5) = 0 at a4
    have a5 := eq 5 (by decide)
    change tone (q x 5) + tone (q x 6) = 0 at a5
    have a6 := eq 6 (by decide)
    change tone (q x 6) + tone (q x 7) = 0 at a6
    have a7 := eq 7 (by decide)
    change tone (q x 7) + tone (q x 8) = 0 at a7
    have a8 := eq 8 (by decide)
    change tone (q x 8) + tone (q x 9) = 0 at a8
    have a9 := eq 9 (by decide)
    change tone (q x 9) + tone (q x 10) = 0 at a9
    have a10 := eq 10 (by decide)
    change tone (q x 10) + tone (q x 11) = 0 at a10
    have a11 := eq 11 (by decide)
    change tone (q x 11) + tone (q x 12) = 0 at a11
    have a12 := eq 12 (by decide)
    change tone (q x 12) + tone (q x 13) = 0 at a12
    have a14 := eq 14 (by decide)
    change tone (q x 14) + tone (q x 15) = 0 at a14
    have a15 := eq 15 (by decide)
    change tone (q x 15) + tone (q x 16) = 0 at a15
    have a16 := eq 16 (by decide)
    change tone (q x 16) + tone (q x 17) = 0 at a16
    have a17 := eq 17 (by decide)
    change tone (q x 17) + tone (q x 18) = 0 at a17
    have a18 := eq 18 (by decide)
    change tone (q x 18) + tone (q x 19) = 0 at a18
    have a19 := eq 19 (by decide)
    change tone (q x 19) + tone (q x 20) = 0 at a19
    have a20 := eq 20 (by decide)
    change tone (q x 20) + tone (q x 21) = 0 at a20
    have a21 := eq 21 (by decide)
    change tone (q x 21) + tone (q x 22) = 0 at a21
    have a22 := eq 22 (by decide)
    change tone (q x 22) + tone (q x 23) = 0 at a22
    have a23 := eq 23 (by decide)
    change tone (q x 23) + tone (q x 24) = 0 at a23
    have a24 := eq 24 (by decide)
    change tone (q x 24) + tone (q x 25) = 0 at a24
    have a25 := eq 25 (by decide)
    change tone (q x 25) + tone (q x 26) = 0 at a25
    have a26 := eq 26 (by decide)
    change tone (q x 26) + tone (q x 27) = 0 at a26
    change tone (q x 0) + tone (q x 13) + tone (q x 14) + tone (q x 27) = _ at charge0
    omega
  have pair : (∑ i, if color i = color a then hole x i else 0) = 2 := by
    have c := colorEq 13 x hx (color a)
    rw [hz,totalTone,mul_zero] at c
    omega
  obtain ⟨b,hb⟩ := chooseOne (fun i => (if color i = color a then hole x i else 0) - if a = i then 1 else 0)
    (by intro i; by_cases p : a=i
        · subst i; simp [ha]
        rw [if_neg p]; split <;> simp [h]) (by rw [Finset.sum_sub_distrib,pair,Fintype.sum_ite_eq]; decide)
  have ab : a ≠ b := by intro e; subst b; simp [ha] at hb
  have same : color b = color a := by by_contra no; simp [no,ab] at hb
  rw [if_neg ab,if_pos same,sub_zero] at hb
  obtain ⟨n,hn⟩ := (atlas (Equiv.refl _) a).surjective b
  have ne : n ≠ 0 := by rintro rfl; rw [at0] at hn; contradiction
  have co := Triple.parity (Equiv.refl _) a n
  rw [hn,same] at co
  have evn : color (bits n) = false := by cases c : color a <;> cases d : color (bits n) <;> simp [c,d] at co ⊢
  obtain ⟨j,hj,k⟩ := how n ne evn
  let E := atlas (packEven n) a
  have ej : E j = b := by
    rw [←hn]
    funext i
    exact congrArg (fun z => a i ^^ z) (k i)
  have hE := atlasIso (packEven n) a
  have db (i : N) : Nat.testBit 0 i.val = true ↔ doubl x (E i) = 1 := by
    have z := none (E i)
    simp only [Nat.zero_testBit,Bool.false_eq_true, false_iff]; omega
  have sh := ofPair 13 x hx 0 (by omega) (fun c => by have := cp c; rw [hz] at this; split_ifs at * <;> omega) need E hE 0 db
  let f := fun i => hole x (E i)
  have yes : f 0 = 1 := by unfold f E; rw [at0]; exact ha
  have byColor (c : Bool) : score f (side c) = 2 := by
    rw [side,score_filter]
    have t := colorEq 13 x hx (color (E 0) ^^ c)
    rw [hz,totalTone,mul_zero,← E.sum_comp] at t
    have same (i : N) : color (E i) = (color (E 0) ^^ c) ↔ parity i = c := by
      rw [frameColor E hE i]; cases color (E 0) <;> simp
    simp only [beq_iff_eq]
    simp only [same] at t
    unfold f
    omega
  let ev : List N := [3, 15]
  let od : List N := [1, 2, 4, 7, 8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28, 31]
  have t0 := byColor false
  have t1 := byColor true
  have yj : f j = 1 := by unfold f; rw [ej,hb]
  rw [show side false = [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30] by decide +kernel] at t0
  rw [show side true = od by decide +kernel] at t1
  let no : List N := [5, 6, 9, 10, 12, 17, 18, 20, 23, 24, 27, 29, 30]
  have h3 := sh.bit 3
  have h5 := sh.bit 5
  have h6 := sh.bit 6
  have h9 := sh.bit 9
  have h10 := sh.bit 10
  have h12 := sh.bit 12
  have h15 := sh.bit 15
  have h17 := sh.bit 17
  have h18 := sh.bit 18
  have h20 := sh.bit 20
  have h23 := sh.bit 23
  have h24 := sh.bit 24
  have h27 := sh.bit 27
  have h29 := sh.bit 29
  have h30 := sh.bit 30
  have count : score f ev = (1:Nat) ∧ ∀ i ∈ no, f i = 0 := by
    simp only [no,ev,score,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true] at t0 ⊢
    simp at hj
    rcases hj with rfl|rfl <;> (unfold f at t0 yes yj ⊢; omega)
  have p0 := pick f sh.bit ev 1 count.1
  have p1 := pick f sh.bit od 2 t1
  have hit0 := liftH (ev ++ od) [0] no f (by decide +kernel) (by simpa using yes) count.2
  have mem : [0] ++ takeH f (ev ++ od) ∈ family 0 := by
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [takeH,List.filter_append,List.append_assoc]
  obtain ⟨H,hl,F,adj,fix,hit⟩ := reduce26 0 (by simp [zones]) _ mem
  refine ⟨H,hl,F.trans E,fun i j => ?_,fun i => ?_⟩
  · change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j,hE]
  · change occupancy 0 H i = mass x (E (F i))
    have t := columnTypes 13 x hx (E (F i))
    have ind := (hit i).trans (hit0 (F i))
    unfold f hole at ind
    have z := none (E (F i))
    simp only [occupancy,Nat.zero_testBit,Bool.false_eq_true,if_false]
    split
    next hit => have := ind.mp hit; omega
    next hit => have := mt ind.mpr hit; omega
#print axioms coverZero
end Q6TwoAxis.Pair26.Zero
end
