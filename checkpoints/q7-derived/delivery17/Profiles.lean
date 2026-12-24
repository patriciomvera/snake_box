import SevenParents
namespace ProfileAssembly
open SnakeCut

theorem changesAt {n : Nat} (p : Fin (n+1) → Fin 7 → Bool) (a : Fin 7) :
    changes (p 0 a) (List.ofFn fun i : Fin n => p i.succ a) =
    (List.ofFn fun i : Fin n => (p i.castSucc, p i.succ)).countP (fun t => t.1 a != t.2 a) := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    rw [List.ofFn_succ, changes, List.ofFn_succ (f := fun i => (p i.castSucc,p i.succ)), List.countP_cons]
    change (if p 0 a = p (Fin.succ 0) a then 0 else 1) + changes _ _ =
      (List.ofFn fun i : Fin n => (p i.castSucc.succ, p i.succ.succ)).countP (fun t => t.1 a != t.2 a) + _
    rw [ih (fun i => p i.succ)]
    simp [bne_iff_ne, Nat.add_comm] <;> rfl

theorem countZero (p : Fin 52 → Fin 7 → Bool) :
    SnakeCrossingCaps.count 0 p =
    (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP (fun t => t.1 0 != t.2 0) :=
  changesAt p 0

def p1 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 then 9 else 7) ∧
    (∀ a, p (Fin.last 51) a = true) ∧
    (∀ a : Fin 7,
      let sw := fun i : Fin 7 => if i = 0 then a else if i = a then 0 else i
      let q := fun (i : Fin 52) (j : Fin 6) => p i (sw j.succ)
      let port := fun u : Fin 6 → Bool => ∃ i j, p i a ≠ p j a ∧ q i = u ∧ q j = u
      let edge := fun u v : Fin 6 → Bool =>
        ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j
      let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ z, edge u z ∧ edge v z
      ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)
theorem p1Join (h : ¬ SnakeAllCrossings.CaseWitness 7) : p1 := by
  rintro ⟨p,ordered,_,counts,_,_⟩
  apply h
  exact ⟨0,p,ordered, (countZero p).trans ((counts 0).trans (by decide))⟩
#print axioms p1Join

def p2 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 ∨ a = 2 then 8 else 7) ∧
    (∀ a, p (Fin.last 51) a = if a = 1 ∨ a = 2 then false else true) ∧
    (∀ a : Fin 7,
      let sw := fun i : Fin 7 => if i = 0 then a else if i = a then 0 else i
      let q := fun (i : Fin 52) (j : Fin 6) => p i (sw j.succ)
      let port := fun u : Fin 6 → Bool => ∃ i j, p i a ≠ p j a ∧ q i = u ∧ q j = u
      let edge := fun u v : Fin 6 → Bool =>
        ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j
      let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ z, edge u z ∧ edge v z
      ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)
theorem p2Join (h : ¬ SnakeAllCrossings.CaseWitness 7) : p2 := by
  rintro ⟨p,ordered,_,counts,_,_⟩
  apply h
  exact ⟨0,p,ordered, (countZero p).trans ((counts 0).trans (by decide))⟩
#print axioms p2Join
open Higher Higher.Seven
theorem profiles (bA : Banned 7 [6,40,48]) (bB : Banned 7 [0,3,63])
    (h24a7 : Done [0, 24, 40, 48, 7] [(9, 14), (9, 17), (9, 19), (9, 22), (9, 31), (9, 55), (9, 57), (9, 59), (9, 62), (11, 13), (11, 19), (11, 21), (11, 31), (11, 55), (11, 57), (11, 59), (11, 60), (31, 47), (57, 62)])
    (h24a9 : Done [0, 24, 40, 48, 9] [(14, 17), (14, 19), (14, 22), (17, 33), (17, 35), (19, 21), (19, 22), (19, 35), (19, 37), (19, 38), (22, 38)])
    (h24a11 : Done [0, 24, 40, 48, 11] [(13, 14), (13, 19), (19, 35)])
    (h36a7 : Done [0, 36, 40, 48, 7] [(11, 13), (11, 19), (11, 21), (11, 31), (11, 33), (11, 35), (11, 47), (11, 55), (13, 14), (13, 21), (13, 22), (13, 25), (13, 28), (13, 31), (13, 33), (13, 35), (25, 31), (25, 33), (25, 34), (28, 31), (31, 33), (31, 35), (31, 59), (33, 34), (35, 59)])
    (h36a13 : Done [0, 36, 40, 48, 13] [(14, 21), (14, 28), (14, 31), (21, 25), (21, 28), (21, 31), (21, 33), (22, 28), (22, 31), (28, 31), (31, 33)])
    (h36a33 : Done [0, 36, 40, 48, 33] [(31, 34)])
    (h20a7 : Done [0, 20, 40, 48, 7] [(11, 12), (11, 13), (11, 19), (11, 25), (11, 31), (11, 55), (11, 60), (12, 25), (12, 31), (12, 35), (12, 37), (12, 47), (12, 59), (12, 60), (12, 61), (13, 14), (13, 19), (13, 25), (13, 31), (13, 35), (13, 37), (13, 38), (13, 47), (13, 55), (13, 60), (13, 61), (19, 25), (19, 31), (19, 35), (19, 37), (19, 47), (19, 55), (19, 59), (25, 31), (25, 60), (31, 35), (31, 37), (31, 47), (31, 55), (31, 59), (31, 61), (35, 37), (35, 47), (35, 55), (37, 38), (37, 47), (37, 55), (37, 60), (37, 61), (47, 55), (47, 60), (47, 61)])
    (h20a13 : Done [0, 20, 40, 48, 13] [(14, 25), (14, 31), (14, 60), (14, 61), (19, 25), (19, 31), (25, 26), (25, 31), (25, 37), (25, 47), (25, 60), (25, 61), (26, 31), (26, 60), (31, 47), (31, 61), (31, 62)])
    (h20a19 : Done [0, 20, 40, 48, 19] [(25, 26), (25, 31), (25, 35), (31, 35), (31, 47)])
    (h20a25 : Done [0, 20, 40, 48, 25] [(12, 26), (12, 37), (12, 38), (12, 60), (26, 31), (31, 47)])
    (h60a7 : Done [0, 60, 12, 48, 7] [(11, 19), (11, 21), (11, 55), (19, 21), (19, 25), (19, 31), (19, 47), (21, 22), (21, 25), (21, 37), (21, 38), (21, 55)])
    (h60a21 : Done [0, 60, 12, 48, 21] [(22, 25), (25, 37)])
    : p1 ∧ p2 := by
  have e : ¬ SnakeAllCrossings.CaseWitness 7 := Higher.Seven.allSeven bA bB h24a7 h24a9 h24a11 h36a7 h36a13 h36a33 h20a7 h20a13 h20a19 h20a25 h60a7 h60a21
  exact ⟨p1Join e, p2Join e⟩
#print axioms profiles
end ProfileAssembly
