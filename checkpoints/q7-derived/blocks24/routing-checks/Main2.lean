import PrefixC2
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) =>
    ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
      (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
      (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
  let cut := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) =>
    ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
      (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
      (∀ j, w ≠ y j ∧ ¬ edge w (y j)) →
      let z : Fin (u+1+1) → Fin 6 → Bool :=
        Fin.cases w (fun i => x (if e.val = 0 then i else i.rev))
      ((u ≠ 11 ∧ v ≠ 0) → blocked (u+1) v z y) ∧
      (u ≠ v → blocked v (u+1) y z)
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    let A := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
    let B := fun i : Fin (b+1) => q ⟨(a+1)+i.val,by omega⟩
    let C := fun i : Fin (c+1) => q ⟨(a+1)+(b+1)+i.val,by omega⟩
    let D := fun i : Fin (d+1) => q ⟨(a+1)+(b+1)+(c+1)+i.val,by omega⟩
    (cut a c A C ∧ cut c a C A) → (cut b d B D ∧ cut d b D B) →
    a = 0 → False

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool => ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    a = 0 →
    let w := fun i : Fin (c+1) => q ⟨0+a+1+b+1+i.val,by omega⟩
    ∃ f : (Fin 6 → Bool) → Fin 6 → Bool,
    (Function.Injective f ∧ ∀ x y, edge (f x) (f y) ↔ edge x y) ∧
    f (w 0) = (fun _ => false) ∧
    let xs := (List.ofFn fun i : Fin c => if h : 0+1+i.val < c+1 then w ⟨_,h⟩ else fun _ => false).map f
    xs.foldr (fun y g n x => ∃ i : Fin 6, i.val ≤ n ∧ (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ g (max (i.val+1) n) y)
      (fun (_ : Nat) (_ : Fin 6 → Bool) => True) 0 (f (w 0)) ∧
    let z := 1 ||| ((xs.map fun v => (BitVec.ofBoolListLE (List.ofFn v)).toNat).take 9).foldr (fun x n => (1 <<< x) ||| n) (0 : Nat)
    ((412351002507954655326243329578934318874981703146650283916784096044541637842758341201223614134099467691662410119058126308282708879660341249848999954495679944995414971249386667972946346874060994041515075968964701817033682036727895786468819735856916292922439631073782438303405259242962588731517802355078651829493680327471260672573631292994791249327285295004967408927301208508872114396091605366945479817216307302138371 : Nat) >>> (2*(z%695))) % 4 ≠ 0

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool => ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    a = 0 →
    let w := fun i : Fin (c+1) => q ⟨0+a+1+b+1+i.val,by omega⟩
    ∀ f : (Fin 6 → Bool) → Fin 6 → Bool,
    (Function.Injective f ∧ ∀ x y, edge (f x) (f y) ↔ edge x y) →
    f (w 0) = (fun _ => false) →
    let xs := (List.ofFn fun i : Fin c => if h : 0+1+i.val < c+1 then w ⟨_,h⟩ else fun _ => false).map f
    xs.foldr (fun y g n x => ∃ i : Fin 6, i.val ≤ n ∧ (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ g (max (i.val+1) n) y)
      (fun (_ : Nat) (_ : Fin 6 → Bool) => True) 0 (f (w 0)) →
    let z := 1 ||| ((xs.map fun v => (BitVec.ofBoolListLE (List.ofFn v)).toNat).take 9).foldr (fun x n => (1 <<< x) ||| n) (0 : Nat)
    ((412351002507954655326243329578934318874981703146650283916784096044541637842758341201223614134099467691662410119058126308282708879660341249848999954495679944995414971249386667972946346874060994041515075968964701817033682036727895786468819735856916292922439631073782438303405259242962588731517802355078651829493680327471260672573631292994791249327285295004967408927301208508872114396091605366945479817216307302138371 : Nat) >>> (2*(z%695))) % 4 ≠ 1

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool => ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    a = 0 →
    let w := fun i : Fin (c+1) => q ⟨0+a+1+b+1+i.val,by omega⟩
    ∀ f : (Fin 6 → Bool) → Fin 6 → Bool,
    (Function.Injective f ∧ ∀ x y, edge (f x) (f y) ↔ edge x y) →
    f (w 0) = (fun _ => false) →
    let xs := (List.ofFn fun i : Fin c => if h : 0+1+i.val < c+1 then w ⟨_,h⟩ else fun _ => false).map f
    xs.foldr (fun y g n x => ∃ i : Fin 6, i.val ≤ n ∧ (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ g (max (i.val+1) n) y)
      (fun (_ : Nat) (_ : Fin 6 → Bool) => True) 0 (f (w 0)) →
    let z := 1 ||| ((xs.map fun v => (BitVec.ofBoolListLE (List.ofFn v)).toNat).take 9).foldr (fun x n => (1 <<< x) ||| n) (0 : Nat)
    ((412351002507954655326243329578934318874981703146650283916784096044541637842758341201223614134099467691662410119058126308282708879660341249848999954495679944995414971249386667972946346874060994041515075968964701817033682036727895786468819735856916292922439631073782438303405259242962588731517802355078651829493680327471260672573631292994791249327285295004967408927301208508872114396091605366945479817216307302138371 : Nat) >>> (2*(z%695))) % 4 ≠ 2

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool => ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 24 → min a c ≤ min b d →
    a = 0 →
    let w := fun i : Fin (c+1) => q ⟨0+a+1+b+1+i.val,by omega⟩
    ∀ f : (Fin 6 → Bool) → Fin 6 → Bool,
    (Function.Injective f ∧ ∀ x y, edge (f x) (f y) ↔ edge x y) →
    f (w 0) = (fun _ => false) →
    let xs := (List.ofFn fun i : Fin c => if h : 0+1+i.val < c+1 then w ⟨_,h⟩ else fun _ => false).map f
    xs.foldr (fun y g n x => ∃ i : Fin 6, i.val ≤ n ∧ (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) ∧ g (max (i.val+1) n) y)
      (fun (_ : Nat) (_ : Fin 6 → Bool) => True) 0 (f (w 0)) →
    let z := 1 ||| ((xs.map fun v => (BitVec.ofBoolListLE (List.ofFn v)).toNat).take 9).foldr (fun x n => (1 <<< x) ||| n) (0 : Nat)
    ((412351002507954655326243329578934318874981703146650283916784096044541637842758341201223614134099467691662410119058126308282708879660341249848999954495679944995414971249386667972946346874060994041515075968964701817033682036727895786468819735856916292922439631073782438303405259242962588731517802355078651829493680327471260672573631292994791249327285295004967408927301208508872114396091605366945479817216307302138371 : Nat) >>> (2*(z%695))) % 4 ≠ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B C D s q inj rel _ a b c d total hb hc seq ac le _ _ _ _ _ _ rank
  obtain ⟨f,h,o,n,e⟩ := A s q inj rel a b c d total seq ac le rank
  have e1 := B s q inj rel a b c d total seq ac le rank f h o n
  have e2 := C s q inj rel a b c d total seq ac le rank f h o n
  have e3 := D s q inj rel a b c d total seq ac le rank f h o n
  have four (z : Nat) : z%4 ≠ 0 → z%4 ≠ 1 → z%4 ≠ 2 → z%4 ≠ 3 → False := by omega
  exact four _ e e1 e2 e3
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1.main
