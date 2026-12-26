import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxHeartbeats 4000000 in
theorem budget (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 2) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 15 := by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1) := by
        split
        · rename_i ok
          split
          · rename_i mem
            have m := List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l := (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p := by
    have nd : l.Nodup := List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9 := by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have := sub (adjacent 0); have x1 := sub (adjacent 12); have x2 := sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem tight (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 1) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 14 := by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1) := by
        split
        · rename_i ok
          split
          · rename_i mem
            have m := List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l := (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p := by
    have nd : l.Nodup := List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9 := by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have := sub (adjacent 0); have x1 := sub (adjacent 12); have x2 := sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem strictBound (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 0) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 13 := by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1) := by
        split
        · rename_i ok
          split
          · rename_i mem
            have m := List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l := (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p := by
    have nd : l.Nodup := List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9 := by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have := sub (adjacent 0); have x1 := sub (adjacent 12); have x2 := sub (adjacent 48); omega)


def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (f 67 → ¬f 70 → f 76 → f 96 → f 103 → f 120 → False) ∧ (¬f 2 → ¬f 36 → ¬f 100 → False) ∧ (¬f 12 → ¬f 43 → ¬f 107 → False) ∧ (f 84 → f 96 → f 120 → f 126 → False) ∧ (f 48 → f 84 → f 96 → ¬f 100 → f 116 → f 127 → False) ∧ (¬f 12 → ¬f 63 → ¬f 127 → False) ∧ (f 12 → False) ∧ (¬f 67 → False) ∧ (f 112 → False) ∧ (f 124 → False) ∧ (¬f 60 → False) ∧ (¬f 76 → False) ∧ (f 44 → False) ∧ (f 68 → False) ∧ (¬f 96 → False) ∧ (f 80 → False) ∧ (¬f 48 → False) ∧ (¬f 84 → False) ∧ (f 92 → False) ∧ (¬f 103 → False) ∧ (f 36 → False) ∧ (f 100 → False) ∧ (¬f 38 → False) ∧ (¬f 27 → False) ∧ (f 99 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := fun n : Nat => if n ≤ 192 then f n else (n-651)%10+1 ≤ (([1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62] : List Nat).take ((n-651)/10)).countP (fun x => !w.contains x)
 ∀ m ∈ ([3676355,200685413206604354964544276617931456473770106576444198042326297825021106789207236889563144,841742255578631938377784576485211356967257894090287005778875873268905019546318771673669545529354,112937442124386185275053080644614288679502363424992677435944968,11884865584553965030996239492494392981546859621304328,5825948118439746682761480824261153636133233543176,277884259910673083174582708963690504,332467426410766863419809302172661841,38704303019693983834400880,36436459978889813157052528,38704451026150613521383488,29481814407956641152729144,17791240047990787158094,18897575807715434135616,24281393109399213549593,20743259866248803180617,4488147279157334,4452894187591756,1675800952999,2139904940121,977672297] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([22153782777262627323095458349475665196879311002873817896631714180766410571323494596655135022267553400735925861292744712,31844114567786148289719080454203086327658704142814237968369406897663381438569998488487944,31844175246546262573255881502574832647470299077125019050284748588536796186469796660955144,3707149909639994447734735107805179074526516295649907182168019761020504417370120,210727075092610010575955811447592885501989107263864586274414315528,55145235412297942028799945602554244579967695323990467948552,11931610711820681217577433871670698865504490367320111,1918691941017500979801233727049618739521675272,328570673421959062813803335498465328,86693444961240504277798027272,38552301740440372235305072,38700021644912363896438828,38553187580349274401228865,48519367304499027473647624,18381067484065580845152,24209337415480725628936,8362482547992961096,3748811226914871,4488147342071873,3660850535921742,2139837831177,399513,508099] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([9855275981143653651552199170735990126263786450991009208952536220500448721191715315946594196481692440277897107755016,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,102090218006732679851279382669469133731510428610747356825124872,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448,332467426412731515522692974689581143,86678778836866644507451508744,38704301289572648951834784,48371204388777428198195232,38704451025868880800481344,49728293124078369138329622,20665831270952141432857,18676792096425351938160,18824653522506067804224,7028836180875812948,3959917371410473,4329611320406102,2182900750512,399488,458947] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m
section
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro v1 v2 v3 v4 z w d h
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have edge := h.2.1
  have sub : ([0,12,48,7] : List Nat) ⊆ d := h.2.2.2.2.2.2.2.2.2.2.2
  have basePin (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+1) := by
    obtain ⟨i,j,_,a,b,c⟩ := (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1 := by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have alt (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+65) := by
    obtain ⟨i,j,_,a,b,c⟩ := (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1 := fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have upper (x a b c : Nat) (ok : x ≤ 128 ∧ a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∀ y ∈ [a,b,c], ((x-1)/64≠(y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ (x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true))
      (hx : f x) (ha : f a) (hb : f b) (hc : f c) : False := by
    obtain ⟨bx,ba,bb,bc,ab,ac,bd,pa,pb,pc,near⟩ := ok
    simp only [f, if_pos bx, if_pos ba, if_pos bb, if_pos bc] at hx ha hb hc
    obtain ⟨i,xi,si⟩ := hx
    have next (y : Nat) (hy : y ∈ [a,b,c]) (j : Fin 52) (yj : (z j).2.val=(y-1)%64)
        (sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val := by
      apply (edge i j).mp
      rcases near y hy with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans yj.symm))⟩
        intro t; rw [t] at si; exact ne (si.symm.trans sj)
      left
      refine ⟨?_,by rw [xi,yj]; exact r⟩
      have eq := si.trans (e.trans sj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    obtain ⟨u,au,su⟩ := ha
    obtain ⟨v,bv,sv⟩ := hb
    obtain ⟨t,ct,st⟩ := hc
    have u1 := next a (by simp) u au su
    have v1 := next b (by simp) v bv sv
    have t1 := next c (by simp) t ct st
    have uv : u ≠ v := by intro e; subst v; omega
    have ut : u ≠ t := by intro e; subst t; omega
    have vt : v ≠ t := by intro e; subst t; omega
    omega
  have absent (x : Nat) (b : x < 64) (a : ¬ f (x+1)) (c : ¬ f (x+65)) : x ∉ w := by
    intro mem
    obtain ⟨i,t⟩ := (h.2.2.2.2.2.2.2.1 x).mp mem
    have eq : (x+65-1)%64=x := by omega
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a c
    by_cases r : (z i).1=(z 0).1
    · exact a ⟨i,by omega,by rw [if_pos r];omega⟩
    exact c ⟨i,by omega,by rw [if_neg r];omega⟩
  have deg := h.2.2.2.2.2.2.2.2.2.1
  let adjacent (x y : Nat) := [1,2,4,8,16,32].contains (x ^^^ y)
  let odd (x : Nat) := (List.range 6).countP x.testBit % 2 == 1
  let pool (x y : Nat) (u : Nat) := adjacent 0 u || adjacent 12 u || adjacent 48 u || u == x || u == y
  have pay := budget adjacent odd pool (fun _ _ _ => rfl) w
  have pair (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ ((List.range 64).filter odd).countP (pool x y) = 16)
      (a : ¬f (x+1)) (b : ¬f (y+1)) (c : ¬f (x+65)) (e : ¬f (y+65)) : False := by
    have q := pay x y (h.2.2.2.2.2.2.2.2.2.2.1 true) (deg 0 (sub (by simp))) (deg 12 (sub (by simp)))
      (deg 48 (sub (by simp))) (absent x ok.1 a c) (absent y ok.2.1 b e)
    rw [ok.2.2] at q
    omega

  have clash (x y : Nat) (ok : adjacent 0 x = true ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && u != x) || adjacent 12 u || adjacent 48 u || u == y || u == y) = 15)
      (mx : x ∈ w) (my : y ∉ w) : False := by
    let trim := fun v u => adjacent v u && (v != 0 || u != x)
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) ≤ l.countP (adjacent 0) := by
      induction l with
      | nil => simp
      | cons u l ih =>
        by_cases e : u = x
        · subst u
          simp [List.countP_cons,trim,ok.1] at *
          omega
        have ne := Ne.symm e
        simp [List.countP_cons,trim,e,ne] at *
        omega
    have bound : w.countP (trim 0) ≤ 1 := by
      have t := cut w
      rw [if_pos mx] at t
      have d0 : w.countP (adjacent 0) ≤ 2 := deg 0 (sub (by simp))
      omega
    have q := tight trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w y y (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) my my
    have e := ok.2
    simp only [trim,ne_eq,beq_self_eq_true,bne_iff_ne] at q
    simp [trim] at q
    simp at e
    omega
  let track : List Nat := [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
  let c := fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
  have stay (i j : Nat) (b : i < track.length) (t : c i j) : c (i+1) j := by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    omega
  have twice (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 32 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 32)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 32 ∈ w) : False := by
    let trim := fun v u => adjacent v u && (v != 0 || (u != x && u != 32))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 32 ∈ l then 1 else 0) ≤ l.countP (adjacent 0) := by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne := ok.2.1
        have nx := ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 32
        · subst u; simp [List.countP_cons,trim,show adjacent 0 32 = true by decide,ne,nx] at *; omega
        simp [List.countP_cons,trim,e,b,Ne.symm e,Ne.symm b] at *
        omega
    have bound : w.countP (trim 0) ≤ 0 := by
      have t := cut w
      rw [if_pos mx, if_pos my] at t
      have d0 : w.countP (adjacent 0) ≤ 2 := deg 0 (sub (by simp))
      omega
    have no : 64 ∉ w := by
      intro m
      obtain ⟨j,e⟩ := (h.2.2.2.2.2.2.2.1 64).mp m
      omega
    have q := strictBound trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w 64 64 (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) no no
    have e := ok.2.2
    simp [trim] at q
    simp at e
    omega
  have bucket2 := v2 z w d h
  have p596235 : (f 97 → c 24 7 → False) := bucket2 3676355 (by decide +kernel)
  have p602719 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 52 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 92 → f 97 → ¬f 100 → f 112 → f 127 → ¬c 15 7 → False) := bucket2 200685413206604354964544276617931456473770106576444198042326297825021106789207236889563144 (by decide +kernel)
  have p603232 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 24 → f 26 → f 27 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → f 140 → ¬c 15 7 → False) := bucket2 841742255578631938377784576485211356967257894090287005778875873268905019546318771673669545529354 (by decide +kernel)
  have p602936 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 88 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → f 140 → False) := bucket2 112937442124386185275053080644614288679502363424992677435944968 (by decide +kernel)
  have p602044 : (¬f 4 → f 12 → ¬f 16 → f 32 → f 42 → ¬f 56 → f 63 → f 64 → ¬f 76 → ¬f 88 → ¬f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := bucket2 11884865584553965030996239492494392981546859621304328 (by decide +kernel)
  have p602964 : (¬f 4 → f 12 → ¬f 28 → ¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → ¬f 100 → f 124 → f 127 → False) := bucket2 5825948118439746682761480824261153636133233543176 (by decide +kernel)
  have p481021 : (¬f 4 → f 12 → f 27 → f 32 → f 36 → f 39 → f 43 → ¬f 47 → ¬f 59 → ¬f 76 → ¬f 107 → False) := bucket2 277884259910673083174582708963690504 (by decide +kernel)
  have p601076 : (f 40 → f 63 → f 64 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → ¬f 128 → False) := bucket2 332467426410766863419809302172661841 (by decide +kernel)
  have p72426 : (¬f 56 → f 86 → ¬f 88 → ¬f 104 → ¬f 116 → f 120 → f 126 → ¬f 128 → False) := bucket2 38704303019693983834400880 (by decide +kernel)
  have p112420 : (¬f 56 → ¬f 88 → f 96 → ¬f 104 → f 112 → ¬f 116 → ¬f 119 → f 120 → False) := bucket2 36436459978889813157052528 (by decide +kernel)
  have p590907 : (¬f 32 → ¬f 92 → f 97 → f 112 → f 120 → f 126 → f 127 → ¬f 128 → False) := bucket2 38704451026150613521383488 (by decide +kernel)
  have p600163 : (¬f 28 → ¬f 56 → f 62 → ¬f 86 → ¬f 88 → f 92 → f 96 → f 97 → False) := bucket2 29481814407956641152729144 (by decide +kernel)
  have p120607 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 111 → ¬f 119 → f 120 → False) := bucket2 17791240047990787158094 (by decide +kernel)
  have p344306 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → f 112 → ¬f 128 → False) := bucket2 18897575807715434135616 (by decide +kernel)
  have p568152 : (f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → f 164 → False) := bucket2 24281393109399213549593 (by decide +kernel)
  have p601085 : (f 36 → ¬f 46 → f 97 → f 118 → f 120 → f 126 → f 140 → False) := bucket2 20743259866248803180617 (by decide +kernel)
  have p195265 : (¬f 43 → f 97 → f 112 → f 124 → f 127 → False) := bucket2 4488147279157334 (by decide +kernel)
  have p516612 : (¬f 38 → f 97 → f 112 → f 120 → f 126 → False) := bucket2 4452894187591756 (by decide +kernel)
  have p191222 : (f 83 → ¬f 84 → ¬f 91 → f 97 → False) := bucket2 1675800952999 (by decide +kernel)
  have p571774 : (f 44 → f 97 → f 120 → f 124 → False) := bucket2 2139904940121 (by decide +kernel)
  have p514876 : (f 52 → f 97 → f 116 → False) := bucket2 977672297 (by decide +kernel)
  have bucket3 := v3 z w d h
  have p602659 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → ¬f 44 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 87 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 119 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → f 140 → False) := bucket3 22153782777262627323095458349475665196879311002873817896631714180766410571323494596655135022267553400735925861292744712 (by decide +kernel)
  have p601410 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 48 → f 56 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → ¬f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := bucket3 31844114567786148289719080454203086327658704142814237968369406897663381438569998488487944 (by decide +kernel)
  have p602598 : (¬f 4 → f 12 → f 26 → ¬f 30 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := bucket3 31844175246546262573255881502574832647470299077125019050284748588536796186469796660955144 (by decide +kernel)
  have p602104 : (¬f 4 → ¬f 32 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 94 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := bucket3 3707149909639994447734735107805179074526516295649907182168019761020504417370120 (by decide +kernel)
  have p603192 : (¬f 4 → f 12 → f 27 → ¬f 32 → f 42 → f 43 → ¬f 44 → f 56 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → ¬f 126 → f 127 → ¬f 128 → False) := bucket3 210727075092610010575955811447592885501989107263864586274414315528 (by decide +kernel)
  have p602830 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → f 140 → False) := bucket3 55145235412297942028799945602554244579967695323990467948552 (by decide +kernel)
  have p602549 : (f 23 → ¬f 24 → f 32 → f 62 → f 64 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := bucket3 11931610711820681217577433871670698865504490367320111 (by decide +kernel)
  have p95430 : (¬f 4 → ¬f 6 → ¬f 10 → f 12 → ¬f 16 → ¬f 18 → f 22 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 44 → ¬f 54 → ¬f 76 → ¬f 86 → False) := bucket3 1918691941017500979801233727049618739521675272 (by decide +kernel)
  have p583766 : (¬f 24 → ¬f 32 → ¬f 52 → ¬f 55 → f 63 → f 92 → f 97 → f 112 → f 120 → f 124 → f 126 → False) := bucket3 328570673421959062813803335498465328 (by decide +kernel)
  have p196137 : (¬f 4 → ¬f 16 → ¬f 28 → f 43 → ¬f 76 → f 92 → f 97 → f 124 → ¬f 140 → False) := bucket3 86693444961240504277798027272 (by decide +kernel)
  have p112413 : (¬f 56 → ¬f 88 → ¬f 104 → f 112 → ¬f 116 → ¬f 119 → f 120 → f 127 → False) := bucket3 38552301740440372235305072 (by decide +kernel)
  have p133194 : (¬f 22 → ¬f 32 → ¬f 80 → ¬f 92 → ¬f 94 → f 96 → f 97 → ¬f 128 → False) := bucket3 38700021644912363896438828 (by decide +kernel)
  have p591297 : (f 32 → f 52 → ¬f 92 → f 97 → f 112 → f 124 → f 126 → f 127 → False) := bucket3 38553187580349274401228865 (by decide +kernel)
  have p602560 : (¬f 4 → f 12 → f 27 → f 32 → f 43 → ¬f 44 → ¬f 76 → f 160 → False) := bucket3 48519367304499027473647624 (by decide +kernel)
  have p499808 : (¬f 48 → f 96 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → f 124 → False) := bucket3 18381067484065580845152 (by decide +kernel)
  have p572260 : (¬f 4 → f 38 → ¬f 44 → ¬f 52 → f 97 → ¬f 100 → ¬f 164 → False) := bucket3 24209337415480725628936 (by decide +kernel)
  have p117223 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False) := bucket3 8362482547992961096 (by decide +kernel)
  have p146580 : (f 27 → ¬f 42 → ¬f 67 → f 97 → f 106 → False) := bucket3 3748811226914871 (by decide +kernel)
  have p202073 : (f 32 → f 97 → ¬f 120 → f 124 → f 127 → False) := bucket3 4488147342071873 (by decide +kernel)
  have p541968 : (¬f 39 → f 79 → f 95 → f 97 → ¬f 104 → False) := bucket3 3660850535921742 (by decide +kernel)
  have p589744 : (f 4 → f 97 → f 112 → f 124 → False) := bucket3 2139837831177 (by decide +kernel)
  have p561135 : (f 76 → f 97 → False) := bucket3 399513 (by decide +kernel)
  have p597556 : (f 97 → ¬f 124 → False) := bucket3 508099 (by decide +kernel)
  have bucket4 := v4 z w d h
  have p601137 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 18 → f 20 → f 22 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 48 → ¬f 55 → ¬f 56 → ¬f 60 → ¬f 62 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 96 → f 97 → ¬f 104 → f 119 → ¬f 127 → ¬f 128 → False) := bucket4 9855275981143653651552199170735990126263786450991009208952536220500448721191715315946594196481692440277897107755016 (by decide +kernel)
  have p602209 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 28 → f 32 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 48 → f 62 → ¬f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → ¬f 128 → False) := bucket4 2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304 (by decide +kernel)
  have p600874 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → ¬f 24 → ¬f 30 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 56 → ¬f 60 → ¬f 76 → ¬f 80 → ¬f 86 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 97 → ¬f 109 → f 120 → f 124 → f 126 → ¬f 128 → False) := bucket4 15548854365574325763698851885310453185865078665601888367882480391004207051523351431176 (by decide +kernel)
  have p602762 : (¬f 4 → f 12 → ¬f 16 → f 32 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 52 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → False) := bucket4 1803057496749367575745481244338017829200383256967360479001190537814863824904 (by decide +kernel)
  have p601053 : (¬f 4 → ¬f 32 → ¬f 40 → f 56 → f 63 → f 64 → ¬f 66 → ¬f 67 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 120 → f 124 → f 126 → ¬f 127 → False) := bucket4 102090218006732679851279382669469133731510428610747356825124872 (by decide +kernel)
  have p600800 : (¬f 4 → ¬f 32 → f 63 → ¬f 66 → ¬f 67 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 114 → f 120 → f 124 → f 126 → False) := bucket4 24244236490998733803790410208548933523811846388342456328 (by decide +kernel)
  have p600775 : (f 38 → ¬f 40 → ¬f 44 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := bucket4 5803157023750564986029780100651979873248407093325 (by decide +kernel)
  have p603659 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → f 88 → f 97 → f 112 → f 124 → False) := bucket4 662247732249915130834586356385012797448 (by decide +kernel)
  have p581912 : (f 43 → f 47 → ¬f 48 → f 63 → ¬f 88 → ¬f 93 → f 97 → ¬f 104 → f 112 → f 126 → ¬f 128 → False) := bucket4 332467426412731515522692974689581143 (by decide +kernel)
  have p112234 : (¬f 4 → f 12 → ¬f 16 → f 26 → ¬f 28 → f 42 → ¬f 44 → ¬f 76 → ¬f 140 → False) := bucket4 86678778836866644507451508744 (by decide +kernel)
  have p112362 : (¬f 80 → f 86 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 126 → ¬f 128 → False) := bucket4 38704301289572648951834784 (by decide +kernel)
  have p127317 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → f 62 → ¬f 96 → ¬f 160 → False) := bucket4 48371204388777428198195232 (by decide +kernel)
  have p590910 : (¬f 32 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 126 → f 127 → ¬f 128 → False) := bucket4 38704451025868880800481344 (by decide +kernel)
  have p601201 : (¬f 11 → f 12 → f 20 → f 26 → f 42 → ¬f 44 → ¬f 76 → f 164 → False) := bucket4 49728293124078369138329622 (by decide +kernel)
  have p228974 : (f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False) := bucket4 20665831270952141432857 (by decide +kernel)
  have p506109 : (¬f 56 → ¬f 88 → f 112 → ¬f 116 → ¬f 118 → f 120 → f 126 → False) := bucket4 18676792096425351938160 (by decide +kernel)
  have p597750 : (¬f 32 → ¬f 80 → ¬f 88 → f 91 → f 96 → f 124 → f 127 → False) := bucket4 18824653522506067804224 (by decide +kernel)
  have p187728 : (¬f 42 → ¬f 66 → ¬f 67 → ¬f 81 → f 91 → f 97 → False) := bucket4 7028836180875812948 (by decide +kernel)
  have p511634 : (f 20 → f 52 → f 56 → f 97 → f 112 → False) := bucket4 3959917371410473 (by decide +kernel)
  have p573218 : (¬f 43 → ¬f 75 → f 97 → f 112 → ¬f 123 → False) := bucket4 4329611320406102 (by decide +kernel)
  have p600527 : (¬f 88 → f 97 → ¬f 126 → ¬f 127 → False) := bucket4 2182900750512 (by decide +kernel)
  have p594101 : (¬f 64 → f 97 → False) := bucket4 399488 (by decide +kernel)
  have p599803 : (f 97 → ¬f 112 → False) := bucket4 458947 (by decide +kernel)
  have p321 : (f 6 → f 22 → f 38 → False) := fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p542 : (f 10 → f 12 → f 26 → f 42 → False) := fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p589 : (f 11 → f 12 → f 27 → f 75 → False) := fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p734 : (f 15 → f 79 → False) := by
    intro h1 h3
    have h0 : f 13 := basePin 12 (by simp) (by decide)
    have h2 : f 77 := alt 12 (by simp) (by decide)
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=14 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=14 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩ := h3
    have t01 := (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23 := (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02 := (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13 := (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3 := by intro eq; subst i3; omega
    have d2 : i1 ≠ i2 := by intro eq; subst i2; omega
    omega
  have p878 : (f 12 → f 16 → f 32 → False) := fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False) := fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False) := fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p1336 : (f 23 → f 24 → f 32 → False) := fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1343 : (f 20 → f 22 → f 24 → False) := fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have p1355 : (f 20 → f 24 → f 56 → False) := fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False) := fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False) := fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1597 : (f 12 → f 28 → f 32 → f 92 → False) := fun t12 t28 t32 t92 => upper 28 12 32 92 (by decide) t28 t12 t32 t92
  have p1600 : (f 12 → f 20 → f 28 → f 92 → False) := fun t12 t20 t28 t92 => upper 28 12 20 92 (by decide) t28 t12 t20 t92
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False) := fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1714 : (f 22 → f 26 → f 30 → f 62 → False) := fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have p1718 : (f 26 → f 30 → f 62 → f 94 → False) := fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False) := fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1831 : (f 30 → f 32 → f 64 → f 96 → False) := fun t30 t32 t64 t96 => upper 32 30 64 96 (by decide) t32 t30 t64 t96
  have p1837 : (f 28 → f 32 → f 64 → f 96 → False) := fun t28 t32 t64 t96 => upper 32 28 64 96 (by decide) t32 t28 t64 t96
  have p1840 : (f 24 → f 32 → f 64 → f 96 → False) := fun t24 t32 t64 t96 => upper 32 24 64 96 (by decide) t32 t24 t64 t96
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False) := fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False) := fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2350 : (f 36 → f 39 → f 40 → False) := fun t36 t39 t40 => upper 40 8 36 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t39
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False) := fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2633 : (f 12 → f 42 → f 44 → f 48 → False) := fun t12 t42 t44 t48 => upper 44 12 42 48 (by decide) t44 t12 t42 t48
  have p2910 : (f 46 → f 48 → f 64 → f 112 → False) := fun t46 t48 t64 t112 => upper 48 46 64 112 (by decide) t48 t46 t64 t112
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False) := fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False) := fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3472 : (f 55 → f 56 → f 64 → f 120 → False) := fun t55 t56 t64 t120 => upper 56 55 64 120 (by decide) t56 t55 t64 t120
  have p3494 : (f 24 → f 56 → f 64 → f 120 → False) := fun t24 t56 t64 t120 => upper 56 24 64 120 (by decide) t56 t24 t64 t120
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False) := fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3708 : (f 27 → f 43 → f 59 → f 63 → False) := fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have p3781 : (f 52 → f 60 → f 64 → f 124 → False) := fun t52 t60 t64 t124 => upper 60 52 64 124 (by decide) t60 t52 t64 t124
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False) := fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4055 : (f 32 → f 60 → f 63 → f 64 → False) := fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have p4057 : (f 48 → f 56 → f 63 → f 64 → False) := fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have p4058 : (f 32 → f 56 → f 63 → f 64 → False) := fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have p4060 : (f 32 → f 48 → f 63 → f 64 → False) := fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False) := fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False) := fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4070 : (f 32 → f 48 → f 62 → f 64 → False) := fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have p4135 : (f 66 → f 97 → False) := fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4739 : (f 79 → f 93 → False) := fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have p4740 : (f 79 → f 109 → False) := fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
  have p4831 : (f 79 → f 95 → f 111 → False) := fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p5247 : (f 86 → f 88 → f 96 → False) := fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False) := fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5426 : (f 90 → f 92 → f 96 → f 124 → False) := fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False) := fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5439 : (f 28 → f 92 → f 96 → f 124 → False) := fun t28 t92 t96 t124 => upper 92 28 96 124 (by decide) t92 t28 t96 t124
  have p5546 : (f 79 → f 91 → f 95 → f 96 → False) := fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have p5637 : (f 97 → f 98 → False) := fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False) := fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False) := fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False) := fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5987 : (f 104 → f 112 → f 120 → False) := fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False) := fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False) := fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False) := fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6366 : (f 97 → f 114 → False) := fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False) := fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6385 : (f 97 → f 121 → False) := fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False) := fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False) := fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False) := fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False) := fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False) := fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have p6636 : (f 55 → f 87 → f 119 → f 120 → False) := fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have p6848 : (f 92 → f 116 → f 123 → f 124 → False) := fun t92 t116 t123 t124 => upper 124 92 116 123 (by decide) t124 t92 t116 t123
  have p7026 : (f 112 → f 120 → f 126 → f 128 → False) := fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
  have p7029 : (f 96 → f 112 → f 126 → f 128 → False) := fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have p7035 : (f 96 → f 112 → f 124 → f 128 → False) := fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have p7036 : (f 64 → f 112 → f 124 → f 128 → False) := fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
  have p17074 : (f 5 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17076 : (f 69 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17139 : (f 9 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17141 : (f 73 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17171 : (¬f 12 → ¬f 76 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have p17195 : (f 17 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17197 : (f 81 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17224 : (¬f 20 → ¬f 84 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have p17240 : (¬f 22 → ¬f 86 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17255 : (¬f 23 → ¬f 87 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17269 : (¬f 26 → ¬f 90 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17282 : (¬f 27 → ¬f 91 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17294 : (¬f 32 → ¬f 96 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 31 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 31 (by decide) lo hi)
  have p17306 : (¬f 36 → f 97 → ¬f 100 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17310 : (¬f 39 → f 97 → ¬f 103 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
  have p17312 : (¬f 42 → f 97 → ¬f 106 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17314 : (¬f 43 → f 97 → ¬f 107 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17318 : (¬f 56 → f 97 → ¬f 120 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
  have p17322 : (¬f 62 → f 97 → ¬f 126 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17324 : (¬f 63 → f 97 → ¬f 127 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have p18371 : (c 15 7 → ¬c 16 7 → False) := fun u h => h (stay 15 7 (by decide) u)
  have p18392 : (c 16 7 → ¬c 17 7 → False) := fun u h => h (stay 16 7 (by decide) u)
  have p18413 : (c 17 7 → ¬c 18 7 → False) := fun u h => h (stay 17 7 (by decide) u)
  have p18434 : (c 18 7 → ¬c 19 7 → False) := fun u h => h (stay 18 7 (by decide) u)
  have p18455 : (c 19 7 → ¬c 20 7 → False) := fun u h => h (stay 19 7 (by decide) u)
  have p18476 : (c 20 7 → ¬c 21 7 → False) := fun u h => h (stay 20 7 (by decide) u)
  have p18497 : (c 21 7 → ¬c 22 7 → False) := fun u h => h (stay 21 7 (by decide) u)
  have p18518 : (c 22 7 → ¬c 23 7 → False) := fun u h => h (stay 22 7 (by decide) u)
  have p18539 : (c 23 7 → ¬c 24 7 → False) := fun u h => h (stay 23 7 (by decide) u)
  have p95431 : (¬f 4 → ¬f 6 → ¬f 10 → f 12 → ¬f 16 → f 20 → f 22 → ¬f 24 → f 26 → ¬f 28 → ¬f 30 → ¬f 44 → ¬f 54 → ¬f 76 → ¬f 86 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p95430 u0 u1 u2 u3 u4 (fun tmp => p985 tmp u5 u6 u8) u6 u7 u9 u10 u11 u12 u13 u14
  have p95432 : (¬f 4 → ¬f 6 → f 12 → ¬f 16 → f 20 → f 22 → ¬f 24 → f 26 → ¬f 28 → ¬f 30 → f 42 → ¬f 44 → ¬f 54 → ¬f 76 → ¬f 86 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p95431 u0 u1 (fun tmp => p542 tmp u2 u7 u10) u2 u3 u4 u5 u6 u7 u8 u9 u11 u12 u13 u14
  have p112235 : (¬f 4 → f 12 → ¬f 16 → f 26 → ¬f 28 → f 42 → f 48 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p112234 u0 u1 u2 u3 u4 u5 (fun tmp => p2633 u1 u5 tmp u6) u7 u8
  have p112236 : (¬f 4 → f 12 → f 26 → ¬f 28 → f 42 → f 48 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p112235 u0 u1 (fun tmp => p879 u1 tmp u5) u2 u3 u4 u5 u6 u7
  have p112363 : (¬f 80 → f 86 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p112362 u0 u1 u2 u3 u4 u5 u7 (fun tmp => p7029 u5 u6 u7 tmp)
  have p112364 : (¬f 80 → f 86 → ¬f 92 → ¬f 95 → f 96 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p112363 u0 u1 (fun tmp => p5247 u1 tmp u4) u2 u3 u4 u5 u6
  have p112414 : (¬f 56 → ¬f 88 → f 112 → ¬f 116 → ¬f 119 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p112413 u0 u1 (fun tmp => p5987 tmp u2 u5) u2 u3 u4 u5 u6
  have p112421 : (¬f 56 → ¬f 88 → f 96 → f 112 → ¬f 116 → ¬f 119 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p112420 u0 u1 u2 (fun tmp => p5987 tmp u3 u6) u3 u4 u5 u6
  have p118900 : (¬f 36 → f 97 → ¬f 98 → ¬f 99 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p17306 u0 u1 (fun tmp => p117223 u0 u2 u3 tmp u4 u5)
  have p118901 : (¬f 36 → f 97 → ¬f 99 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p118900 u0 u1 (fun tmp => p5637 u1 tmp) u2 u3 u4
  have p118902 : (¬f 36 → f 97 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 => p118901 u0 u1 (fun tmp => p5647 u1 tmp) u2 u3
  have p120608 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 111 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p120607 u0 u1 u2 u3 u4 (fun tmp => p6631 u3 tmp u5 u6) u5
  have p125052 : (¬f 56 → f 87 → ¬f 88 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p112414 u0 u2 u3 u4 (fun tmp => p6632 u1 tmp u5 u6) u5 u6
  have p133195 : (f 26 → f 30 → ¬f 32 → f 62 → ¬f 80 → ¬f 92 → ¬f 94 → f 96 → f 97 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p133194 (fun tmp => p1714 tmp u0 u1 u3) u2 u4 u5 u6 u7 u8 u9
  have p133196 : (f 26 → f 30 → ¬f 32 → f 62 → ¬f 80 → ¬f 92 → f 96 → f 97 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p133195 u0 u1 u2 u3 u4 u5 (fun tmp => p1718 u0 u1 u3 tmp) u6 u7 u8
  have p133197 : (f 26 → f 30 → f 62 → ¬f 80 → ¬f 92 → f 96 → f 97 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p133196 u0 u1 (fun tmp => p1705 u0 u1 tmp u2) u2 u3 u4 u5 u6 u7
  have p142162 : (f 55 → f 63 → ¬f 87 → f 97 → f 119 → False) := fun u0 u1 u2 u3 u4 => p17255 (fun tmp => p3422 tmp u0 u1 u4) u2 u3
  have p142163 : (f 55 → f 63 → f 97 → f 119 → f 120 → False) := fun u0 u1 u2 u3 u4 => p142162 u0 u1 (fun tmp => p6636 u0 tmp u3 u4) u2 u3
  have p146581 : (f 27 → ¬f 42 → f 97 → f 106 → False) := fun u0 u1 u2 u3 => p146580 u0 u1 (fun tmp => p4145 tmp u2) u2 u3
  have p146582 : (f 27 → ¬f 42 → f 97 → False) := fun u0 u1 u2 => p17312 u1 u2 (fun tmp => p146581 u0 u1 u2 tmp)
  have p183669 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p120608 u0 u1 u2 u3 (fun tmp => p6277 u3 tmp u4 u6) u5 u6
  have p183670 : (¬f 39 → f 97 → ¬f 99 → ¬f 101 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p17310 u0 u1 (fun tmp => p183669 u0 u2 u3 tmp u4 u5 u6)
  have p183671 : (¬f 39 → f 97 → ¬f 101 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p183670 u0 u1 (fun tmp => p5647 u1 tmp) u2 u3 u4 u5
  have p183672 : (¬f 39 → f 97 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 => p183671 u0 u1 (fun tmp => p5653 u1 tmp) u2 u3 u4
  have p187729 : (¬f 27 → ¬f 42 → ¬f 66 → ¬f 67 → ¬f 81 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 => p17282 u0 (fun tmp => p187728 u1 u2 u3 u4 tmp u5) u5
  have p187730 : (¬f 42 → ¬f 66 → ¬f 67 → ¬f 81 → f 97 → False) := fun u0 u1 u2 u3 u4 => p187729 (fun tmp => p146582 tmp u0 u4) u0 u1 u2 u3 u4
  have p187731 : (¬f 42 → ¬f 66 → ¬f 67 → f 97 → False) := fun u0 u1 u2 u3 => p187730 u0 u1 u2 (fun tmp => p17197 tmp u3) u3
  have p187732 : (¬f 42 → ¬f 67 → f 97 → False) := fun u0 u1 u2 => p187731 u0 (fun tmp => p4135 tmp u2) u1 u2
  have p187733 : (¬f 42 → f 97 → False) := fun u0 u1 => p187732 u0 (fun tmp => p4145 tmp u1) u1
  have p188347 : (¬f 36 → f 97 → f 100 → f 112 → ¬f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p118902 u0 u1 (fun tmp => p6162 u2 tmp u3 u5) u4
  have p188348 : (¬f 36 → f 97 → f 112 → ¬f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p17306 u0 u1 (fun tmp => p188347 u0 u1 tmp u2 u3 u4)
  have p190579 : (c 15 7 → ¬c 17 7 → False) := fun u0 u1 => p18371 u0 (fun tmp => p18392 tmp u1)
  have p190588 : (c 17 7 → ¬c 19 7 → False) := fun u0 u1 => p18413 u0 (fun tmp => p18434 tmp u1)
  have p190596 : (c 19 7 → ¬c 21 7 → False) := fun u0 u1 => p18455 u0 (fun tmp => p18476 tmp u1)
  have p190604 : (c 21 7 → ¬c 23 7 → False) := fun u0 u1 => p18497 u0 (fun tmp => p18518 tmp u1)
  have p198540 : (¬f 4 → f 12 → ¬f 16 → f 26 → f 32 → f 42 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p112234 u0 u1 u2 u3 (fun tmp => p1584 u1 u3 tmp u4) u5 u6 u7 u8
  have p334354 : (¬f 56 → f 86 → ¬f 88 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p72426 u0 u1 u2 u3 u5 u6 u7 (fun tmp => p7026 u4 u6 u7 tmp)
  have p334355 : (¬f 56 → f 86 → ¬f 88 → f 112 → ¬f 116 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p334354 u0 u1 u2 (fun tmp => p5987 tmp u3 u5) u3 u4 u5 u6
  have p344307 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → f 112 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p344306 u0 u1 u2 u3 u4 u5 (fun tmp => p7035 u4 u5 u6 tmp)
  have p354297 : (f 12 → ¬f 16 → ¬f 24 → f 27 → ¬f 31 → f 32 → f 62 → ¬f 96 → ¬f 160 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p127317 u1 u2 (fun tmp => p1574 u0 u3 tmp u5) u4 u5 u6 u7 u8
  have p354298 : (f 12 → ¬f 16 → f 23 → ¬f 24 → f 27 → f 32 → f 62 → ¬f 96 → ¬f 160 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p354297 u0 u1 u3 u4 (fun tmp => p1752 u2 u4 tmp u5) u5 u6 u7 u8
  have p600776 : (f 38 → ¬f 40 → ¬f 44 → ¬f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p600775 u0 u1 u2 u3 (fun tmp => p4885 tmp u6 u9) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p600777 : (f 38 → ¬f 40 → ¬f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p600776 u0 u1 (fun tmp => p571774 tmp u6 u9 u10) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p600778 : (f 38 → ¬f 40 → ¬f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p597556 u6 (fun tmp => p600777 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10 u11)
  have p600779 : (f 38 → ¬f 40 → ¬f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p600778 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p5987 tmp u7 u8) u7 u8 u9 u10
  have p600780 : (¬f 40 → ¬f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p516612 (fun tmp => p600779 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9) u5 u6 u7 u8
  have p600781 : (¬f 40 → ¬f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p599803 u5 (fun tmp => p600780 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8)
  have p600782 : (¬f 40 → ¬f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p600527 u2 u5 (fun tmp => p600781 u0 u1 u2 u3 u4 u5 u6 tmp u7) u7
  have p600801 : (¬f 4 → ¬f 32 → f 63 → ¬f 67 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 114 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p600800 u0 u1 u2 (fun tmp => p4135 tmp u9) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p600802 : (¬f 4 → ¬f 32 → f 63 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 114 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p600801 u0 u1 u2 (fun tmp => p4145 tmp u8) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p600803 : (¬f 4 → ¬f 32 → f 63 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p600802 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p6366 u8 tmp) u11 u12 u13
  have p600804 : (¬f 32 → f 63 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p600803 (fun tmp => p589744 tmp u7 u9 u11) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p600805 : (¬f 32 → f 63 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p597556 u7 (fun tmp => p600804 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11)
  have p600806 : (¬f 32 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p17324 (fun tmp => p600805 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10) u6 u11
  have p600807 : (¬f 32 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p600527 u3 u6 (fun tmp => p600806 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10) u10
  have p600808 : (¬f 32 → f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p600807 u0 u1 (fun tmp => p4885 tmp u4 u7) u2 u3 u4 u5 u6 u7 u8 u9
  have p600809 : (¬f 32 → f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p600808 u0 u1 u2 u3 u4 u5 (fun tmp => p5987 tmp u6 u7) u6 u7 u8
  have p600810 : (¬f 32 → f 79 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p599803 u5 (fun tmp => p600809 u0 u1 u2 u3 u4 u5 tmp u6 u7)
  have p600811 : (¬f 4 → f 12 → f 27 → f 32 → f 36 → f 39 → f 43 → ¬f 47 → f 63 → ¬f 76 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p481021 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p3708 u2 u6 tmp u8) u9 u10
  have p600812 : (¬f 4 → f 12 → f 27 → f 32 → f 36 → f 39 → f 43 → ¬f 48 → f 63 → ¬f 76 → ¬f 88 → ¬f 93 → f 97 → ¬f 104 → ¬f 107 → f 112 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p600811 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p581912 u6 tmp u7 u8 u10 u11 u12 u13 u15 u16 u17) u8 u9 u14
  have p600813 : (¬f 4 → f 12 → f 27 → f 32 → f 39 → f 43 → ¬f 48 → f 63 → ¬f 76 → ¬f 88 → ¬f 93 → f 97 → ¬f 100 → ¬f 104 → ¬f 107 → f 112 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p17306 (fun tmp => p600812 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u16 u17) u11 u12
  have p600814 : (¬f 4 → f 12 → f 27 → f 32 → f 39 → ¬f 48 → f 63 → ¬f 76 → ¬f 88 → ¬f 93 → f 97 → ¬f 100 → ¬f 104 → ¬f 107 → f 112 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p17314 (fun tmp => p600813 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u10 u13
  have p600815 : (¬f 4 → f 12 → f 27 → f 32 → f 39 → ¬f 48 → f 63 → ¬f 76 → ¬f 88 → ¬f 93 → f 97 → ¬f 104 → ¬f 107 → f 108 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p600814 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p6162 tmp u13 u14 u15) u11 u12 u14 u16 u17
  have p600816 : (¬f 4 → f 12 → f 27 → f 32 → f 39 → ¬f 48 → f 63 → ¬f 76 → ¬f 88 → ¬f 93 → f 97 → ¬f 104 → f 108 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p600815 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p6143 tmp u12 u13 u14) u12 u13 u14 u15 u16
  have p600817 : (¬f 4 → f 12 → f 32 → f 39 → ¬f 48 → f 63 → ¬f 76 → ¬f 88 → ¬f 91 → ¬f 93 → f 97 → ¬f 104 → f 108 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p17282 (fun tmp => p600816 u0 u1 tmp u2 u3 u4 u5 u6 u7 u9 u10 u11 u12 u13 u14 u15 u16) u8 u10
  have p600818 : (¬f 4 → f 12 → f 32 → f 39 → ¬f 48 → f 63 → ¬f 76 → ¬f 88 → ¬f 91 → ¬f 93 → f 96 → f 97 → ¬f 104 → ¬f 111 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p499808 u4 u10 u12 (fun tmp => p600817 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u11 u12 tmp u14 u15 u16 u17) u13 u14 u15
  have p600819 : (¬f 4 → f 12 → f 32 → f 39 → ¬f 48 → f 63 → ¬f 76 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 111 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p600818 u0 u1 u2 u3 u4 u5 u6 u8 (fun tmp => p5546 u7 tmp u10 u11) u9 u11 u12 u13 u14 u15 u16 u17 u18
  have p600820 : (¬f 4 → f 12 → f 32 → f 39 → ¬f 48 → f 63 → ¬f 76 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p600819 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun tmp => p4831 u7 u10 tmp) u14 u15 u16 u17
  have p600821 : (¬f 4 → f 12 → f 32 → ¬f 48 → f 63 → ¬f 76 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p541968 (fun tmp => p600820 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u6 u9 u11 u12
  have p600822 : (¬f 4 → f 32 → ¬f 48 → f 63 → ¬f 76 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p17171 (fun tmp => p600821 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u4 u10
  have p600823 : (¬f 4 → f 32 → ¬f 48 → f 63 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → f 112 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p600822 u0 u1 u2 u3 (fun tmp => p561135 tmp u9) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p600824 : (¬f 4 → f 32 → ¬f 48 → f 63 → f 64 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → f 112 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p600823 u0 u1 u2 u3 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p7036 u4 u12 u13 tmp)
  have p600825 : (f 32 → ¬f 48 → f 63 → f 64 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → f 112 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p600824 (fun tmp => p589744 tmp u9 u11 u12) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p600826 : (f 32 → ¬f 48 → f 63 → f 64 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p599803 u9 (fun tmp => p600825 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11 u12)
  have p600827 : (f 32 → ¬f 48 → f 63 → f 64 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p597556 u9 (fun tmp => p600826 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11)
  have p600828 : (f 32 → ¬f 48 → f 63 → f 64 → f 79 → ¬f 88 → ¬f 93 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p600527 u5 u9 (fun tmp => p600827 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp) u11
  have p600829 : (f 32 → ¬f 48 → f 63 → f 64 → f 79 → ¬f 88 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p600828 u0 u1 u2 u3 u4 u5 (fun tmp => p4739 u4 tmp) u6 u7 u8 u9 u10
  have p600830 : (f 32 → f 63 → f 64 → f 79 → ¬f 88 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p600829 u0 (fun tmp => p4060 u0 tmp u1 u2) u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p600831 : (f 32 → f 64 → f 79 → ¬f 88 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p17324 (fun tmp => p600830 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8) u6 u8
  have p600832 : (f 32 → f 79 → ¬f 88 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p594101 (fun tmp => p600831 u0 tmp u1 u2 u3 u4 u5 u6 u7) u5
  have p600875 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → ¬f 24 → ¬f 30 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 56 → ¬f 60 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 97 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p600874 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p112364 u14 tmp u16 u17 u18 u21 u24) u15 u16 u17 u18 u19 u20 u22 u23 u24 u25
  have p600876 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → ¬f 24 → ¬f 30 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 56 → ¬f 60 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p600875 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u15 u16 u17 (fun tmp => p600832 u6 u14 u16 tmp u18 u19 u20 u26) u18 u19 u21 u22 u23 u24 u25 u27
  have p600877 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → ¬f 30 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 56 → ¬f 60 → f 64 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p600876 u0 u1 u2 u3 (fun tmp => p1840 tmp u5 u12 u18) u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p600878 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 56 → ¬f 60 → f 64 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p600877 u0 u1 u2 u3 (fun tmp => p1831 tmp u4 u11 u17) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have p600879 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p600878 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p4055 u4 tmp u10 u11) u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have p600880 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p600879 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p4058 u4 tmp u9 u10) u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
  have p600881 : (¬f 4 → f 12 → ¬f 15 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p600880 u0 u1 u2 (fun tmp => p878 u1 tmp u3) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
  have p600882 : (¬f 4 → f 12 → ¬f 15 → f 38 → ¬f 40 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p600810 (fun tmp => p600881 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23) u10 u12 u13 u14 u15 u19 u22
  have p600883 : (¬f 4 → f 12 → f 38 → ¬f 40 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → ¬f 109 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p600882 u0 u1 (fun tmp => p734 tmp u9) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
  have p600884 : (¬f 4 → f 12 → f 38 → ¬f 40 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p600883 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 (fun tmp => p4740 u9 tmp) u16 u17 u18 u19 u20 u21
  have p600885 : (¬f 4 → f 12 → f 38 → ¬f 40 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p600782 u3 (fun tmp => p600884 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20) u10 u11 u12 u13 u16 u19
  have p600886 : (¬f 4 → f 12 → ¬f 40 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p516612 (fun tmp => p600885 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19) u12 u14 u15 u17
  have p600887 : (¬f 4 → f 12 → ¬f 40 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p600886 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p5987 tmp u13 u14) u13 u14 u15 u16 u17 u18
  have p600888 : (¬f 4 → f 12 → ¬f 40 → f 42 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p600887 u0 u1 u2 u3 (fun tmp => p571774 tmp u11 u13 u14) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p600889 : (¬f 4 → f 12 → ¬f 40 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p187733 (fun tmp => p600888 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u10
  have p600890 : (¬f 4 → ¬f 40 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p17171 (fun tmp => p600889 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u4 u9
  have p600891 : (¬f 4 → ¬f 40 → f 63 → f 64 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p600890 u0 u1 u2 u3 (fun tmp => p561135 tmp u8) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p600892 : (¬f 4 → ¬f 40 → f 63 → f 64 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p600891 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun tmp => p7036 u3 u9 u11 tmp)
  have p600893 : (¬f 4 → ¬f 40 → f 63 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p594101 (fun tmp => p600892 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u7
  have p600894 : (¬f 40 → f 63 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p600893 (fun tmp => p589744 tmp u6 u7 u9) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p600895 : (¬f 40 → f 63 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p597556 u6 (fun tmp => p600894 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9 u10)
  have p600896 : (¬f 40 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p17324 (fun tmp => p600895 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9) u5 u9
  have p600897 : (¬f 40 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p600527 u2 u5 (fun tmp => p600896 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8) u8
  have p600898 : (¬f 40 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p600897 u0 (fun tmp => p4885 tmp u3 u5) u1 u2 u3 u4 u5 u6 u7
  have p600899 : (¬f 40 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p599803 u4 (fun tmp => p600898 u0 u1 u2 u3 u4 tmp u5 u6)
  have p601054 : (¬f 4 → ¬f 40 → f 56 → f 63 → f 64 → ¬f 66 → ¬f 67 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p601053 u0 (fun tmp => p4058 tmp u2 u3 u4) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p601055 : (¬f 4 → ¬f 40 → f 63 → f 64 → ¬f 66 → ¬f 67 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p17318 (fun tmp => p601054 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u10 u13
  have p601056 : (¬f 4 → ¬f 40 → f 63 → f 64 → ¬f 66 → ¬f 67 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 114 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p601055 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p600899 u1 u7 u8 u9 u10 tmp u15) u13 u14 u15
  have p601057 : (¬f 4 → ¬f 40 → f 63 → f 64 → ¬f 67 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 114 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p601056 u0 u1 u2 u3 (fun tmp => p4135 tmp u9) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p601058 : (¬f 4 → ¬f 40 → f 63 → f 64 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 114 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p601057 u0 u1 u2 u3 (fun tmp => p4145 tmp u8) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p601059 : (¬f 4 → ¬f 40 → f 63 → f 64 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p601058 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p6366 u8 tmp) u10 u11 u12
  have p601060 : (¬f 4 → ¬f 40 → f 63 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p594101 (fun tmp => p601059 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11) u7
  have p601061 : (¬f 40 → f 63 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601060 (fun tmp => p589744 tmp u6 u7 u8) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p601062 : (¬f 40 → f 63 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p597556 u6 (fun tmp => p601061 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8 u9)
  have p601063 : (¬f 40 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p17324 (fun tmp => p601062 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8) u5 u8
  have p601064 : (¬f 40 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p600527 u2 u5 (fun tmp => p601063 u0 u1 u2 u3 u4 u5 u6 tmp u7) u7
  have p601065 : (¬f 40 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p601064 u0 (fun tmp => p4885 tmp u3 u5) u1 u2 u3 u4 u5 u6
  have p601066 : (¬f 40 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p599803 u4 (fun tmp => p601065 u0 u1 u2 u3 u4 tmp u5)
  have p601077 : (f 63 → f 64 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601066 (fun tmp => p601076 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u10) u3 u4 u5 u6 u9
  have p601078 : (f 63 → f 64 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601077 u0 u1 u2 u3 u4 u5 u6 u7 u9 u10 (fun tmp => p7036 u1 u7 u8 tmp)
  have p601079 : (f 63 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p594101 (fun tmp => p601078 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9) u5
  have p601080 : (f 63 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p597556 u5 (fun tmp => p601079 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8)
  have p601081 : (¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p17324 (fun tmp => p601080 tmp u0 u1 u2 u3 u4 u5 u6 u7) u4 u7
  have p601082 : (¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p600527 u1 u4 (fun tmp => p601081 u0 u1 u2 u3 u4 u5 tmp u6) u6
  have p601083 : (¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p601082 (fun tmp => p4885 tmp u2 u4) u0 u1 u2 u3 u4 u5
  have p601084 : (¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p599803 u3 (fun tmp => p601083 u0 u1 u2 u3 tmp u4)
  have p601086 : (¬f 4 → f 12 → f 26 → ¬f 28 → f 36 → f 42 → ¬f 46 → f 48 → ¬f 76 → f 97 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p112236 u0 u1 u2 u3 u5 u7 u8 (fun tmp => p601085 u4 u6 u9 u10 u11 u12 tmp)
  have p601087 : (¬f 4 → f 12 → f 26 → ¬f 28 → f 36 → f 42 → f 48 → f 64 → ¬f 76 → f 97 → f 112 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p601086 u0 u1 u2 u3 u4 u5 (fun tmp => p2910 tmp u6 u7 u10) u6 u8 u9 u11 u12 u13
  have p601088 : (¬f 4 → f 12 → f 26 → ¬f 28 → f 36 → f 48 → f 64 → ¬f 76 → f 97 → f 112 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p187733 (fun tmp => p601087 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12) u8
  have p601089 : (¬f 4 → f 26 → ¬f 28 → f 36 → f 48 → f 64 → ¬f 76 → f 97 → f 112 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p17171 (fun tmp => p601088 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u6 u7
  have p601090 : (¬f 4 → f 26 → ¬f 28 → f 36 → f 48 → f 64 → f 97 → f 112 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601089 u0 u1 u2 u3 u4 u5 (fun tmp => p561135 tmp u6) u6 u7 u8 u9 u10
  have p601091 : (¬f 4 → f 26 → ¬f 28 → f 36 → f 48 → f 97 → f 112 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p594101 (fun tmp => p601090 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9) u5
  have p601092 : (f 26 → ¬f 28 → f 36 → f 48 → f 97 → f 112 → f 118 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p601091 (fun tmp => p589744 tmp u4 u5 u8) u0 u1 u2 u3 u4 u5 u6 u7 u9
  have p601093 : (f 26 → ¬f 28 → f 36 → f 48 → f 97 → f 118 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p599803 u4 (fun tmp => p601092 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8)
  have p601094 : (f 26 → ¬f 28 → f 36 → f 48 → f 97 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p597556 u4 (fun tmp => p601093 u0 u1 u2 u3 u4 u5 u6 tmp u7)
  have p601138 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 18 → f 20 → f 22 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 55 → ¬f 56 → ¬f 60 → ¬f 62 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 96 → f 97 → ¬f 104 → f 118 → f 119 → f 120 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 => p601137 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun tmp => p601094 u8 u10 u13 tmp u29 u31 u33 u34) u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u32 u35 u36
  have p601139 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 18 → f 20 → f 22 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → f 52 → ¬f 55 → ¬f 56 → ¬f 62 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 96 → f 97 → ¬f 104 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 => p601138 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u18 u19 (fun tmp => p3781 u17 tmp u22 u34) u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u35 u36 u37
  have p601140 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 18 → f 20 → f 22 → ¬f 24 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 55 → ¬f 56 → ¬f 62 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39 => p583766 u8 u12 (fun tmp => p601139 u0 u1 u2 u3 u4 u5 u6 u7 u9 u10 u11 u12 u13 u14 u15 u16 u17 tmp u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u29 u30 u31 u33 u34 u35 u36 u37 u38 u39) u18 u21 u28 u30 u32 u35 u36 u37
  have p601141 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 22 → ¬f 24 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 55 → ¬f 56 → ¬f 62 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 => p601140 u0 u1 u2 u3 u4 (fun tmp => p985 tmp u5 u6 u8) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38
  have p601142 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 22 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 55 → ¬f 56 → ¬f 62 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 => p601141 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p1343 u5 u6 tmp) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37
  have p601143 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 22 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 55 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 86 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 => p601142 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 (fun tmp => p600163 u9 u17 tmp u23 u24 u26 u27 u28) u18 u19 u20 u21 u22 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37
  have p601144 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 55 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 86 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 => p17240 (fun tmp => p601143 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36) u22 u27
  have p601145 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 86 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 => p601144 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p142163 tmp u16 u26 u30 u31) u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35
  have p601146 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 86 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 => p188348 (fun tmp => p601145 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u29 u30 u31 u32 u33 u34 u35) u25 u27 u28 u32
  have p601147 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 118 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 => p601146 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 (fun tmp => p334355 u14 tmp u20 u26 u27 u30 u32) u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34
  have p601148 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 119 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 => p506109 u14 u20 u26 u27 (fun tmp => p601147 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 tmp u28 u29 u30 u31 u32 u33) u29 u31
  have p601149 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => p112421 u14 u20 u23 u26 u27 (fun tmp => p601148 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 tmp u28 u29 u30 u31 u32) u28
  have p601150 : (¬f 4 → ¬f 5 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => p601149 u0 u1 (fun tmp => p17139 tmp u23) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
  have p601151 : (¬f 4 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => p601150 u0 (fun tmp => p17074 tmp u22) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
  have p601152 : (¬f 4 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => p601151 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p4135 tmp u21) u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29
  have p601153 : (¬f 4 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p601152 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p5659 tmp u20) u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
  have p601154 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p601153 u0 u1 (fun tmp => p17195 tmp u19) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p601155 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p187733 (fun tmp => p601154 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26) u18
  have p601156 : (¬f 4 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p17171 (fun tmp => p601155 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25) u11 u17
  have p601157 : (¬f 4 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p601156 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p561135 tmp u16) u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
  have p601158 : (¬f 4 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → f 63 → f 64 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p601157 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 (fun tmp => p7036 u10 u18 u21 tmp)
  have p601159 : (¬f 4 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → f 63 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p594101 (fun tmp => p601158 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22) u15
  have p601160 : (f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → f 63 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p601159 (fun tmp => p589744 tmp u14 u16 u19) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p601161 : (f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p17324 (fun tmp => p601160 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20) u13 u20
  have p601162 : (f 20 → f 26 → f 27 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p601161 u0 u1 u2 (fun tmp => p5439 tmp u10 u11 u17) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p601163 : (f 20 → f 27 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 84 → ¬f 88 → ¬f 90 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p17269 (fun tmp => p601162 u0 tmp u1 u2 u3 u4 u5 u6 u7 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19) u8 u12
  have p601164 : (f 20 → f 27 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p601163 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p5426 tmp u9 u10 u16) u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p601165 : (f 20 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p17282 (fun tmp => p601164 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u7 u10
  have p601166 : (f 20 → ¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 84 → ¬f 88 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p601165 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p5416 tmp u7 u8 u14) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p601167 : (¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 84 → ¬f 88 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p17224 (fun tmp => p601166 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u4 u8
  have p601168 : (¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 88 → f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p601167 u0 u1 u2 u3 (fun tmp => p5435 tmp u5 u6 u12) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p601169 : (¬f 32 → f 38 → ¬f 44 → ¬f 56 → ¬f 88 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p601084 u4 (fun tmp => p601168 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13) u5 u6 u13
  have p601170 : (¬f 32 → f 38 → ¬f 56 → ¬f 88 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p601169 u0 u1 (fun tmp => p571774 tmp u5 u9 u10) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p601171 : (¬f 32 → f 38 → ¬f 56 → ¬f 88 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p597556 u5 (fun tmp => p601170 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10 u11)
  have p601172 : (¬f 32 → f 38 → ¬f 56 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601171 u0 u1 u2 u3 u4 u5 (fun tmp => p5987 tmp u6 u8) u6 u7 u8 u9 u10
  have p601173 : (¬f 32 → ¬f 56 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p516612 (fun tmp => p601172 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9) u4 u5 u7 u8
  have p601174 : (¬f 32 → ¬f 56 → ¬f 88 → f 96 → f 97 → ¬f 116 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p599803 u4 (fun tmp => p601173 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8)
  have p601175 : (¬f 32 → ¬f 56 → ¬f 88 → f 96 → f 97 → ¬f 116 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p600527 u2 u4 (fun tmp => p601174 u0 u1 u2 u3 u4 u5 u6 tmp u7) u7
  have p601176 : (f 12 → f 26 → f 27 → f 42 → ¬f 75 → ¬f 76 → f 97 → f 112 → ¬f 123 → f 164 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p573218 (fun tmp => p568152 u0 u1 u2 u3 tmp u5 u9) u4 u6 u7 u8
  have p601177 : (¬f 4 → f 12 → f 26 → f 27 → f 38 → f 42 → ¬f 44 → ¬f 52 → ¬f 75 → ¬f 76 → f 97 → ¬f 100 → f 112 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p572260 u0 u4 u6 u7 u10 u11 (fun tmp => p601176 u1 u2 u3 u5 u8 u9 u10 u12 u13 tmp)
  have p601178 : (¬f 4 → f 12 → f 26 → f 27 → f 38 → f 42 → ¬f 44 → ¬f 52 → ¬f 75 → ¬f 76 → f 92 → f 97 → ¬f 100 → f 112 → f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p601177 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u11 u12 u13 (fun tmp => p6848 u10 u14 tmp u15)
  have p601179 : (¬f 4 → f 12 → f 26 → f 27 → f 38 → f 42 → ¬f 44 → ¬f 52 → ¬f 75 → ¬f 76 → f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p601178 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p6516 tmp u13 u14 u15) u12 u13 u15
  have p601180 : (¬f 4 → f 12 → f 26 → f 27 → f 38 → f 42 → ¬f 44 → ¬f 75 → ¬f 76 → f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p601179 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p514876 tmp u10 u12) u7 u8 u9 u10 u11 u12 u13 u14
  have p601181 : (¬f 4 → f 12 → f 26 → f 27 → f 38 → ¬f 44 → ¬f 75 → ¬f 76 → f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p187733 (fun tmp => p601180 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13) u9
  have p601182 : (¬f 4 → f 26 → f 27 → f 38 → ¬f 44 → ¬f 75 → ¬f 76 → f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p17171 (fun tmp => p601181 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u6 u8
  have p601183 : (¬f 4 → f 26 → f 27 → f 38 → ¬f 44 → ¬f 75 → f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p601182 u0 u1 u2 u3 u4 u5 (fun tmp => p561135 tmp u7) u6 u7 u8 u9 u10 u11
  have p601184 : (f 26 → f 27 → f 38 → ¬f 44 → ¬f 75 → f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601183 (fun tmp => p589744 tmp u6 u7 u10) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p601185 : (f 26 → f 27 → f 38 → ¬f 44 → ¬f 75 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p599803 u6 (fun tmp => p601184 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9)
  have p601186 : (f 26 → f 27 → f 38 → ¬f 75 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p601185 u0 u1 u2 (fun tmp => p571774 tmp u5 u7 u8) u3 u4 u5 u6 u7 u8
  have p601187 : (f 26 → f 27 → f 38 → ¬f 75 → f 92 → f 97 → f 116 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p597556 u5 (fun tmp => p601186 u0 u1 u2 u3 u4 u5 u6 u7 tmp)
  have p601188 : (¬f 24 → ¬f 32 → ¬f 52 → f 56 → f 63 → f 64 → f 92 → f 97 → f 112 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p583766 u0 u1 u2 (fun tmp => p3472 tmp u3 u5 u9) u4 u6 u7 u8 u9 u10 u11
  have p601189 : (¬f 32 → ¬f 52 → f 56 → f 63 → f 64 → f 92 → f 97 → f 112 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601188 (fun tmp => p3494 tmp u2 u4 u8) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p601190 : (f 20 → ¬f 32 → f 36 → f 56 → f 63 → f 64 → f 92 → f 97 → f 112 → f 120 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p601189 u1 (fun tmp => p3202 u0 u2 tmp u3) u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p601191 : (f 20 → ¬f 32 → f 36 → f 63 → f 64 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p601175 u1 (fun tmp => p601190 u0 u1 u2 tmp u3 u4 u6 u8 u9 u11 u12 u13) u5 u7 u8 u10 u11 u14
  have p601192 : (f 20 → ¬f 32 → f 63 → f 64 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p188348 (fun tmp => p601191 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u7 u8 u9 u11
  have p601193 : (f 20 → ¬f 32 → f 63 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p594101 (fun tmp => p601192 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u6
  have p601194 : (f 20 → ¬f 32 → f 63 → ¬f 88 → f 92 → f 96 → f 97 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p599803 u6 (fun tmp => p601193 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9 u10 u11)
  have p601195 : (f 20 → ¬f 32 → ¬f 88 → f 92 → f 96 → f 97 → ¬f 116 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p17324 (fun tmp => p601194 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10) u5 u10
  have p601196 : (f 20 → ¬f 32 → ¬f 88 → f 92 → f 96 → f 97 → ¬f 116 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p600527 u2 u5 (fun tmp => p601195 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9) u9
  have p601197 : (¬f 32 → ¬f 84 → ¬f 88 → f 92 → f 96 → f 97 → ¬f 116 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p17224 (fun tmp => p601196 tmp u0 u2 u3 u4 u5 u6 u7 u8 u9) u1 u5
  have p601198 : (¬f 32 → ¬f 88 → f 92 → f 96 → f 97 → ¬f 116 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p601197 u0 (fun tmp => p5435 tmp u2 u3 u7) u1 u2 u3 u4 u5 u6 u7 u8
  have p601199 : (¬f 32 → ¬f 88 → f 96 → f 97 → ¬f 116 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p601084 u1 (fun tmp => p601198 u0 u1 tmp u2 u3 u4 u5 u6 u7) u2 u3 u7
  have p601200 : (¬f 32 → ¬f 88 → f 96 → f 97 → ¬f 116 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p597556 u3 (fun tmp => p601199 u0 u1 u2 u3 u4 u5 tmp u6)
  have p601202 : (f 12 → f 20 → f 26 → f 27 → f 42 → ¬f 44 → f 75 → ¬f 76 → f 164 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p601201 (fun tmp => p589 tmp u0 u3 u6) u0 u1 u2 u4 u5 u7 u8
  have p601203 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → f 38 → f 42 → ¬f 44 → ¬f 52 → f 75 → ¬f 76 → f 97 → ¬f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p572260 u0 u5 u7 u8 u11 u12 (fun tmp => p601202 u1 u2 u3 u4 u6 u7 u9 u10 tmp)
  have p601204 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → f 38 → f 42 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → ¬f 100 → f 116 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p601187 u3 u4 u5 (fun tmp => p601203 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9 u11 u12) u10 u11 u13 u14
  have p601205 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → f 38 → f 42 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p601204 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p6516 tmp u12 u13 u14) u12 u13
  have p601206 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → f 38 → f 42 → ¬f 44 → ¬f 76 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p601205 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p514876 tmp u10 u11) u8 u9 u10 u11 u12 u13
  have p601207 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → f 38 → ¬f 44 → ¬f 76 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p187733 (fun tmp => p601206 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12) u9
  have p601208 : (¬f 4 → f 20 → f 26 → f 27 → f 38 → ¬f 44 → ¬f 76 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p17171 (fun tmp => p601207 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u6 u8
  have p601209 : (¬f 4 → f 20 → f 26 → f 27 → f 38 → ¬f 44 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601208 u0 u1 u2 u3 u4 u5 (fun tmp => p561135 tmp u7) u6 u7 u8 u9 u10
  have p601210 : (f 20 → f 26 → f 27 → f 38 → ¬f 44 → f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601209 (fun tmp => p589744 tmp u6 u7 u10) u0 u1 u2 u3 u4 u5 u6 u8 u9 u10
  have p601211 : (f 20 → f 26 → f 27 → f 38 → ¬f 44 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p599803 u6 (fun tmp => p601210 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9)
  have p601212 : (f 20 → f 26 → f 27 → f 38 → f 92 → f 97 → f 116 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p601211 u0 u1 u2 u3 (fun tmp => p571774 tmp u5 u7 u8) u4 u5 u6 u7 u8
  have p601213 : (f 20 → f 26 → f 27 → f 38 → f 92 → f 97 → f 116 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p597556 u5 (fun tmp => p601212 u0 u1 u2 u3 u4 u5 u6 u7 tmp)
  have p601214 : (¬f 4 → f 12 → ¬f 16 → f 20 → f 22 → ¬f 24 → f 26 → ¬f 28 → ¬f 30 → f 38 → f 42 → ¬f 44 → ¬f 54 → ¬f 76 → ¬f 86 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p95432 u0 (fun tmp => p321 tmp u4 u9) u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14
  have p601215 : (¬f 4 → f 12 → ¬f 16 → f 20 → ¬f 24 → f 26 → ¬f 28 → ¬f 30 → f 38 → f 42 → ¬f 44 → ¬f 54 → ¬f 76 → ¬f 86 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p17240 (fun tmp => p601214 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u13 u14
  have p601216 : (¬f 4 → f 12 → ¬f 16 → f 20 → ¬f 24 → f 26 → ¬f 28 → ¬f 30 → f 38 → f 42 → ¬f 44 → ¬f 76 → ¬f 86 → f 97 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p601215 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p6600 tmp u14 u15 u16) u11 u12 u13
  have p601217 : (¬f 4 → f 12 → ¬f 16 → f 20 → ¬f 24 → f 26 → ¬f 28 → ¬f 30 → f 38 → f 42 → ¬f 44 → ¬f 56 → ¬f 76 → ¬f 88 → f 97 → f 112 → ¬f 116 → f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p601216 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u12 (fun tmp => p334355 u11 tmp u13 u15 u16 u18 u19) u14 u17 u18 u19
  have p601218 : (¬f 4 → f 12 → ¬f 16 → f 20 → ¬f 24 → f 26 → ¬f 28 → ¬f 30 → f 38 → f 42 → ¬f 44 → ¬f 56 → ¬f 76 → ¬f 88 → f 97 → f 112 → ¬f 116 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p506109 u11 u13 u15 u16 (fun tmp => p601217 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 tmp u17 u18) u17 u18
  have p601219 : (¬f 4 → f 12 → ¬f 16 → f 20 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p601218 u0 u1 u2 u3 (fun tmp => p1840 tmp u7 u12 u15) u4 u5 u6 u8 u9 u10 u11 u13 u14 u16 u17 u18 u19 u20
  have p601220 : (¬f 4 → f 12 → ¬f 16 → f 20 → f 26 → ¬f 28 → f 32 → f 38 → f 42 → ¬f 44 → ¬f 56 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p601219 u0 u1 u2 u3 u4 u5 (fun tmp => p1831 tmp u6 u11 u14) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p601221 : (¬f 4 → f 12 → ¬f 16 → f 20 → f 26 → ¬f 28 → f 32 → f 38 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p601220 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p4058 u6 tmp u10 u11) u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p601222 : (¬f 4 → f 12 → f 20 → f 26 → ¬f 28 → f 32 → f 38 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p601221 u0 u1 (fun tmp => p878 u1 tmp u5) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p601223 : (¬f 4 → f 12 → f 20 → f 26 → ¬f 28 → f 38 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p601200 (fun tmp => p601222 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u11 u12 u13 u15 u16 u18
  have p601224 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → f 38 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p601223 u0 u1 u2 u3 u5 u6 u7 u8 u9 u10 u11 u12 u14 u15 u16 (fun tmp => p601213 u2 u3 u4 u6 u13 u15 tmp u17) u17 u18 u19
  have p601225 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → f 42 → ¬f 44 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p516612 (fun tmp => p601224 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18) u14 u15 u16 u17
  have p601226 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → f 42 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p601225 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p571774 tmp u13 u15 u16) u7 u8 u9 u10 u11 u12 u13 u14 u15 u17 u18
  have p601227 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p187733 (fun tmp => p601226 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u12
  have p601228 : (¬f 4 → f 20 → f 26 → f 27 → ¬f 28 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p17171 (fun tmp => p601227 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u7 u11
  have p601229 : (¬f 4 → f 20 → f 26 → f 27 → ¬f 28 → f 63 → f 64 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p601228 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p561135 tmp u10) u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p601230 : (¬f 4 → f 20 → f 26 → f 27 → ¬f 28 → f 63 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p594101 (fun tmp => p601229 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14) u9
  have p601231 : (f 20 → f 26 → f 27 → ¬f 28 → f 63 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p601230 (fun tmp => p589744 tmp u8 u9 u11) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p601232 : (f 20 → f 26 → f 27 → ¬f 28 → f 63 → ¬f 88 → f 92 → f 96 → f 97 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p599803 u8 (fun tmp => p601231 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9 u10 u11 u12)
  have p601233 : (f 20 → f 26 → f 27 → ¬f 28 → ¬f 88 → f 92 → f 96 → f 97 → f 120 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p17324 (fun tmp => p601232 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11) u7 u11
  have p601234 : (f 20 → f 26 → f 27 → ¬f 28 → ¬f 88 → f 92 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p600527 u4 u7 (fun tmp => p601233 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10) u10
  have p601235 : (f 20 → f 26 → f 27 → ¬f 88 → f 92 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p601234 u0 u1 u2 (fun tmp => p5439 tmp u4 u5 u8) u3 u4 u5 u6 u7 u8 u9
  have p601236 : (f 20 → f 27 → ¬f 88 → ¬f 90 → f 92 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p17269 (fun tmp => p601235 u0 tmp u1 u2 u4 u5 u6 u7 u8 u9) u3 u6
  have p601237 : (f 20 → f 27 → ¬f 88 → f 92 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p601236 u0 u1 u2 (fun tmp => p5426 tmp u3 u4 u7) u3 u4 u5 u6 u7 u8
  have p601238 : (f 20 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p17282 (fun tmp => p601237 u0 tmp u1 u3 u4 u5 u6 u7 u8) u2 u5
  have p601239 : (f 20 → ¬f 88 → f 92 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p601238 u0 u1 (fun tmp => p5416 tmp u2 u3 u6) u2 u3 u4 u5 u6 u7
  have p601240 : (¬f 84 → ¬f 88 → f 92 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p17224 (fun tmp => p601239 tmp u1 u2 u3 u4 u5 u6 u7) u0 u4
  have p601241 : (¬f 88 → f 92 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p601240 (fun tmp => p5435 tmp u1 u2 u5) u0 u1 u2 u3 u4 u5 u6
  have p601242 : (¬f 88 → f 96 → f 97 → f 120 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p601084 u0 (fun tmp => p601241 u0 tmp u1 u2 u3 u4 u5) u1 u2 u5
  have p601243 : (¬f 88 → f 96 → f 97 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p597556 u2 (fun tmp => p601242 u0 u1 u2 u3 tmp u4)
  have p601411 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → f 56 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → ¬f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p601410 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p4057 tmp u7 u8 u9) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
  have p601412 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → f 56 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → ¬f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p601411 u0 u1 u2 u3 u4 u5 (fun tmp => p4058 tmp u6 u7 u8) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
  have p601413 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → ¬f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p17318 (fun tmp => p601412 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23) u15 u19
  have p601414 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p601413 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 (fun tmp => p601243 u11 u14 u15 tmp u21) u19 u20 u21 u22
  have p601415 : (¬f 4 → f 12 → f 26 → f 27 → ¬f 28 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p17224 (fun tmp => p601414 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21) u9 u14
  have p601416 : (¬f 4 → f 12 → f 26 → ¬f 28 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p17282 (fun tmp => p601415 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20) u10 u13
  have p601417 : (¬f 4 → f 12 → ¬f 28 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 90 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p17269 (fun tmp => p601416 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20) u9 u13
  have p601418 : (¬f 4 → f 12 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 90 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p601417 u0 u1 (fun tmp => p5439 tmp u10 u11 u16) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p601419 : (¬f 4 → f 12 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p601418 u0 u1 u2 u3 u4 u5 (fun tmp => p5435 tmp u9 u10 u15) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p601420 : (¬f 4 → f 12 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p601419 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p5416 tmp u8 u9 u14) u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p601421 : (¬f 4 → f 12 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p601420 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p5426 tmp u7 u8 u13) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p601422 : (¬f 4 → f 12 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p601084 u6 (fun tmp => p601421 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9 u10 u11 u12 u13 u14 u15) u7 u8 u14
  have p601423 : (¬f 4 → f 12 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p601422 u0 u1 u2 u3 u4 (fun tmp => p4885 tmp u6 u8) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p601424 : (¬f 4 → f 12 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 114 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p601423 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p6376 u7 tmp) u10 u11 u12 u13
  have p601425 : (¬f 4 → f 12 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p601424 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p6366 u7 tmp) u9 u10 u11 u12
  have p601426 : (¬f 4 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p17171 (fun tmp => p601425 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u3 u6
  have p601427 : (¬f 4 → f 63 → f 64 → ¬f 88 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p601426 u0 u1 u2 (fun tmp => p561135 tmp u5) u3 u4 u5 u6 u7 u8 u9 u10
  have p601428 : (¬f 4 → f 63 → f 64 → ¬f 88 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p601427 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p7036 u2 u6 u7 tmp)
  have p601429 : (¬f 4 → f 63 → ¬f 88 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p594101 (fun tmp => p601428 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8) u4
  have p601430 : (f 63 → ¬f 88 → f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p601429 (fun tmp => p589744 tmp u3 u4 u5) u0 u1 u2 u3 u4 u5 u6 u7
  have p601431 : (f 63 → ¬f 88 → f 96 → f 97 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p599803 u3 (fun tmp => p601430 u0 u1 u2 u3 tmp u4 u5 u6)
  have p601432 : (f 63 → ¬f 88 → f 96 → f 97 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p597556 u3 (fun tmp => p601431 u0 u1 u2 u3 tmp u4 u5)
  have p601433 : (¬f 88 → f 96 → f 97 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p17324 (fun tmp => p601432 tmp u0 u1 u2 u3 u4) u2 u4
  have p601434 : (¬f 88 → f 96 → f 97 → ¬f 127 → False) := fun u0 u1 u2 u3 => p600527 u0 u2 (fun tmp => p601433 u0 u1 u2 tmp u3) u3
  have p602045 : (¬f 4 → f 12 → ¬f 16 → f 32 → f 42 → f 63 → f 64 → ¬f 76 → ¬f 88 → ¬f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602044 u0 u1 u2 u3 u4 (fun tmp => p4058 u3 tmp u5 u6) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602046 : (¬f 4 → f 12 → f 32 → f 42 → f 63 → f 64 → ¬f 76 → ¬f 88 → ¬f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602045 u0 u1 (fun tmp => p878 u1 tmp u2) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p602047 : (¬f 4 → f 12 → f 42 → f 63 → f 64 → ¬f 76 → ¬f 88 → ¬f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p17294 (fun tmp => p602046 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u7 u8
  have p602048 : (¬f 4 → f 12 → f 42 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p602047 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p601434 u6 tmp u7 u11) u7 u8 u9 u10 u11
  have p602049 : (¬f 4 → f 12 → f 42 → f 63 → f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p600527 u6 u7 (fun tmp => p602048 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10) u10
  have p602050 : (¬f 4 → f 12 → f 42 → f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p17324 (fun tmp => p602049 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9) u6 u9
  have p602051 : (¬f 4 → f 12 → f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p187733 (fun tmp => p602050 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8) u5
  have p602052 : (¬f 4 → f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p17171 (fun tmp => p602051 u0 tmp u1 u2 u3 u4 u5 u6 u7) u2 u4
  have p602053 : (¬f 4 → f 64 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p602052 u0 u1 (fun tmp => p561135 tmp u3) u2 u3 u4 u5 u6
  have p602054 : (¬f 4 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p594101 (fun tmp => p602053 u0 tmp u1 u2 u3 u4 u5) u2
  have p602055 : (¬f 88 → f 97 → f 112 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p602054 (fun tmp => p589744 tmp u1 u2 u3) u0 u1 u2 u3 u4
  have p602056 : (¬f 88 → f 97 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 => p599803 u1 (fun tmp => p602055 u0 u1 tmp u2 u3)
  have p602057 : (¬f 88 → f 97 → ¬f 127 → False) := fun u0 u1 u2 => p597556 u1 (fun tmp => p602056 u0 u1 tmp u2)
  have p602105 : (¬f 4 → ¬f 32 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p344307 u1 u10 u12 (fun tmp => p602104 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 tmp u13 u14 u15 u16 u17 u18 u19 u20 u21 u22) u13 u16 u19
  have p602106 : (¬f 4 → ¬f 32 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 73 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p602105 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p17076 tmp u13) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p602107 : (¬f 4 → ¬f 32 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602106 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p17141 tmp u12) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have p602108 : (¬f 4 → ¬f 32 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p602107 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 (fun tmp => p7036 u6 u14 u17 tmp)
  have p602109 : (¬f 4 → ¬f 32 → ¬f 40 → f 42 → ¬f 44 → f 62 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p594101 (fun tmp => p602108 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18) u11
  have p602110 : (¬f 32 → ¬f 40 → f 42 → ¬f 44 → f 62 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p602109 (fun tmp => p589744 tmp u10 u12 u15) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p602111 : (f 12 → ¬f 32 → ¬f 40 → f 42 → f 43 → f 62 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602110 u1 u2 u3 (fun tmp => p2619 u0 u3 u4 tmp) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p602112 : (f 12 → ¬f 32 → ¬f 40 → f 42 → f 62 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p195265 (fun tmp => p602111 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u10 u12 u15 u17
  have p602113 : (f 12 → ¬f 32 → ¬f 40 → f 62 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p187733 (fun tmp => p602112 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u9
  have p602114 : (¬f 32 → ¬f 40 → f 62 → ¬f 76 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p17171 (fun tmp => p602113 tmp u0 u1 u2 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u3 u9
  have p602115 : (¬f 32 → ¬f 40 → f 62 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602114 u0 u1 u2 (fun tmp => p561135 tmp u8) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p602116 : (¬f 32 → ¬f 40 → f 62 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602115 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p5987 tmp u9 u11) u9 u10 u11 u12 u13 u14
  have p602117 : (¬f 32 → ¬f 40 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p17322 (fun tmp => p602116 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u7 u12
  have p602118 : (¬f 32 → f 36 → f 39 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602117 u0 (fun tmp => p2350 u1 u2 tmp) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602119 : (¬f 32 → f 39 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p188348 (fun tmp => p602118 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u7 u8 u9 u11
  have p602120 : (¬f 32 → f 39 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p597556 u7 (fun tmp => p602119 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11 u12)
  have p602121 : (¬f 32 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p183672 (fun tmp => p602120 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u6 u7 u9 u11
  have p602122 : (¬f 32 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p602057 u2 u6 (fun tmp => p602121 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp)
  have p602123 : (¬f 32 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p602122 u0 (fun tmp => p4885 tmp u4 u6) u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p602124 : (¬f 32 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p599803 u5 (fun tmp => p602123 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8)
  have p602210 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 32 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 48 → f 62 → ¬f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => p602209 u0 u1 u2 u3 u4 (fun tmp => p1837 tmp u5 u17 u23) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
  have p602211 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 32 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => p602210 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun tmp => p4070 u5 tmp u14 u16) u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
  have p602212 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 32 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => p602211 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p4051 u5 u14 tmp u15) u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29
  have p602213 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => p602124 (fun tmp => p602212 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u28 u29) u17 u18 u19 u20 u21 u24 u25 u27
  have p602214 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p602213 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 (fun tmp => p4885 tmp u19 u22) u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
  have p602215 : (¬f 4 → ¬f 5 → f 12 → ¬f 17 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p602214 u0 u1 (fun tmp => p17139 tmp u19) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p602216 : (¬f 4 → f 12 → ¬f 17 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p602215 u0 (fun tmp => p17074 tmp u18) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have p602217 : (¬f 4 → f 12 → ¬f 17 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p602216 u0 u1 u2 (fun tmp => p5659 tmp u17) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
  have p602218 : (¬f 4 → f 12 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p602217 u0 u1 (fun tmp => p17195 tmp u16) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
  have p602219 : (¬f 4 → f 12 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p602218 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 (fun tmp => p7036 u10 u18 u21 tmp)
  have p602220 : (¬f 4 → f 12 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p594101 (fun tmp => p602219 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22) u15
  have p602221 : (f 12 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p602220 (fun tmp => p589744 tmp u14 u16 u19) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p602222 : (f 12 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602221 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p2619 u0 u5 u6 tmp) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have p602223 : (f 12 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p187733 (fun tmp => p602222 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19) u12
  have p602224 : (¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p17171 (fun tmp => p602223 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18) u6 u11
  have p602225 : (¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → f 62 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p602224 u0 u1 u2 u3 u4 u5 (fun tmp => p561135 tmp u10) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p602226 : (¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → f 62 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602225 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p5987 tmp u11 u13) u11 u12 u13 u14 u15 u16
  have p602227 : (¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p17322 (fun tmp => p602226 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u9 u14
  have p602228 : (¬f 35 → f 36 → f 39 → f 43 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602227 u0 u1 u2 (fun tmp => p2350 u1 u2 tmp) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602229 : (f 36 → f 39 → f 43 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602228 (fun tmp => p2011 tmp u0 u1 u2) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p602230 : (f 39 → f 43 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p188348 (fun tmp => p602229 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u6 u7 u8 u10
  have p602231 : (f 39 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p195265 (fun tmp => p602230 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u5 u6 u9 u11
  have p602232 : (f 39 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p597556 u5 (fun tmp => p602231 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9 u10)
  have p602233 : (¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p183672 (fun tmp => p602232 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9) u4 u5 u7 u9
  have p602234 : (¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p599803 u4 (fun tmp => p602233 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8)
  have p602235 : (¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p602057 u0 u4 (fun tmp => p602234 u0 u1 u2 u3 u4 u5 u6 u7 tmp)
  have p602550 : (f 23 → f 32 → f 62 → f 64 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602549 u0 (fun tmp => p1336 u0 tmp u1) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602551 : (f 32 → f 62 → f 64 → ¬f 87 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p17255 (fun tmp => p602550 tmp u0 u1 u2 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u3 u9
  have p602552 : (f 32 → ¬f 56 → f 62 → f 64 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602551 u0 u2 u3 (fun tmp => p125052 u1 tmp u4 u10 u11 u12 u14) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602553 : (f 32 → f 62 → f 64 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602552 u0 (fun tmp => p4068 u0 tmp u1 u2) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p602554 : (f 32 → f 64 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p17322 (fun tmp => p602553 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u7 u11
  have p602555 : (f 32 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p594101 (fun tmp => p602554 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u6
  have p602556 : (f 32 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p602057 u1 u6 (fun tmp => p602555 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp)
  have p602557 : (f 32 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p599803 u6 (fun tmp => p602556 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9)
  have p602558 : (¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p17294 (fun tmp => p602557 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8) u4 u5
  have p602559 : (¬f 88 → f 90 → f 91 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p602558 u0 u1 u2 u3 (fun tmp => p602235 u0 u1 u3 tmp u4 u5 u6 u7) u4 u5 u6 u7
  have p602561 : (¬f 4 → f 12 → ¬f 16 → f 23 → ¬f 24 → f 27 → f 32 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 96 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p354298 u1 u2 u3 u4 u5 u6 u9 u11 (fun tmp => p602560 u0 u1 u5 u6 u7 u8 u10 tmp)
  have p602562 : (¬f 4 → f 12 → ¬f 16 → f 23 → ¬f 24 → f 32 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 91 → ¬f 96 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p17282 (fun tmp => p602561 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u11) u10 u12
  have p602563 : (¬f 4 → f 12 → ¬f 16 → f 23 → ¬f 24 → f 32 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → ¬f 96 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p602562 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p602559 u10 u11 tmp u12 u14 u15 u16 u17) u13 u14
  have p602564 : (¬f 4 → f 12 → ¬f 16 → f 23 → f 32 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → ¬f 96 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602563 u0 u1 u2 u3 (fun tmp => p1336 u3 tmp u4) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p602565 : (¬f 4 → f 12 → ¬f 16 → f 32 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 87 → ¬f 88 → f 90 → ¬f 92 → ¬f 96 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p17255 (fun tmp => p602564 u0 u1 u2 tmp u3 u4 u5 u6 u7 u9 u10 u11 u12 u13 u14 u15 u16) u8 u13
  have p602566 : (¬f 4 → f 12 → ¬f 16 → f 32 → f 43 → ¬f 44 → ¬f 56 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602565 u0 u1 u2 u3 u4 u5 u7 u8 (fun tmp => p125052 u6 tmp u9 u14 u15 u16 u18) u9 u10 u11 u12 u13 u15 u16 u17
  have p602567 : (¬f 4 → f 12 → ¬f 16 → f 32 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602566 u0 u1 u2 u3 u4 u5 (fun tmp => p4068 u3 tmp u6 u7) u6 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p602568 : (¬f 4 → f 12 → f 32 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p602567 u0 u1 (fun tmp => p878 u1 tmp u2) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p602569 : (¬f 4 → f 12 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p17294 (fun tmp => p602568 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u10 u11
  have p602570 : (¬f 4 → f 12 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602569 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p602235 u7 u8 u9 tmp u10 u12 u13 u14) u10 u11 u12 u13 u14 u15
  have p602571 : (¬f 4 → f 12 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p594101 (fun tmp => p602570 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u9
  have p602572 : (f 12 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602571 (fun tmp => p589744 tmp u8 u9 u12) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14
  have p602573 : (f 12 → f 42 → f 43 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602572 u0 u2 (fun tmp => p2619 u0 u1 u2 tmp) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602574 : (f 12 → f 42 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p195265 (fun tmp => p602573 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u7 u8 u11 u13
  have p602575 : (f 12 → f 42 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p602057 u4 u7 (fun tmp => p602574 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 tmp)
  have p602576 : (f 12 → f 42 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p599803 u7 (fun tmp => p602575 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8 u9 u10 u11)
  have p602577 : (f 12 → f 42 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p597556 u7 (fun tmp => p602576 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10)
  have p602578 : (f 12 → f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p187733 (fun tmp => p602577 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8 u9) u6
  have p602579 : (f 62 → ¬f 76 → ¬f 88 → f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p17171 (fun tmp => p602578 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8) u1 u5
  have p602580 : (f 62 → ¬f 88 → f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p602579 u0 (fun tmp => p561135 tmp u4) u1 u2 u3 u4 u5 u6 u7
  have p602581 : (¬f 88 → f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p17322 (fun tmp => p602580 tmp u0 u1 u2 u3 u4 u5 u6) u3 u6
  have p602599 : (¬f 4 → f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p602598 u0 u1 u2 (fun tmp => p133197 u2 tmp u11 u13 u16 u18 u19 u26) u3 u4 u5 u6 u7 u8 u9 u10 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have p602600 : (¬f 4 → f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p602599 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p4885 tmp u17 u20) u13 u14 u15 u16 u17 u18 u19 u21 u22 u23 u24 u25 u26
  have p602601 : (¬f 4 → f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p344307 u3 u13 u15 (fun tmp => p602600 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 tmp u16 u17 u18 u19 u20 u21 u22 u23 u24 u25) u16 u19 u22
  have p602602 : (¬f 4 → f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p17294 u3 (fun tmp => p602601 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 tmp u16 u17 u18 u19 u20 u21 u22 u23 u24) u16
  have p602603 : (¬f 4 → f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p602602 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 (fun tmp => p7036 u12 u19 u22 tmp)
  have p602604 : (¬f 4 → f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p594101 (fun tmp => p602603 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 tmp u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23) u16
  have p602605 : (f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p602604 (fun tmp => p589744 tmp u15 u17 u20) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
  have p602606 : (f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p602605 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p2619 u0 u7 u8 tmp) u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p602607 : (f 12 → f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p187733 (fun tmp => p602606 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20) u13
  have p602608 : (f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p17171 (fun tmp => p602607 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19) u8 u12
  have p602609 : (f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → f 62 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602608 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p561135 tmp u11) u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p602610 : (f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → f 62 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p602609 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p5987 tmp u12 u14) u12 u13 u14 u15 u16 u17
  have p602611 : (f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p17322 (fun tmp => p602610 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u10 u15
  have p602612 : (f 26 → ¬f 32 → ¬f 35 → f 36 → f 39 → f 43 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602611 u0 u1 u2 u3 u4 (fun tmp => p2350 u3 u4 tmp) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p602613 : (f 26 → ¬f 32 → f 36 → f 39 → f 43 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602612 u0 u1 (fun tmp => p2011 tmp u2 u3 u4) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602614 : (f 26 → ¬f 32 → f 39 → f 43 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p188348 (fun tmp => p602613 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u7 u8 u9 u11
  have p602615 : (f 26 → ¬f 32 → f 39 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p195265 (fun tmp => p602614 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u6 u7 u10 u12
  have p602616 : (f 26 → ¬f 32 → f 39 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p597556 u6 (fun tmp => p602615 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10 u11)
  have p602617 : (f 26 → ¬f 32 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p183672 (fun tmp => p602616 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10) u5 u6 u8 u10
  have p602618 : (f 26 → ¬f 32 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p599803 u5 (fun tmp => p602617 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9)
  have p602619 : (f 26 → ¬f 32 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p602057 u2 u5 (fun tmp => p602618 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp)
  have p602620 : (¬f 32 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p17269 (fun tmp => p602619 tmp u0 u1 u2 u3 u4 u5 u6 u7) u2 u4
  have p602621 : (¬f 32 → ¬f 88 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p602620 u0 u1 (fun tmp => p602581 u1 tmp u2 u3 u4 u5 u6) u2 u3 u4 u5 u6
  have p602660 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → ¬f 44 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 87 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 => p112414 u14 u20 u25 u27 (fun tmp => p602659 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 tmp u28 u29 u30 u31 u32 u33 u34) u28 u32
  have p602661 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → ¬f 44 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 => p602660 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 (fun tmp => p125052 u14 tmp u19 u24 u26 u27 u31) u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33
  have p602662 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 => p198540 u0 u2 u3 u4 u7 u12 u13 u19 (fun tmp => p602661 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 tmp)
  have p602663 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 30 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => p602662 u0 u1 u2 u3 u4 (fun tmp => p1584 u2 u4 tmp u6) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32
  have p602664 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 30 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → ¬f 48 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => p602663 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun tmp => p4068 u6 tmp u16 u17) u14 u15 u16 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32
  have p602665 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 30 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → ¬f 48 → ¬f 58 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => p602664 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p4065 u6 tmp u15 u16) u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
  have p602666 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → ¬f 48 → ¬f 58 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => p602665 u0 u1 u2 u3 u4 (fun tmp => p1705 u4 tmp u5 u14) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
  have p602667 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → ¬f 58 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => p602666 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p4070 u5 tmp u13 u14) u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29
  have p602668 : (¬f 4 → ¬f 10 → f 12 → f 26 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → ¬f 58 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p602667 u0 u1 u2 (fun tmp => p878 u2 tmp u4) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
  have p602669 : (¬f 4 → ¬f 10 → f 12 → f 26 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → ¬f 58 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p602621 (fun tmp => p602668 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27) u14 u16 u17 u21 u22 u25
  have p602670 : (¬f 4 → ¬f 10 → f 12 → f 26 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p602669 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p3635 u3 u8 tmp u10) u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have p602671 : (¬f 4 → f 12 → f 26 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p602670 u0 (fun tmp => p542 tmp u1 u2 u7) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
  have p602672 : (¬f 4 → f 12 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p17269 (fun tmp => p602671 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24) u12 u14
  have p602673 : (¬f 4 → f 12 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p602672 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p602581 u11 tmp u12 u13 u17 u18 u21) u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
  have p602674 : (¬f 4 → f 12 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p602673 u0 u1 (fun tmp => p2011 tmp u2 u3 u6) u2 u3 u4 u5 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
  have p602675 : (¬f 4 → f 12 → f 36 → f 39 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p602674 u0 u1 u2 u3 (fun tmp => p2350 u2 u3 tmp) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
  have p602676 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p188348 (fun tmp => p602675 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21) u11 u13 u15 u18
  have p602677 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602676 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun tmp => p6385 u11 tmp) u17 u18 u19 u20
  have p602678 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p602677 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun tmp => p6366 u11 tmp) u14 u15 u16 u17 u18 u19
  have p602679 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 62 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602678 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 (fun tmp => p7036 u7 u13 u16 tmp)
  have p602680 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p594101 (fun tmp => p602679 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u10
  have p602681 : (f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602680 (fun tmp => p589744 tmp u9 u11 u14) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p602682 : (f 12 → f 39 → f 42 → f 43 → f 62 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602681 u0 u1 u2 u3 (fun tmp => p2619 u0 u2 u3 tmp) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p602683 : (f 12 → f 39 → f 42 → f 62 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p195265 (fun tmp => p602682 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u7 u9 u12 u14
  have p602684 : (f 12 → f 39 → f 42 → f 62 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p597556 u7 (fun tmp => p602683 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 tmp u12 u13)
  have p602685 : (f 12 → f 39 → f 62 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p187733 (fun tmp => p602684 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u6
  have p602686 : (f 39 → f 62 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p17171 (fun tmp => p602685 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u2 u5
  have p602687 : (f 39 → f 62 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p602686 u0 u1 (fun tmp => p561135 tmp u4) u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p602688 : (f 39 → f 62 → ¬f 88 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p602687 u0 u1 u2 u3 u4 (fun tmp => p5987 tmp u5 u7) u5 u6 u7 u8 u9
  have p602689 : (f 62 → ¬f 88 → ¬f 92 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p183672 (fun tmp => p602688 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8) u3 u4 u6 u8
  have p602690 : (f 62 → ¬f 88 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p599803 u3 (fun tmp => p602689 u0 u1 u2 u3 tmp u4 u5 u6 u7)
  have p602691 : (f 62 → ¬f 88 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p602057 u1 u3 (fun tmp => p602690 u0 u1 u2 u3 u4 u5 u6 tmp)
  have p602692 : (¬f 88 → ¬f 92 → f 97 → ¬f 116 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p17322 (fun tmp => p602691 tmp u0 u1 u2 u3 u4 u5) u2 u5
  have p602720 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 52 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 92 → f 97 → ¬f 100 → f 112 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p602719 u0 u1 u2 u3 u4 u5 (fun tmp => p2011 tmp u6 u7 u10) u6 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have p602721 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 36 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 52 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 92 → f 97 → ¬f 100 → f 112 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p602720 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p2350 u6 u7 tmp) u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
  have p602722 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 52 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 92 → f 97 → ¬f 100 → f 112 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p17306 (fun tmp => p602721 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24) u20 u21
  have p602723 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 52 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 92 → f 97 → ¬f 100 → f 112 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p17224 (fun tmp => p602722 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23) u16 u19
  have p602724 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 52 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p602723 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 (fun tmp => p6516 tmp u21 u22 u23) u20 u24 u25
  have p602725 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 52 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p602724 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 (fun tmp => p6517 tmp u20 u21 u22) u16 u17 u18 u19 u20 u21 u22 u23 u24
  have p602726 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p602725 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p514876 tmp u17 u19) u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
  have p602727 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p602726 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun tmp => p17197 tmp u16) u14 u15 u16 u17 u18 u19 u20 u21 u22
  have p602728 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 66 → ¬f 67 → ¬f 73 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p602727 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p17076 tmp u15) u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p602729 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 66 → ¬f 67 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602728 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p17141 tmp u14) u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have p602730 : (¬f 4 → ¬f 5 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 66 → ¬f 67 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p602729 u0 u1 (fun tmp => p17139 tmp u13) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p602731 : (¬f 4 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 66 → ¬f 67 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602730 u0 (fun tmp => p17074 tmp u12) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p602732 : (¬f 4 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 67 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p602731 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p4135 tmp u11) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p602733 : (¬f 4 → f 12 → ¬f 17 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602732 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p4145 tmp u10) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p602734 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602733 u0 u1 (fun tmp => p17195 tmp u9) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p602735 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 17 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602734 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p190579 tmp u15)
  have p602736 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 19 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602735 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p190588 tmp u15)
  have p602737 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602736 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p190596 tmp u15)
  have p602738 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 23 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602737 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p190604 tmp u15)
  have p602739 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → ¬c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602738 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p18539 tmp u15)
  have p602740 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602739 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun tmp => p596235 u9 tmp)
  have p602741 : (f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602740 (fun tmp => p589744 tmp u8 u9 u12) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p602742 : (f 12 → f 39 → f 42 → f 43 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p602741 u0 u1 u2 u3 (fun tmp => p2619 u0 u2 u3 tmp) u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p602743 : (f 12 → f 39 → f 42 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p195265 (fun tmp => p602742 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11) u6 u7 u10 u11
  have p602744 : (f 12 → f 39 → f 42 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p597556 u6 (fun tmp => p602743 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10)
  have p602745 : (f 12 → f 39 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p187733 (fun tmp => p602744 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9) u5
  have p602746 : (f 39 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p17171 (fun tmp => p602745 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8) u1 u4
  have p602747 : (f 39 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p602746 u0 (fun tmp => p561135 tmp u3) u1 u2 u3 u4 u5 u6 u7
  have p602748 : (¬f 88 → ¬f 92 → f 97 → f 112 → f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p183672 (fun tmp => p602747 tmp u0 u1 u2 u3 u4 u5 u6) u2 u3 u5 u6
  have p602749 : (¬f 88 → ¬f 92 → f 97 → f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p599803 u2 (fun tmp => p602748 u0 u1 u2 tmp u3 u4 u5)
  have p602750 : (¬f 88 → ¬f 92 → f 97 → f 116 → f 120 → False) := fun u0 u1 u2 u3 u4 => p602057 u0 u2 (fun tmp => p602749 u0 u1 u2 u3 u4 tmp)
  have p602763 : (¬f 4 → f 12 → ¬f 16 → f 32 → ¬f 35 → f 36 → f 38 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 52 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p602762 u0 u1 u2 u3 (fun tmp => p1953 tmp u5 u6 u8) u4 u5 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
  have p602764 : (¬f 4 → f 12 → ¬f 16 → f 32 → ¬f 35 → f 36 → f 38 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p602763 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p591297 u3 tmp u13 u14 u16 u19 u20 u21) u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p602765 : (¬f 4 → f 12 → f 32 → ¬f 35 → f 36 → f 38 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602764 u0 u1 (fun tmp => p878 u1 tmp u2) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have p602766 : (¬f 4 → f 12 → f 32 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p516612 (fun tmp => p602765 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19) u12 u14 u16 u18
  have p602767 : (¬f 4 → f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p590907 (fun tmp => p602766 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18) u10 u11 u13 u15 u17 u18 u19
  have p602768 : (¬f 4 → f 12 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p602767 u0 u1 (fun tmp => p2011 tmp u2 u3 u6) u2 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p602769 : (¬f 4 → f 12 → f 36 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602768 u0 u1 u2 u3 (fun tmp => p2350 u2 u3 tmp) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p602770 : (¬f 4 → f 12 → f 36 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602692 u9 u10 u11 u14 u15 (fun tmp => p602769 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 tmp u17 u18)
  have p602771 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p188348 (fun tmp => p602770 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u10 u12 u13 u15
  have p602772 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602771 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p602750 u8 u9 u10 tmp u13) u13 u14 u15 u16
  have p602773 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602772 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 (fun tmp => p7036 u6 u12 u14 tmp)
  have p602774 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p594101 (fun tmp => p602773 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14) u9
  have p602775 : (f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602774 (fun tmp => p589744 tmp u8 u10 u12) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p602776 : (f 12 → f 39 → f 42 → f 43 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p602775 u0 u1 u2 u3 (fun tmp => p2619 u0 u2 u3 tmp) u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p602777 : (f 12 → f 39 → f 42 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p195265 (fun tmp => p602776 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11) u6 u8 u10 u11
  have p602778 : (f 12 → f 39 → f 42 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p597556 u6 (fun tmp => p602777 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10)
  have p602779 : (f 12 → f 39 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p187733 (fun tmp => p602778 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9) u5
  have p602780 : (f 39 → ¬f 76 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p17171 (fun tmp => p602779 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8) u1 u4
  have p602781 : (f 39 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p602780 u0 (fun tmp => p561135 tmp u3) u1 u2 u3 u4 u5 u6 u7
  have p602782 : (f 39 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p602781 u0 u1 u2 u3 (fun tmp => p5987 tmp u4 u5) u4 u5 u6
  have p602783 : (¬f 88 → ¬f 92 → f 97 → f 112 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p183672 (fun tmp => p602782 tmp u0 u1 u2 u3 u4 u5) u2 u3 u4 u5
  have p602784 : (¬f 88 → ¬f 92 → f 97 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 => p599803 u2 (fun tmp => p602783 u0 u1 u2 tmp u3 u4)
  have p602785 : (¬f 88 → ¬f 92 → f 97 → f 120 → False) := fun u0 u1 u2 u3 => p602057 u0 u2 (fun tmp => p602784 u0 u1 u2 u3 tmp)
  have p602831 : (¬f 4 → f 12 → f 26 → f 27 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p228974 u1 u2 u3 u7 u8 u11 (fun tmp => p602830 u0 u4 u5 u6 u7 u8 u9 u10 u12 u13 u14 u15 u16 u17 u18 u19 u20 tmp)
  have p602832 : (¬f 4 → f 12 → f 26 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 91 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p17282 (fun tmp => p602831 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u14 u15 u16 u17 u18 u19 u20) u13 u15
  have p602833 : (¬f 4 → f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → ¬f 91 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p17269 (fun tmp => p602832 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u16 u17 u18 u19 u20) u12 u15
  have p602834 : (¬f 4 → f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602833 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p5416 tmp u13 u14 u19) u14 u15 u16 u17 u18 u19 u20
  have p602835 : (¬f 4 → f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p602834 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p5426 tmp u12 u13 u18) u12 u13 u14 u15 u16 u17 u18 u19
  have p602836 : (¬f 4 → f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p602835 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p4885 tmp u12 u14) u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p602837 : (¬f 4 → f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p594101 (fun tmp => p602836 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u12
  have p602838 : (f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602837 (fun tmp => p589744 tmp u11 u12 u15) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p602839 : (f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602838 u0 u1 u2 u3 u4 u5 (fun tmp => p2619 u0 u4 u5 tmp) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p602840 : (f 12 → ¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p187733 (fun tmp => p602839 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u9
  have p602841 : (¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 76 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p17171 (fun tmp => p602840 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u4 u8
  have p602842 : (¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 88 → f 92 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p602841 u0 u1 u2 u3 (fun tmp => p561135 tmp u7) u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p602843 : (¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p602785 u4 (fun tmp => p602842 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11) u6 u9
  have p602844 : (¬f 35 → f 36 → f 39 → f 43 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p602843 u0 u1 (fun tmp => p2350 u1 u2 tmp) u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p602845 : (f 36 → f 39 → f 43 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p602844 (fun tmp => p2011 tmp u0 u1 u2) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p602846 : (f 39 → f 43 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p188348 (fun tmp => p602845 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9) u4 u5 u6 u8
  have p602847 : (f 39 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p195265 (fun tmp => p602846 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8) u3 u4 u7 u8
  have p602848 : (f 39 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p597556 u3 (fun tmp => p602847 u0 u1 u2 u3 u4 u5 u6 tmp u7)
  have p602849 : (¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p183672 (fun tmp => p602848 tmp u0 u1 u2 u3 u4 u5 u6) u2 u3 u5 u6
  have p602850 : (¬f 88 → f 96 → f 97 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p599803 u2 (fun tmp => p602849 u0 u1 u2 tmp u3 u4 u5)
  have p602851 : (¬f 88 → f 96 → f 97 → ¬f 116 → f 120 → False) := fun u0 u1 u2 u3 u4 => p602057 u0 u2 (fun tmp => p602850 u0 u1 u2 u3 u4 tmp)
  have p602937 : (¬f 4 → ¬f 16 → ¬f 28 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p196137 u0 u1 u2 u7 u10 u12 u13 u20 (fun tmp => p602936 u0 u3 u4 u5 u6 u7 u8 u9 u11 u13 u14 u15 u16 u17 u18 u19 u20 u21 tmp)
  have p602938 : (¬f 4 → f 12 → ¬f 16 → f 32 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p602937 u0 u2 (fun tmp => p1597 u1 tmp u3 u13) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
  have p602939 : (¬f 4 → f 12 → f 32 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p602938 u0 u1 (fun tmp => p878 u1 tmp u2) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p602940 : (¬f 4 → f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → ¬f 96 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p17294 (fun tmp => p602939 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u16 u17 u18 u19 u20 u21) u12 u13
  have p602941 : (¬f 4 → f 12 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602940 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p602851 u10 tmp u12 u17 u18) u12 u13 u14 u15 u16 u17 u18 u19 u20
  have p602942 : (¬f 4 → f 12 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602941 u0 u1 (fun tmp => p2011 tmp u2 u3 u6) u2 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have p602943 : (¬f 4 → f 12 → f 36 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p602942 u0 u1 u2 u3 (fun tmp => p2350 u2 u3 tmp) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p602944 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p188348 (fun tmp => p602943 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18) u10 u14 u15 u17
  have p602945 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p602944 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p5637 u10 tmp) u11 u12 u13 u14 u15 u16 u17
  have p602946 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602945 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p5647 u10 tmp) u11 u12 u13 u14 u15 u16
  have p602947 : (¬f 4 → f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p594101 (fun tmp => p602946 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u9
  have p602948 : (f 12 → f 39 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602947 (fun tmp => p589744 tmp u8 u10 u13) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602949 : (f 12 → f 39 → f 42 → f 43 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602948 u0 u1 u2 u3 (fun tmp => p2619 u0 u2 u3 tmp) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p602950 : (f 12 → f 39 → f 42 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p195265 (fun tmp => p602949 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u6 u8 u11 u12
  have p602951 : (f 12 → f 39 → f 42 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p597556 u6 (fun tmp => p602950 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11)
  have p602952 : (f 12 → f 39 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p187733 (fun tmp => p602951 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10) u5
  have p602953 : (f 39 → ¬f 76 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p17171 (fun tmp => p602952 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9) u1 u4
  have p602954 : (f 39 → ¬f 88 → f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p602953 u0 (fun tmp => p561135 tmp u3) u1 u2 u3 u4 u5 u6 u7 u8
  have p602955 : (f 39 → ¬f 88 → f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p602954 u0 u1 u2 u3 (fun tmp => p5987 tmp u4 u6) u4 u5 u6 u7
  have p602956 : (¬f 88 → f 92 → f 97 → f 112 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p183672 (fun tmp => p602955 tmp u0 u1 u2 u3 u4 u5 u6) u2 u3 u5 u6
  have p602957 : (¬f 88 → f 92 → f 97 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p599803 u2 (fun tmp => p602956 u0 u1 u2 tmp u3 u4 u5)
  have p602958 : (¬f 88 → f 92 → f 97 → ¬f 116 → f 120 → False) := fun u0 u1 u2 u3 u4 => p602057 u0 u2 (fun tmp => p602957 u0 u1 u2 u3 u4 tmp)
  have p602959 : (¬f 88 → f 97 → ¬f 116 → f 120 → False) := fun u0 u1 u2 u3 => p602785 u0 (fun tmp => p602958 u0 tmp u1 u2 u3) u1 u3
  have p602965 : (¬f 4 → f 12 → ¬f 28 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → ¬f 100 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p602964 u0 u1 u2 (fun tmp => p2011 tmp u3 u4 u6) u3 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p602966 : (¬f 4 → f 12 → ¬f 28 → f 36 → f 39 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → ¬f 100 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602965 u0 u1 u2 u3 u4 (fun tmp => p2350 u3 u4 tmp) u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p602967 : (¬f 4 → f 12 → f 20 → f 36 → f 39 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → ¬f 100 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602966 u0 u1 (fun tmp => p1600 u1 u2 tmp u9) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p602968 : (¬f 4 → f 12 → f 20 → f 39 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → ¬f 100 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p17306 (fun tmp => p602967 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u9 u10
  have p602969 : (¬f 4 → f 12 → f 39 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → ¬f 84 → f 92 → f 97 → ¬f 100 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p17224 (fun tmp => p602968 u0 u1 tmp u2 u3 u4 u5 u6 u8 u9 u10 u11 u12) u7 u9
  have p602970 : (¬f 4 → f 12 → f 39 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → ¬f 84 → f 92 → f 97 → f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p602969 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p6516 tmp u10 u11 u12) u12 u13
  have p602971 : (¬f 4 → f 12 → f 39 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p602970 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p6517 tmp u9 u10 u11) u7 u8 u9 u10 u11 u12
  have p602972 : (¬f 4 → f 12 → f 39 → f 43 → ¬f 44 → ¬f 76 → f 92 → f 97 → f 116 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p602971 u0 u1 u2 u3 u4 (fun tmp => p514876 tmp u7 u8) u5 u6 u7 u8 u9 u10 u11
  have p602973 : (¬f 4 → f 12 → f 39 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → f 92 → f 97 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p602959 u6 u8 (fun tmp => p602972 u0 u1 u2 u3 u4 u5 u7 u8 tmp u9 u10 u11) u9
  have p602974 : (¬f 4 → f 12 → f 39 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → f 97 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p602785 u6 (fun tmp => p602973 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8 u9 u10) u7 u8
  have p602975 : (¬f 4 → f 12 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p183672 (fun tmp => p602974 u0 u1 tmp u2 u3 u4 u5 u6 u8 u9 u10) u6 u7 u8 u10
  have p602976 : (f 12 → f 43 → ¬f 44 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p602975 (fun tmp => p589744 tmp u5 u6 u8) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p602977 : (f 12 → f 42 → f 43 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p602976 u0 u2 (fun tmp => p2619 u0 u1 u2 tmp) u3 u4 u5 u6 u7 u8 u9
  have p602978 : (f 12 → f 42 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p195265 (fun tmp => p602977 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8) u4 u5 u7 u8
  have p602979 : (f 12 → f 42 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p602057 u3 u4 (fun tmp => p602978 u0 u1 u2 u3 u4 u5 u6 u7 tmp)
  have p602980 : (f 12 → f 42 → ¬f 76 → ¬f 88 → f 97 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p599803 u4 (fun tmp => p602979 u0 u1 u2 u3 u4 tmp u5 u6)
  have p602981 : (f 12 → f 42 → ¬f 76 → ¬f 88 → f 97 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p597556 u4 (fun tmp => p602980 u0 u1 u2 u3 u4 u5 tmp)
  have p602982 : (f 12 → ¬f 76 → ¬f 88 → f 97 → f 120 → False) := fun u0 u1 u2 u3 u4 => p187733 (fun tmp => p602981 u0 tmp u1 u2 u3 u4) u3
  have p602983 : (¬f 76 → ¬f 88 → f 97 → f 120 → False) := fun u0 u1 u2 u3 => p17171 (fun tmp => p602982 tmp u0 u1 u2 u3) u0 u2
  have p602984 : (¬f 88 → f 97 → f 120 → False) := fun u0 u1 u2 => p602983 (fun tmp => p561135 tmp u1) u0 u1 u2
  have p603193 : (¬f 4 → f 12 → f 27 → ¬f 32 → f 42 → f 43 → ¬f 44 → f 56 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p603192 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun tmp => p590910 u3 u11 u12 u14 u15 tmp u17 u18) u17 u18
  have p603194 : (¬f 4 → f 12 → f 27 → ¬f 32 → f 42 → f 43 → ¬f 44 → f 56 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p603193 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u18 (fun tmp => p7036 u8 u15 u17 tmp)
  have p603195 : (¬f 4 → f 12 → f 27 → ¬f 32 → f 42 → f 43 → ¬f 44 → f 56 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p594101 (fun tmp => p603194 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u13
  have p603196 : (f 12 → f 27 → ¬f 32 → f 42 → f 43 → ¬f 44 → f 56 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p603195 (fun tmp => p589744 tmp u12 u13 u15) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p603197 : (f 12 → f 27 → ¬f 32 → f 42 → f 43 → f 56 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p603196 u0 u1 u2 u3 u4 (fun tmp => p2619 u0 u3 u4 tmp) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p603198 : (f 12 → f 27 → ¬f 32 → f 42 → f 56 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p195265 (fun tmp => p603197 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u10 u11 u13 u14
  have p603199 : (f 12 → f 27 → ¬f 32 → f 56 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p187733 (fun tmp => p603198 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u9
  have p603200 : (f 27 → ¬f 32 → f 56 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p17171 (fun tmp => p603199 tmp u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u3 u8
  have p603201 : (f 27 → ¬f 32 → f 56 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p603200 u0 u1 u2 (fun tmp => p561135 tmp u7) u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p603202 : (f 27 → ¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p17318 (fun tmp => p603201 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10) u6 u8
  have p603203 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p17282 (fun tmp => p603202 tmp u0 u1 u2 u4 u5 u6 u7 u8 u9 u10) u3 u6
  have p603204 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p603203 u0 u1 u2 (fun tmp => p597750 u0 u1 u2 tmp u4 u8 u9) u3 u4 u5 u6 u7 u8 u9
  have p603205 : (¬f 32 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p603204 u0 (fun tmp => p4885 tmp u3 u5) u1 u2 u3 u4 u5 u6 u7 u8
  have p603206 : (¬f 32 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p599803 u4 (fun tmp => p603205 u0 u1 u2 u3 u4 tmp u5 u6 u7)
  have p603207 : (¬f 32 → ¬f 88 → ¬f 92 → f 97 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p17294 u0 (fun tmp => p603206 u0 u1 u2 tmp u3 u4 u5 u6) u3
  have p603208 : (¬f 88 → ¬f 92 → f 97 → ¬f 120 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p603207 (fun tmp => p202073 tmp u2 u3 u4 u5) u0 u1 u2 u3 u4 u5
  have p603209 : (¬f 88 → ¬f 92 → f 97 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 => p603208 u0 u1 u2 (fun tmp => p602984 u0 u2 tmp) u3 u4
  have p603210 : (¬f 88 → ¬f 92 → f 97 → f 124 → False) := fun u0 u1 u2 u3 => p602057 u0 u2 (fun tmp => p603209 u0 u1 u2 u3 tmp)
  have p603211 : (¬f 88 → ¬f 92 → f 97 → False) := fun u0 u1 u2 => p597556 u2 (fun tmp => p603210 u0 u1 u2 tmp)
  have p603233 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → f 140 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p603232 u0 u1 u2 u3 u4 (fun tmp => p1355 u4 tmp u9) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p603234 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 32 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → f 140 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p603233 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p511634 u4 tmp u8 u20 u21) u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have p603235 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p228974 u2 u5 u6 u8 u9 u16 (fun tmp => p603234 u0 u1 u2 u3 u4 u5 u6 u7 u10 u11 u12 u13 u14 u15 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 tmp u28)
  have p603236 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → f 26 → f 27 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 91 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p603235 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 (fun tmp => p191222 tmp u19 u21 u23) u19 u20 u22 u23 u24 u25 u26 u27 u28
  have p603237 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 26 → f 27 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 91 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p17224 (fun tmp => p603236 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27) u18 u22
  have p603238 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 27 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 90 → ¬f 91 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p17269 (fun tmp => p603237 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u20 u21 u22 u23 u24 u25 u26 u27) u19 u22
  have p603239 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 27 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 88 → ¬f 90 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p603238 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun tmp => p5435 tmp u20 u21 u25) u17 u18 u19 u21 u22 u23 u24 u26 u27 u28
  have p603240 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 27 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p603239 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 (fun tmp => p5426 tmp u19 u20 u24) u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p603241 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 27 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 88 → ¬f 91 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p603211 u17 (fun tmp => p603240 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 tmp u19 u20 u21 u22 u23 u24 u25 u26) u20
  have p603242 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 88 → ¬f 91 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p17282 (fun tmp => p603241 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25) u17 u19
  have p603243 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 80 → ¬f 81 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p603242 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun tmp => p597750 u4 u14 u16 tmp u17 u21 u22) u17 u18 u19 u20 u21 u22 u23 u24
  have p603244 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p603243 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun tmp => p4885 tmp u16 u18) u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
  have p603245 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 32 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p17294 u4 (fun tmp => p603244 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 tmp u16 u17 u18 u19 u20 u21 u22) u16
  have p603246 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 42 → f 43 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p603245 u0 u1 u2 u3 (fun tmp => p202073 tmp u15 u17 u18 u19) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p603247 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 42 → f 43 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → f 97 → f 112 → ¬f 120 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p17318 (fun tmp => p603246 u0 u1 u2 u3 u4 u5 tmp u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20) u14 u16
  have p603248 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 42 → f 43 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → f 97 → f 112 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p603247 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 (fun tmp => p602984 u13 u14 tmp) u16 u17 u18 u19
  have p603249 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 42 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → f 97 → f 112 → f 124 → f 127 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p195265 (fun tmp => p603248 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18) u13 u14 u15 u16
  have p603250 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 42 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p602057 u12 u13 (fun tmp => p603249 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 tmp u16 u17)
  have p603251 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 42 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p603250 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p17197 tmp u12) u11 u12 u13 u14 u15 u16
  have p603252 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 42 → f 64 → ¬f 66 → ¬f 67 → ¬f 73 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p603251 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p17076 tmp u11) u8 u9 u10 u11 u12 u13 u14 u15
  have p603253 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 42 → f 64 → ¬f 66 → ¬f 67 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p603252 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p17141 tmp u10) u8 u9 u10 u11 u12 u13 u14
  have p603254 : (¬f 5 → f 12 → ¬f 17 → f 42 → f 64 → ¬f 66 → ¬f 67 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p603253 u0 (fun tmp => p17139 tmp u9) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p603255 : (f 12 → ¬f 17 → f 42 → f 64 → ¬f 66 → ¬f 67 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p603254 (fun tmp => p17074 tmp u8) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p603256 : (f 12 → ¬f 17 → f 42 → f 64 → ¬f 67 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p603255 u0 u1 u2 u3 (fun tmp => p4135 tmp u7) u4 u5 u6 u7 u8 u9 u10 u11
  have p603257 : (f 12 → ¬f 17 → f 42 → f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p603256 u0 u1 u2 u3 (fun tmp => p4145 tmp u6) u4 u5 u6 u7 u8 u9 u10
  have p603258 : (f 12 → f 42 → f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p603257 u0 (fun tmp => p17195 tmp u5) u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p603259 : (f 12 → f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p187733 (fun tmp => p603258 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8) u4
  have p603260 : (f 64 → ¬f 76 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p17171 (fun tmp => p603259 tmp u0 u1 u2 u3 u4 u5 u6 u7) u1 u3
  have p603261 : (f 64 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p603260 u0 (fun tmp => p561135 tmp u2) u1 u2 u3 u4 u5 u6
  have p603262 : (f 64 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 17 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p603261 u0 u1 u2 u3 u4 u5 (fun tmp => p190579 tmp u6)
  have p603263 : (f 64 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 19 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p603262 u0 u1 u2 u3 u4 u5 (fun tmp => p190588 tmp u6)
  have p603264 : (f 64 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p603263 u0 u1 u2 u3 u4 u5 (fun tmp => p190596 tmp u6)
  have p603265 : (f 64 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 23 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p603264 u0 u1 u2 u3 u4 u5 (fun tmp => p190604 tmp u6)
  have p603266 : (f 64 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → ¬c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p603265 u0 u1 u2 u3 u4 u5 (fun tmp => p18539 tmp u6)
  have p603267 : (f 64 → ¬f 88 → f 97 → f 112 → f 124 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p603266 u0 u1 u2 u3 u4 u5 (fun tmp => p596235 u2 tmp)
  have p603268 : (f 64 → ¬f 88 → f 97 → f 112 → f 124 → False) := fun u0 u1 u2 u3 u4 => p603267 u0 u1 u2 u3 u4 (fun tmp => p7036 u0 u3 u4 tmp)
  have p603269 : (f 64 → ¬f 88 → f 97 → f 124 → False) := fun u0 u1 u2 u3 => p599803 u2 (fun tmp => p603268 u0 u1 u2 tmp u3)
  have p603270 : (¬f 88 → f 97 → f 124 → False) := fun u0 u1 u2 => p594101 (fun tmp => p603269 tmp u0 u1 u2) u1
  have p603271 : (¬f 88 → f 97 → False) := fun u0 u1 => p597556 u1 (fun tmp => p603270 u0 u1 tmp)
  have p603660 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → f 112 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p603271 (fun tmp => p603659 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8 u9 u10) u8
  have p603661 : (¬f 5 → ¬f 9 → f 12 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → f 112 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p603660 (fun tmp => p589744 tmp u7 u8 u9) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p603662 : (¬f 5 → ¬f 9 → f 12 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p599803 u7 (fun tmp => p603661 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8)
  have p603663 : (¬f 5 → ¬f 9 → f 12 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p597556 u7 (fun tmp => p603662 u0 u1 u2 u3 u4 u5 u6 u7 tmp)
  have p603664 : (¬f 5 → ¬f 9 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p17171 (fun tmp => p603663 u0 u1 tmp u2 u3 u4 u5 u7) u6 u7
  have p603665 : (¬f 5 → ¬f 9 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p603664 u0 u1 u2 u3 u4 u5 (fun tmp => p561135 tmp u6) u6
  have p603666 : (¬f 5 → ¬f 9 → ¬f 66 → ¬f 69 → ¬f 73 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 => p603665 u0 u1 u2 (fun tmp => p4145 tmp u5) u3 u4 u5
  have p603667 : (¬f 5 → ¬f 9 → ¬f 69 → ¬f 73 → f 97 → False) := fun u0 u1 u2 u3 u4 => p603666 u0 u1 (fun tmp => p4135 tmp u4) u2 u3 u4
  have p603668 : (¬f 9 → ¬f 69 → ¬f 73 → f 97 → False) := fun u0 u1 u2 u3 => p603667 (fun tmp => p17074 tmp u3) u0 u1 u2 u3
  have p603669 : (¬f 69 → ¬f 73 → f 97 → False) := fun u0 u1 u2 => p603668 (fun tmp => p17139 tmp u2) u0 u1 u2
  have p603670 : (¬f 69 → f 97 → False) := fun u0 u1 => p603669 u0 (fun tmp => p17141 tmp u1) u1
  have p603671 : (f 97 → False) := fun u0 => p603670 (fun tmp => p17076 tmp u0) u0
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24⟩ := v1 z w d h
  exact ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,p603671⟩
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
