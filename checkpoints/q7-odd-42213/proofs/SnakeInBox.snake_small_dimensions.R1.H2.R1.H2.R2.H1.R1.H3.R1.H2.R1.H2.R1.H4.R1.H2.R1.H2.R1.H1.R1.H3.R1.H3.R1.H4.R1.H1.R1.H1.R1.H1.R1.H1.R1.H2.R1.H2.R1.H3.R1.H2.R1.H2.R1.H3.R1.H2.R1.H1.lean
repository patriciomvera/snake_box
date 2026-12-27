import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2695339 : Store4 := (node (node (node (node (node (lf 57349) (lf 1925293) (lf 14564352197) (lf 3211559)) (node (lf 92918464454791) (lf 11289668610479358230546) (lf 6913040483) (lf 10200834072)) (node (lf 18143619768329) (lf 139100906021045) (lf 139104127590573) (lf 1597526)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 2072701) (lf 29140078370853))) (node (node (lf 1597587) (lf 12684992677) (lf 16711884953) (lf 3293509)) (node (lf 13758472325) (lf 103366442524850) (lf 1044961022799544484) (lf 11275624488)) (node (lf 1269907) (lf 4161241136) (lf 131407344681134) (lf 16913031292)) (node (lf 99517413499013) (lf 3984911095072614285324) (lf 8255299647) (lf 99517413499013))) (node (node (lf 1105927) (lf 12819243183) (lf 1567320846287716428) (lf 3211615)) (node (lf 6493974569610265067656) (lf 12416622761) (lf 9076870068535266164902) (lf 1925155)) (node (lf 14966841499) (lf 11953940561512599404548) (lf 2056439) (lf 126459138850916)) (node (lf 15503532199) (lf 4058707078566841466894) (lf 3260675) (lf 15503532199))) (node (node (lf 13356032135) (lf 3288702993) (lf 53332690051105) (lf 83572547584016)) (node (lf 1243022085866012676) (lf 12685107379) (lf 1958123) (lf 15771959336)) (node (lf 15100813465) (lf 127007486173319) (lf 141303956185273) (lf 16913358972)) (node (lf 101716705222821) (lf 62128917192781) (lf 3277079) (lf 101716705222821)))) (node (node (node (lf 286727) (lf 1053944579064430754) (lf 1720516) (lf 3326247)) (node (lf 92919001325701) (lf 1532083) (lf 59930162520101) (lf 10201096216)) (node (lf 13745371906056) (lf 16980091061) (lf 1135037413930401964) (lf 15302418532)) (node (lf 55528088969221) (lf 1695939) (lf 68727664771132) (lf 55528088969221))) (node (node (lf 2483101701) (lf 15906349229) (lf 6376104027) (lf 3195211)) (node (lf 9731956871) (lf 12819308723) (lf 61029808136231) (lf 1597475)) (node (lf 12684845197) (lf 565315) (lf 62129722499121) (lf 876630)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 8188182590) (lf 8412490009117514285188))) (node (node (lf 2617434119) (lf 11745419407) (lf 6510338139) (lf 3342691)) (node (lf 7674638256168252850312) (lf 16711622825) (lf 136904835915945) (lf 1335408)) (node (lf 999903581619568782) (lf 15369543813) (lf 2056419) (lf 136354743648356)) (node (lf 15503515783) (lf 14027448463) (lf 3350935) (lf 15503515783))) (node (node (lf 22541666164743) (lf 62125695639569) (lf 53332488618016) (lf 98965710602256)) (node (lf 1252013892092182534) (lf 12550824091) (lf 68727060930661) (lf 12080144436)) (node (lf 15100813457) (lf 5436383241) (lf 1153058410315186360) (lf 15100813457)) (node (lf 128105521160329) (lf 7583965201) (lf 3244315) (lf 128105521160329)))) (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 47834326425623) (lf 3309867)) (node (lf 756688309946753156) (lf 29140480991253) (lf 55531914428452) (lf 125354526933016)) (node (lf 972865490711134344) (lf 516155) (lf 62129856897071) (lf 1925187)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 139105067180221) (lf 88253503491431971867082756))) (node (node (lf 4630814725) (lf 3288719399) (lf 4501428942933745877018) (lf 3342667)) (node (lf 13892722831) (lf 12819308695) (lf 60480052314150) (lf 1335382)) (node (lf 103364831690892) (lf 1614019) (lf 62129655382064) (lf 16912449622)) (node (lf 56627600613383) (lf 5436465223) (lf 17249042680) (lf 56627600613383))) (node (node (lf 9597689991) (lf 16040452239) (lf 6376087639) (lf 3342701)) (node (lf 1812111379) (lf 136901614280857) (lf 136355080093864) (lf 98967321215016)) (node (lf 2214797329) (lf 6912860231) (lf 1859763) (lf 15435956326)) (node (lf 26391030841380) (lf 16040845519) (lf 3326223) (lf 26391030841380))) (node (node (lf 1677795333) (lf 97318390276241) (lf 141302345441489) (lf 123154966773776)) (node (lf 10268893319) (lf 4094124085) (lf 68727060930605) (lf 125356405981236)) (node (lf 319523) (lf 5369266184) (lf 1024123) (lf 319523)) (node (lf 8560118005452542083208) (lf 123709085556881) (lf 3211553) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 47834259308566) (lf 3277107)) (node (lf 11611021453) (lf 29140413874196) (lf 128108474179749) (lf 10201464856)) (node (lf 972878685320454280) (lf 4228358177) (lf 7449927727) (lf 1597552)) (node (lf 125905692598437) (lf 7315529805) (lf 140754468946108) (lf 125905692598437))) (node (node (lf 11074117765) (lf 7449468967) (lf 68725987057741) (lf 3195229)) (node (lf 927837190414786694) (lf 1107989974287270038) (lf 127008828350631) (lf 15302156388)) (node (lf 12819062935) (lf 1613893) (lf 811091) (lf 15772418144)) (node (lf 10847144907794593103878) (lf 7449731143) (lf 3187075) (lf 10847144907794593103878))) (node (node (lf 11208351879) (lf 62125695688745) (lf 15101321423) (lf 3342703)) (node (lf 945853788618670227) (lf 4094124083) (lf 909419) (lf 123156577386536)) (node (lf 1319065) (lf 56630687948871) (lf 2040055) (lf 1925232)) (node (lf 97318121824421) (lf 7583965263) (lf 3326229) (lf 97318121824421))) (node (node (lf 2751602697) (lf 97318323159184) (lf 1153045214564843680) (lf 15771762704)) (node (lf 1237127) (lf 8389107765) (lf 110016382146554406048989228) (lf 12080513076)) (node (lf 1368227) (lf 647235) (lf 1007675) (lf 1368227)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 3326241) (lf 10994736881380318609442))))) (node (node (node (node (lf 155653) (lf 1433763) (lf 14497235140) (lf 3227943)) (node (lf 92919001325703) (lf 1482931) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 18143619751945) (lf 16980091067) (lf 130307497500845) (lf 15033172035)) (node (lf 55528357437477) (lf 1695949) (lf 68727732019261) (lf 55528357437477))) (node (node (lf 873787397950718084) (lf 11611185293) (lf 136904298930329) (lf 3342661)) (node (lf 13758734477) (lf 101167217918116) (lf 1062975421309026468) (lf 12080021539)) (node (lf 1532059) (lf 4161241120) (lf 62129856946257) (lf 15033172054)) (node (lf 125906229502117) (lf 14027432133) (lf 8255168575) (lf 125906229502117))) (node (node (lf 1543577607) (lf 11879702671) (lf 1567320846489067596) (lf 3293535)) (node (lf 7674566190327676371080) (lf 12416622745) (lf 9076870067985174806694) (lf 1335403)) (node (lf 855771900466610318) (lf 15369609413) (lf 2023651) (lf 15301697636)) (node (lf 11745419399) (lf 14027448519) (lf 3293443) (lf 11745419399))) (node (node (lf 7305658333200028598407) (lf 7583703085) (lf 53332622934096) (lf 9663963152)) (node (lf 1237015) (lf 12685107355) (lf 1925347) (lf 11275206696)) (node (lf 15100813457) (lf 126457663250626) (lf 141303956054201) (lf 16643981424)) (node (lf 101716168319113) (lf 53331750395921) (lf 3293463) (lf 101716168319113)))) (node (node (node (lf 548871) (lf 1417261) (lf 1769668) (lf 3162411)) (node (lf 92919001391241) (lf 1466515) (lf 59930162274341) (lf 13087473688)) (node (lf 17593863946248) (lf 16980091053) (lf 1957999) (lf 15435874371)) (node (lf 29140078338053) (lf 1794255) (lf 68726725247036) (lf 29140078338053))) (node (node (lf 4630585349) (lf 15906218125) (lf 6241869907) (lf 3244363)) (node (lf 96216999387271) (lf 12416606375) (lf 60480052543558) (lf 1335363)) (node (lf 103364831690892) (lf 581699) (lf 62129789829200) (lf 1925206)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 8188051518) (lf 8412526040113556504708))) (node (node (lf 4764917767) (lf 16040452263) (lf 53332690001999) (lf 3178861)) (node (lf 7674638256168252833928) (lf 16711622809) (lf 136904835899561) (lf 16644333688)) (node (lf 999903581619536014) (lf 1026932878448541828) (lf 2056403) (lf 138553766936676)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 3326217) (lf 8486285992611741450374))) (node (node (lf 1677795335) (lf 7583703057) (lf 141302345490649) (lf 9664225296)) (node (lf 1252047976952643590) (lf 16845856923) (lf 62129722662989) (lf 13087703092)) (node (lf 123705863905425) (lf 5369282628) (lf 1153058410315055288) (lf 123705863905425)) (node (lf 6789194545579406164104) (lf 62128917192721) (lf 3277083) (lf 6789194545579406164104)))) (node (node (node (lf 1106053) (lf 4094009381) (lf 52232641372183) (lf 3326251)) (node (lf 1155085) (lf 33538661720085) (lf 59380406452260) (lf 126454038577176)) (node (lf 972878685320454294) (lf 516143) (lf 7584211023) (lf 1597547)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 141304224653501) (lf 88255274378863047984037892))) (node (node (lf 9463472261) (lf 4228259887) (lf 14967070875) (lf 3211601)) (node (lf 11745222791) (lf 12416508055) (lf 135805726957799) (lf 15033172003)) (node (lf 12617777292) (lf 1630403) (lf 1007715) (lf 125359358771296)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 17249042656) (lf 10846892702916925472774))) (node (node (lf 10134560903) (lf 8781505959783715618958) (lf 6376054863) (lf 3211631)) (node (lf 3422724115) (lf 136901614182553) (lf 136355080077480) (lf 11274838056)) (node (lf 6509830169) (lf 6912925767) (lf 1728691) (lf 136354877866086)) (node (lf 22542538801160) (lf 8781650092566125265038) (lf 3178773) (lf 22542538801160))) (node (node (lf 2751537157) (lf 797232803100295312) (lf 1153045214564909264) (lf 125353990062096)) (node (lf 1253527) (lf 8389107771) (lf 62129722466349) (lf 126455917625396)) (node (lf 417827) (lf 647245) (lf 8389615707) (lf 417827)) (node (lf 8560118009301034123400) (lf 123159329751244) (lf 3244321) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 12685025453) (lf 51682885550102) (lf 3350935)) (node (lf 13758505101) (lf 32988905898004) (lf 130307497435301) (lf 136349643374616)) (node (lf 155035032051730) (lf 4228259873) (lf 110620845065368920025317422) (lf 16643981379)) (node (lf 99517145063557) (lf 6241755205) (lf 139105000063164) (lf 99517145063557))) (node (node (lf 13221601413) (lf 7449600047) (lf 12839492374438441861196) (lf 3277149)) (node (lf 2951695242168969035784) (lf 1107986675349635222) (lf 9076870068535266394310) (lf 15435874339)) (node (lf 14966546583) (lf 6778626117) (lf 811059) (lf 15033303136)) (node (lf 11745435815) (lf 5302181903) (lf 3195139) (lf 11745435815))) (node (node (lf 13355835527) (lf 7583703087) (lf 123160269373646) (lf 3252619)) (node (lf 29138736029715) (lf 4228341811) (lf 876643) (lf 125355600674856)) (node (lf 1319057) (lf 47834057990151) (lf 2023655) (lf 16643981419)) (node (lf 97318121824393) (lf 62128917192783) (lf 3162391) (lf 97318121824393))) (node (node (lf 2751668233) (lf 1466419) (lf 9445746397715736690848) (lf 9664593936)) (node (lf 1253401) (lf 8389107757) (lf 110016824881924623630434348) (lf 136351522422836)) (node (lf 1466531) (lf 745551) (lf 16980599003) (lf 1466531)) (node (lf 1433773) (lf 5839151123) (lf 3227941) (lf 1433773))))) (node (node (node (node (lf 286725) (lf 1532079) (lf 1769682) (lf 3260711)) (node (lf 84122371432581) (lf 12550840499) (lf 15504023779) (lf 92369177608216)) (node (lf 144128933447761928) (lf 12685058221) (lf 139104127393965) (lf 15033983072)) (node (lf 29139809902597) (lf 1794253) (lf 68727664902236) (lf 29139809902597))) (node (node (lf 1089541) (lf 15906218149) (lf 136354476007576) (lf 3293511)) (node (lf 1216014781417381894) (lf 103366241173668) (lf 1062977070777794724) (lf 12080930868)) (node (lf 1794203) (lf 4161142816) (lf 62129856946225) (lf 15301640278)) (node (lf 125906229436549) (lf 15906513101) (lf 7449862207) (lf 125906229436549))) (node (node (lf 2617319431) (lf 16040468655) (lf 1826911) (lf 3318163)) (node (lf 7674638247921714299016) (lf 16711622837) (lf 136904835916005) (lf 1925283)) (node (lf 999887088542466190) (lf 13758931077) (lf 2023635) (lf 15772450916)) (node (lf 15503581351) (lf 14966989007) (lf 3318163) (lf 15503581351))) (node (node (lf 1122313) (lf 3288670225) (lf 53332622934048) (lf 10939924496)) (node (lf 47830433718291) (lf 16845873339) (lf 2056427) (lf 136350717116456)) (node (lf 10805780625) (lf 113263053914246) (lf 136904835801273) (lf 16912449648)) (node (lf 128105521160357) (lf 7584096337) (lf 3326231) (lf 128105521160357)))) (node (node (node (lf 286739) (lf 3288703013) (lf 52232641470535) (lf 3195179)) (node (lf 756688309476966532) (lf 1482805) (lf 59380406698052) (lf 10201251864)) (node (lf 17593863929864) (lf 1135011022429913260) (lf 7584211047) (lf 15436636262)) (node (lf 55528894341157) (lf 1925327) (lf 141304224768237) (lf 55528894341157))) (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 8255152219) (lf 3260747)) (node (lf 113809185431687) (lf 12416606359) (lf 60480052543526) (lf 1597603)) (node (lf 10738679948) (lf 680003) (lf 62129789829168) (lf 917590)) (node (lf 1368103) (lf 1062963875027648652) (lf 7382745150) (lf 1368103))) (node (node (lf 4765048839) (lf 12819226767) (lf 6510338135) (lf 3244397)) (node (lf 1204243) (lf 101716973658265) (lf 128108541542568) (lf 16912449571)) (node (lf 999903581216882830) (lf 1630279) (lf 2056371) (lf 15435915366)) (node (lf 1384489) (lf 16040714439) (lf 3293453) (lf 1384489))) (node (node (lf 2751537159) (lf 91882494582086001678942224) (lf 123710025179297) (lf 13087408144)) (node (lf 10268893331) (lf 9224227824150620029082) (lf 62129722662957) (lf 12080300084)) (node (lf 1335331) (lf 4698177544) (lf 1121531562716496056) (lf 1335331)) (node (lf 8560118009301034123428) (lf 101553901350691461298487312) (lf 3293467) (lf 8560118009301034123428)))) (node (node (node (lf 1335429) (lf 7315234853) (lf 51682885648454) (lf 3178801)) (node (lf 1206988890464952324) (lf 32988906012708) (lf 130307766132933) (lf 10201423896)) (node (lf 972878684850667656) (lf 1564859) (lf 7584210991) (lf 1925315)) (node (lf 99517413531813) (lf 5436448837) (lf 140754468946156) (lf 99517413531813))) (node (node (lf 11074084997) (lf 7449485359) (lf 1126021967331868826) (lf 3293521)) (node (lf 13892706439) (lf 855785096216887446) (lf 131407277777063) (lf 15033720928)) (node (lf 14966595735) (lf 1728707) (lf 1007699) (lf 126458870415456)) (node (lf 10847144907794660253730) (lf 7449747535) (lf 17249009888) (lf 10847144907794660253730))) (node (node (lf 11208302727) (lf 1450033) (lf 12913153249393756520526) (lf 3244399)) (node (lf 3422740499) (lf 1116994424494424216) (lf 1925227) (lf 13087604776)) (node (lf 6509830161) (lf 5839052807) (lf 1126035161941164210) (lf 138553901154406)) (node (lf 26391030841352) (lf 1712209) (lf 3227925) (lf 26391030841352))) (node (node (lf 22541666230281) (lf 97318457409704) (lf 1013431976446263456) (lf 126453501706256)) (node (lf 10268893319) (lf 68723570860085) (lf 68726792429645) (lf 12080472116)) (node (lf 811043) (lf 630851) (lf 8389615675) (lf 811043)) (node (lf 385069) (lf 114912791199888) (lf 3277089) (lf 385069)))) (node (node (node (lf 1597575) (lf 11879686285) (lf 16711950553) (lf 3178821)) (node (lf 112711552868493) (lf 103916265447589) (lf 1062977070778040516) (lf 138548666662936)) (node (lf 155037179535378) (lf 4094042145) (lf 131407143362735) (lf 16644595832)) (node (lf 125906229469349) (lf 7315497029) (lf 140754468831420) (lf 125906229469349))) (node (node (lf 13221798021) (lf 4058562945784431820814) (lf 1567305453124927564) (lf 3293533)) (node (lf 97316510998665) (lf 1107989974287171734) (lf 9076870068535266394278) (lf 15436374118)) (node (lf 12819062927) (lf 5167947781) (lf 679987) (lf 136354475212896)) (node (lf 127005338443943) (lf 7449862223) (lf 3227907) (lf 127005338443943))) (node (node (lf 11208417415) (lf 3288703017) (lf 1843297) (lf 3187075)) (node (lf 29138736029701) (lf 4501284810151336230938) (lf 1007723) (lf 126455112319016)) (node (lf 1843361) (lf 56630687883271) (lf 2039929) (lf 16644923512)) (node (lf 128104984289447) (lf 6510223437) (lf 3211543) (lf 128104984289447))) (node (node (lf 79790579942186610048679940) (lf 3959857203) (lf 1153045214162190496) (lf 136349106503696)) (node (lf 18143619768341) (lf 68723570810925) (lf 110016824868412175078228012) (lf 138550545711156)) (node (lf 1859747) (lf 745539) (lf 16980598971) (lf 1859747)) (node (lf 1417379) (lf 1794259) (lf 3309861) (lf 1417379))))) (node (node (node (node (lf 155655) (lf 1925295) (lf 14497235140) (lf 3309863)) (node (lf 92918464454789) (lf 12148170899) (lf 1876069) (lf 98966247473176)) (node (lf 17593863946260) (lf 139100905971885) (lf 1067481769849749676) (lf 15301640259)) (node (lf 55528894308389) (lf 1925325) (lf 68727664902204) (lf 55528894308389))) (node (node (lf 1409359877) (lf 12684992653) (lf 1794139) (lf 3162443)) (node (lf 1216014783430656015) (lf 103366442524836) (lf 1892455) (lf 548899)) (node (lf 12684894363) (lf 4026925088) (lf 62129856716849) (lf 15435874390)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 8188182622) (lf 6641602578041397330052))) (node (node (lf 4764803079) (lf 12819226791) (lf 53332690034775) (lf 3309923)) (node (lf 7674638256168252850316) (lf 12416524441) (lf 128108608659625) (lf 917539)) (node (lf 999903581619568790) (lf 125907840311429) (lf 2023603) (lf 15301738596)) (node (lf 127005338427527) (lf 16040730831) (lf 3326211) (lf 127005338427527))) (node (node (lf 1140924423) (lf 7583703081) (lf 53332622835744) (lf 92368640737296)) (node (lf 47830433718279) (lf 16845889723) (lf 1941613) (lf 138549740404776)) (node (lf 15100813465) (lf 5436399625) (lf 1153058410315186392) (lf 138555109113976)) (node (lf 128105521225897) (lf 6510223377) (lf 3195163) (lf 128105521225897)))) (node (node (node (lf 548883) (lf 4094042157) (lf 52232641470487) (lf 3244331)) (node (lf 756688309946753158) (lf 33538661834789) (lf 59380406698020) (lf 123155503644696)) (node (lf 828750302635278472) (lf 1564735) (lf 62129856897103) (lf 876611)) (node (lf 55528894275589) (lf 1925339) (lf 141304224768189) (lf 55528894275589))) (node (node (lf 4630683653) (lf 1433647) (lf 6376087579) (lf 3293515)) (node (lf 11745239183) (lf 12819308711) (lf 56631426072614) (lf 704547)) (node (lf 12617777306) (lf 811075) (lf 62129789599792) (lf 16643981398)) (node (lf 56628003282983) (lf 1695823) (lf 141304224751841) (lf 56628003282983))) (node (node (lf 2582715319200744800263) (lf 16040583343) (lf 6510338127) (lf 3309933)) (node (lf 1543675923) (lf 136901614280873) (lf 1117020816129425576) (lf 16912769148)) (node (lf 1318945) (lf 5839118407) (lf 1859795) (lf 15772467302)) (node (lf 26940786663461) (lf 13893165199) (lf 3244303) (lf 26940786663461))) (node (node (lf 22541666164741) (lf 97318524493969) (lf 141302345490641) (lf 9664380944)) (node (lf 10268893331) (lf 1548349) (lf 68727060930637) (lf 123157382692916)) (node (lf 303139) (lf 5369282568) (lf 2056315) (lf 303139)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 3178785) (lf 8560081976655523119240)))) (node (node (node (lf 1597573) (lf 7315365933) (lf 51682885648406) (lf 3227955)) (node (lf 9731940485) (lf 32988906012692) (lf 130307766132901) (lf 15771828248)) (node (lf 7969822190145161576584) (lf 1564847) (lf 7449927759) (lf 917571)) (node (lf 95119098552453) (lf 6241787981) (lf 1153060609606910140) (lf 95119098552453))) (node (node (lf 13221568645) (lf 4228243495) (lf 68725987057755) (lf 3178845)) (node (lf 13892968591) (lf 1107989974287270054) (lf 128108608413863) (lf 15301640227)) (node (lf 10403111055) (lf 1859779) (lf 1007667) (lf 15033262176)) (node (lf 10847144904496058220550) (lf 6375989319) (lf 3162371) (lf 10847144904496058220550))) (node (node (lf 13355786375) (lf 3288719401) (lf 15101321435) (lf 3285391)) (node (lf 3025491222364862709779) (lf 4228358203) (lf 893035) (lf 11274993704)) (node (lf 1297089471455625232) (lf 6912794631) (lf 16712130791) (lf 917611)) (node (lf 26391030824968) (lf 6510223439) (lf 3293461) (lf 26391030824968))) (node (node (lf 1677860873) (lf 97318457376912) (lf 1153045214564909216) (lf 9664552976)) (node (lf 1237139) (lf 4094074925) (lf 68726792429613) (lf 15772057652)) (node (lf 1351843) (lf 876621) (lf 1007707) (lf 1351843)) (node (lf 483373) (lf 1728595) (lf 3293473) (lf 483373)))) (node (node (node (lf 1335443) (lf 15906250925) (lf 15101272217) (lf 3227973)) (node (lf 11610988677) (lf 846777897163571364) (lf 1062977070778040484) (lf 11274616867)) (node (lf 155037179789339) (lf 34088887386144) (lf 131407344877774) (lf 16912449603)) (node (lf 125905424130181) (lf 7315628109) (lf 8255299679) (lf 125905424130181))) (node (node (lf 882795696314450053) (lf 11879702695) (lf 1567320846489067610) (lf 3342685)) (node (lf 114908697043081) (lf 1107989973884518550) (lf 9076843046387410583718) (lf 876579)) (node (lf 14966546575) (lf 6778560517) (lf 67076786634802) (lf 138553498501216)) (node (lf 11342766215) (lf 7449731087) (lf 3252619) (lf 11342766215))) (node (node (lf 13355901063) (lf 62125695672361) (lf 53332690051153) (lf 3219847)) (node (lf 1243006692703223812) (lf 12819341499) (lf 1941739) (lf 11275165736)) (node (lf 10805780625) (lf 98531217821735768159698950) (lf 136905775325369) (lf 16912449643)) (node (lf 128104447402121) (lf 7583965261) (lf 3227927) (lf 128104447402121))) (node (node (lf 84122371432583) (lf 3557187603) (lf 1859683) (lf 138548129792016)) (node (lf 13745439023113) (lf 12685107381) (lf 139104127590605) (lf 704579)) (node (lf 1351717) (lf 876635) (lf 1135045110511911098) (lf 1351717)) (node (lf 1532077) (lf 1728659) (lf 3326245) (lf 1532077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x166a3b4c3530829 0x151c15e476b85de 0xc1415342b5856a 0xa0c15c41a18342) (w 0x1db62b885aa857b 0xf4a3b7c5350b55 0x91422c814b00be 0xd4c20d47718482)) (q (w 0x1dd621c84648ee7 0x1dde2a385510979 0x10123bcc50d0b51 0x1dc085477b87fa) (w 0x116422b83908efb 0x1e0629e84168eff 0x16543c1c54b0809 0x3b407880228f0b))) (q (q (w 0x181632b86048f0f 0x18a23c4c4810955 0x584088478b8cbe 0x1e3e29a85a68f1b) (w 0x197c2f34791882a 0x1e4e0ac81168bcf 0x50a2eec5dd01d1 0x151c150479582b2)) (q (w 0x1e660ac810e8f2f 0x178a3cdc1590289 0x191431745c58b8a 0x178e0fc83810c22) (w 0x1e423cec2870541 0x184a1ddc3bb077e 0x10521dfc1f90b92 0x6fc15a46138ede)))) (q (q (q (w 0x1e8629d84908f3f 0x4423d1c3090b31 0x196c2ef47a582b2 0xb0c16386d08bbf) (w 0x3a42e485e48f4f 0x1b2c38e80228bcb 0x13062ad84c08e3b 0xc2415047a98382)) (q (w 0x1eb60dd82b48f57 0x16723d5c2830f55 0x15dc2d547af89ce 0x15142a982ba8f63) (w 0x1ed613d82ba8f67 0x16b2308c61103f1 0x1dbc20b47b78a1a 0x1ac438087868f73))) (q (q (w 0x1eee0c3829a8f0f 0xc923dec4e90b15 0x15c42c447bf84ce 0xb2c16286868f83) (w 0x1f160c382948f87 0xf2c3e3c43308b5 0xc9a3e4c14b0286 0x1f3613587cb82aa)) (q (w 0x10523e7c5370b11 0xf9423347d1889a 0x194a3eac44d0fa7 0x146c329c3810f16) (w 0x1f6619983648faf 0x1f423edc33906d5 0x56c0a547dd87ee 0x1f860aa84668fbf))))) (q (q (q (q (w 0x1a641f287df0cc2 0x1f7e22682b3055e 0x19823f1c14f08cd 0x196c2de47e580f2) (w 0x14223f3c0110c1e 0x1fa624e84a1044a 0x10223f5c3070411 0x7423f6c2a30aa6)) (q (w 0x139c29847ef830e 0x1a1a3f9c49d0fe3 0x1a440bf81870fda 0x1faa3f6c7f303a2) (w 0x6b43f647eb8602 0x1a1413384b9096e 0x1f7c1f281c10fb6 0xccc1b283cf0796))) (q (q (w 0x1f6e346834d00c2 0x15fa3efc43908c5 0x1f6c34c47ed85d6 0x1fce17c85868fb7) (w 0x14c23fac3490fd1 0x196c31547f789d2 0x1fee299848e8ff3 0x14c23fec2830545)) (q (w 0x49421a47ff84ce 0x200617782a0886b 0x200e181830b0411 0x171a402c1870921) (w 0xa1c06c45c78b92 0xc5411082088b93 0xa0c15e82a30542 0x202614182a0900f)))) (q (q (q (w 0x16aa405c2890aa9 0xa24104480d8ade 0x20461f28468901f 0x204e0a982f90645) (w 0x75240ac2f9064d 0x206603d881784ce 0x6b439681c10dae 0x1ec1f2836e9037)) (q (w 0x207e03d836e903b 0x1552410c4f10b0d 0x53420a83f70fda 0xd941c5838d0796) (w 0xf3c2c0834d0666 0xabc15982ab06ca 0x12e40308333089a 0x20523f6c5571036))) (q (q (w 0x1fb43ed482384ce 0x2096071810a8fdb 0x15a21f5c3eb08cd 0x1fb625b85570fda) (w 0x16f62df85bd0021 0xdb22dfc123028d 0xefc32c482780f6 0x20ae07181069053)) (q (w 0xae2416c39d0b09 0x20be0bc81c5101e 0x822418c283053d 0x1f9c0fc41bd837a) (w 0x20ce0d188308fcf 0xdaa41ac2c50ff9 0x183c0fc483787ca 0x20e6299848c8c1f)))))) (q (q (q (q (q (w 0x822315c62b0701 0x1fba41dc30505fe 0xd404647ef84ce 0x20fe11082a0907b) (w 0x127a420c0970265 0x14dc2d548438a02 0x16e42db8010908b 0x16e641d82a08b6f)) (q (w 0xe42423c0e30835 0xc444144849824a 0x169c2d5823b0a36 0x212e06e810c9053) (w 0x1cb2426c1530fa9 0x206a427c6d71032 0x54c3e9481b889a 0xa243ee855490a3))) (q (q (w 0x7140bc82090afa 0x1f4429a88288fbb 0x1d5c36387dd0416 0xe341d7884f10a2) (w 0x129c1a6833306ca 0x12e403081ad0aae 0xd960e087db1036 0x106a25cc3f70809)) (q (w 0xd2425047dd889a 0x49e093814c9037 0x74a0a6c07b0215 0x484097484f830e) (w 0x214e135881490a3 0xc9a42ac30f0645 0x264063485784d6 0x1f3e3e7829690b3)))) (q (q (q (w 0x1192423c34d108d 0x9ec15c485b889a 0x1f861f387e090bb 0xc9a42fc3490815) (w 0x1ec086486184ce 0x11741b285b290c7 0x219e03d884e90cb 0x1552434c44d0dad)) (q (w 0x1f42435c3ff0516 0x48406c486d87f2 0xffc438c28b10df 0xb2440c86e690e7) (w 0x21943f685690eca 0x1f6c25b8557035a 0x26c1f9436586ca 0x1f6e0b280c10192))) (q (q (w 0x15b23f6c0850185 0x219616588198842 0xd961b284b70aae 0x101243ac2d31031) (w 0x494097487787fe 0x21ee0ac814a90f3 0xba617582e90aa9 0xbae27882fd0b0d)) (q (w 0x106243ec265064d 0x1e2c320487f81c6 0x25c3f646418702 0xb8e171830c8f17) (w 0x15b205cc2490171 0x3ec3e1430d85a2 0x220628a85a68fdb 0x15a2441c5570acd))))) (q (q (q (q (w 0x10742b34885858a 0x51c1e78848910f 0x2126199877f0296 0x127a444c07b03a9) (w 0x102a445c4a1074e 0x14ec247488d8672 0x15aa448c299111f 0x14e42554893883a)) (q (w 0xfa41b748958832 0x226605780c8912f 0x12fa44dc50d0b4d 0x22762ab84c5090a) (w 0x128a449c5591125 0x1204256489f8672 0x17c03082ba9143 0x228e1e6852080c3))) (q (q (w 0x178a452c2230265 0x12ba453c5170a32 0x121425e48a98a72 0x22b628688a09157) (w 0xa8a457c50d0959 0x12aa458c119006a 0x15c42d348b38a66 0x1bac37b877e916b)) (q (w 0x22de27485868eff 0x142c45cc34d0985 0x22f6187876c9177 0x22fe0d680e30575) (w 0x23062ab84c50ad9 0x1e4461c3e906e1 0x231e0578252918b 0xada464c34d097d)))) (q (q (q (w 0xfdc20c48cb838a 0xbb609182ec919b 0x4ba467c3390921 0x107c08948d18246) (w 0x23561a9872c91a7 0x22d246bc057097d 0x171c00848d98a1a 0x236e2b885848b8f)) (q (w 0xaea46ec07906e1 0xd4c25848df8392 0x238e057814a91c3 0xada472c1a50545) (w 0x91c15d48e78496 0x14ba474c283057a 0x232a475c3e90a1a 0x156c15e48ed8ab6))) (q (q (w 0x20fe41f82a291df 0x6b4478c30f0569 0x23d6286852c91e7 0x23de13382650cf5) (w 0xc5c15a82490295 0x23ee1f4853091f3 0x12ba47ec0390265 0x24061a988ff8902)) (q (w 0x240e273856f0b35 0x12c2403c8e9100d 0xfa433049058a1a 0x24262228476920f) (w 0x44a485c4850975 0x15c42d4490d81e6 0xe043fc861e921f 0xe411181a88ff3))))))) (q (q (q (q (q (q (w 0x2e602c80b89223 0x15fa488c1771221 0x138428f457f89ca 0xd8e19983628a3f) (w 0x72a1a5c3310695 0x138429041cb82f2 0x141e26f85068a43 0x6a2284c4df0a11)) (q (w 0x5dc0d341a982ee 0x6ae0bb81aa834f 0x228a442c5591109 0x135c27e48a389c2) (w 0x13ee26b84fa89fb 0x6da27cc4d709f1 0x5c40d941b782e2 0x6e60b881b88367))) (q (q (w 0xa020dac1710369 0xca41a0428182e6 0xd7e195835e8683 0x146a0c8c16f0321) (w 0x136c241451b89b2 0x64e0b781928907 0x1e2a404c2c51011 0x156c417478b82ca)) (q (w 0x21260ae8848905f 0x229a1ddc4530775 0x90c3b848a789b2 0x170e2e180108487) (w 0x422ddc5bb0021 0x182c0fc40118b82 0x7e630681f88b83 0xa02305c6170501)))) (q (q (q (w 0x189c1c042818c32 0x185e31483808c1b 0xe0230cc62d0701 0x18c41c046278c5e) (w 0x18a632484828703 0x176a241c6470905 0x19742e045db8cba 0x183632e860c8b83)) (q (w 0x16ea316c65f0c71 0x197c0fc45bb8cbe 0x185e32f861683f3 0x17ea2eac65b0ba9) (w 0x196c30145fb8cb6 0x187e32d861e8c07 0x42305c65b0c15 0x195c30c40118cae))) (q (q (w 0x173632285cc8c33 0x17b22ebc6450bad 0x19142fb45ed8c8a 0x188632286208bef) (w 0x18d2312c6450c49 0x191431e462f8c8a 0x18d632286428c63 0x189a2e1c6450b85)) (q (w 0x186c2e846278c8a 0x17fe30d85fe8ba3 0x172a304c61b0c11 0x186c2ec45cb8c36) (w 0x17e630d85f88bb3 0x8a30dc7150045 0xcd401143898712 0xcc61988022866b))))) (q (q (q (q (w 0x8a31cc6a90045 0xccc011463d8e26 0xcde19b80228667 0x8a321c6d50045) (w 0x1c8401146458e12 0x192638c80228c8f 0x8a32bc7010045 0x1a2c011465b8e1a)) (q (w 0x197e38280228cbb 0x8a345c6eb0045 0x841c840238cda 0x19b635683908043) (w 0xe4200bc0170721 0x1b14336401d803a 0x186e362861a8723 0x18f231cc16d0c71))) (q (q (w 0x5f419b463d8d86 0x18a60ba8628866f 0x190a241c1750905 0x1ae432246438d42) (w 0x191e36786468c8b 0x195a324c6c90c91 0x1af432d46578d62 0x1976341865c8cb7)) (q (w 0x1a2a32fc6b50cbd 0x1994011466d8d4a 0x1a2e41782b48047 0x124a354c1871121) (w 0x1e8414a46ad830e 0x9f43f346c5830e 0xa5c0c286d584fe 0xd40d446eb8536)))) (q (q (q (w 0x1c72380c2a3107e 0x1d7400b801d0042 0x3d407783308e0b 0x1c3644782948e13) (w 0x704389c55b097d 0x141c11485988e2b 0x102c1d3854b0e33 0x23ea390c785080a)) (q (w 0x178a3aec26b09d2 0x124426b8211073a 0xd4c3794771891e 0xfec1aa85bc905f) (w 0x1bca448c4170836 0xc92489c6f90a1a 0x66c151491584d6 0x165248cc283122f))) (q (q (w 0xffc19847198e32 0x247620584051237 0x247e20183a70e31 0x248607a80ef0cd9) (w 0x75a491c1c10979 0xce4204407580ea 0x249e0a98822924b 0x24a645b85370f89)) (q (w 0x15bc261850b0b51 0x8ac065492b8a92 0x24be0a98810925b 0x141a498c3e506e1) (w 0x6c43f34933844a 0x142c29641af835e 0x24d60d681d08fcf 0x1ec249bc5210985)))))) (q (q (q (q (q (w 0xf841c047b18892 0x13ac1c043db87b6 0x10c62bb843087c3 0x122624485a10a7d) (w 0x14b249cc54d0b35 0x74249dc4d709b2 0x178249ec17102de 0x13f2008c0eb0022)) (q (w 0x14ba2f0c6270c9e 0x1940eb493f8a16 0x250e054814a9283 0x11024a2c2190351) (w 0x75a4a3c60d0c6e 0x1434255494980f6 0x122c298494b8902 0x1ec1f2837103ae))) (q (q (w 0x14ac48185a6929b 0x253e04b80ca9207 0x254605480990181 0x254e26b84d90a55) (w 0x12324aac50d0a55 0x161c3af495789d2 0x22da4acc4d709ba 0xec1a5495b8ae2)) (q (w 0x4cc204895d8752 0x258626e858492bf 0x257a4b1c5750b11 0x4cc48882a50aa6) (w 0x2536133894c92cb 0x8d42d449678e4a 0xa0c15242338466 0x183432584fa92d3)))) (q (q (q (w 0x135c108839912d7 0x25ae26b896a92db 0x170430a496f8422 0x124e017849292e3) (w 0x38227dc21109f5 0x231a4b9c5b70ba6 0xca441348c7862e 0x136c24749758656)) (q (w 0x25e6305860e92ef 0x135c4b042db85b6 0x3ac00080e092c3 0x1c5c36385e281c3) (w 0x83c2b8823305e6 0x5c40b781d292f7 0x161427a897a92fb 0x259c2b887c10892))) (q (q (w 0x25ee23483b312c2 0x16124bfc2f312c5 0x20e627a83951072 0x11924c0c17f12d1) (w 0x12c257498382a6 0x8d411888a0930b 0x2626240848e930f 0x12324c2c0491309)) (q (w 0x1ec0e9498b8902 0x124e0c48492931b 0x263e152854d0b31 0x135c27d83bf0ca1) (w 0x137426c85a689f7 0x25f603d897c9323 0x264e18885790b55 0x16524cac4811309))))) (q (q (q (q (w 0xed42d3499789ce 0x25da4ccc44f08ce 0x83c2c3497789ae 0xc44191499b89ee) (w 0x267e1eb836e933b 0xcc24d0c0cf12e5 0x1fec4cd49a3807a 0x71415f499b89ee)) (q (w 0x269e01681d2934b 0x5c010801d0c89 0x62403781d69353 0x26b618983249357) (w 0x75a4d7c1ad03a9 0x72415f49b182fe 0x26064c081d69367 0x268a4dac30f0b55))) (q (q (w 0x195428d49a382ee 0x135c26d848c936f 0x26ee2bc85a89373 0x260208ec11d05b9) (w 0x260619382ef00f6 0x26f6313864f09f1 0x25b24dfc6590a35 0x20a422f897b0892)) (q (w 0x124412e85330902 0x26840c489ab0926 0xdb41b8804b0762 0x42c086840b0672) (w 0x117407d842500f6 0x1bfc3578967051a 0x2672249c7250e52 0x974308496d85e6)))) (q (q (q (w 0xc244b4497b84ae 0x5c00e8656933b 0x124a4d0c72b0042 0x1ec1b8449382a6) (w 0x270e4c985e29383 0x12424e2c57d0b35 0xe642c249c78902 0x272e28585a69393)) (q (w 0xd2a4e6c30f0edd 0x112431349cf802e 0x112431549d1889e 0xf5c23349d3889e) (w 0xf8e1f1846893ab 0x275e0bd8177053d 0x1d64010801d0c91 0x276e2b9858493b3))) (q (q (w 0x4ca4eec2fb064d 0x99c3fb49df8136 0x278605780c68fef 0x201a465c3171195) (w 0x124c2ac82c5104a 0x1ec0a986b10e56 0x20961e385208927 0x6424f1c2c10db5)) (q (w 0x1ac08541918bfe 0xcec27a848c8bff 0x279e1d3834a93cb 0x7ba4b8c97104d9) (w 0xec425549e980ca 0xca41b549eb876a 0xcc06349ed8656 0xe8c38240338192)))))))) (q (q (q (q (q (q (q (w 0x986130832693df 0xad24f8c49b0811 0x16bc2b549f381c6 0x27de274852c93eb) (w 0x27e6211855913e9 0x101a46fc55b11bd 0x22c401b84078aa6 0x27ee27384a49163)) (q (w 0x190a46bc05511ad 0x15408a49fd806e 0xbe43de41158576 0x27fe0e182b48f7b) (w 0x280628783510955 0x126601e84990351 0x280e08980530231 0x2816151883f0351))) (q (q (w 0x6b4454c8a90ed1 0x1dcc18780e3056a 0x28261a9876d140f 0x236a505c5570ad1) (w 0xd9425e4a0d89d2 0x121424e43658976 0x93c4734a0f898a 0x3dc07c864291cf)) (q (w 0x284e0e4889c9423 0x155c262848506c9 0x155c2628568942b 0x286628985a6942f) (w 0x224407280e70b8d 0xf0250dc62b0702 0x144c1a783bb8776 0x287603b88c28783)))) (q (q (q (w 0x20ca50fc23f0395 0x4ec0964833860a 0x111c2324135826a 0x10e44084a21886e) (w 0x288e24285549023 0x41a494c2f91251 0x10842b54a2582a6 0x289e128814a8ad7)) (q (w 0x20da514c41f0809 0x27b2515c3290656 0x107c23a4a2d87aa 0x28c605b814a945f) (w 0x28ce196832b0fa1 0x28d6196832b0831 0xdb21e4c3c90295 0x1b4a51bc3290656))) (q (q (w 0x11645184a3992ea 0x160c2cd871e9463 0x160e273856f05de 0x1012168c2d10541) (w 0x22c0874a3b883a 0x28cc3814a3d82be 0x290617c8294947f 0x220a521c2650649)) (q (w 0x57423b4883898a 0xcb41958414948b 0x151424a8566948f 0x1c2a524c7850816) (w 0x8ac2844a4b895e 0x293e24284a0949b 0x1114528c4150dfd 0x28b6516847494a7))))) (q (q (q (q (w 0x294e196832b14a5 0xe94201854b0b29 0x58423e4a558746 0x208617d882094af) (w 0x12aa52cc15d08e9 0x14ba52dc32f0656 0x142252ec26b07d2 0x143452d4a5f8452)) (q (w 0x298e133852e94c3 0x25c638786a712e1 0x15b2532c7d10dfd 0xa2c15d4a678596) (w 0x29ae0b0811294d3 0x4520f8c1c103e1 0x1fc42cd411581ea 0xcac2d28a508fe3))) (q (q (w 0x29943814a51865a 0x29b6196832b083e 0x2192537c1c10575 0x95419048658ab2) (w 0x29b40b08a2c94e3 0xcac5324a2d94a6 0x28b65168703065a 0x6e2529c19d0545)) (q (w 0x11742124a658c06 0x7045254a6d945a 0x292e197832b035a 0x1f6402d815d0295) (w 0x131c25e84bf079a 0x14fc2cf8a5b0e16 0xcb415f827b0aa2 0x29ce5258445065e)))) (q (q (q (w 0xc8c13e82f712e1 0x1dc080853f064a 0x29842cf851914a2 0x156c3858a5b06da) (w 0xcbc194832d0656 0x25c6516868912ea 0x6cc1f6862f0c0d 0xdb4530851900ee)) (q (w 0xcac52d84af13da 0xcbc194800b06f2 0xdd6516868906ea 0xde625e88a3097d) (w 0xdd43858485098e 0x292c4b88a73062e 0x29b438189750da6 0x106407184150aba))) (q (q (w 0x28b4344832b065a 0x14a438b43758dfe 0xa3c2c1853e8c5f 0x1234080862f064e) (w 0xcac4f6836d0922 0x1a241978329065a 0xcac1968419145a 0xdd637f83750e0e)) (q (w 0xb6c19182d912f1 0xb66007870f0d4e 0x6cc12e8a510649 0xb640fb82810c0a) (w 0x2e11c800f0016 0x14fc005810106d9 0xcac25584af0b3e 0x1a241978329065a)))))) (q (q (q (q (q (w 0xcac20c8415145a 0x2e1ba86ff065a 0x1a2415d82c11471 0xdd43748283145a) (w 0x38c005870b0ab6 0x3c0e08a38801f 0x2c3858a2d0d12 0x1bfc196832b0832)) (q (w 0x3e16082a08017 0xa06160819d0ff9 0xb6651689750d11 0x1482194c09b0259) (w 0x156c15b4375848a 0xe7c21483808b07 0x18be2ad880a8c0b 0x6ca387c03d034d))) (q (q (w 0x202e25584af0472 0x27124b8c4850e29 0x19724bac2091006 0x1a5c00b801d0042) (w 0x27161ff85c892f3 0x13f60c382f909f9 0x8a44f6c2df0411 0x200a51cc5990b2a)) (q (w 0x2762525c7590d92 0xad24ecc759002e 0x1b5414b4a5181e6 0x1e9607887a48dab) (w 0x21c0cb827103dd 0x29b628184a294b7 0x162a4b8c4c712e1 0x29ce17e8295042a)))) (q (q (q (w 0x12ba49ec2671279 0x57c0874a7586a6 0x5bc0b98a4094ef 0x113420b4a798d46) (w 0x29f607c863894f7 0x29d60ba817114e9 0x1aec0ba8171115d 0x1b1c45786ba94ff)) (q (w 0x5c44be869f098e 0x25f434048af82ea 0x2a0616087aa92fb 0x18e2465c55b1195) (w 0xad2541c0f501de 0x2a1e0dd8a85862e 0xfdc467c8cf0811 0x1fac36685710a7e))) (q (q (w 0x5bc360816d02e6 0x3dc53e4a8982ea 0x2a240dd8317056a 0xa0c15082a30336) (w 0x1ade14086b70582 0x22aa48cc2c11231 0x200419148ab838a 0xaf4187810f029e)) (q (w 0x5c40e980650506 0xb0c35b869f02de 0x1abc53a86ba82e3 0x5c607981710ab6) (w 0x25f23c7c78f082d 0x5c635b869f02e2 0x210a35bc5530545 0x139c3b5497d8346))))) (q (q (q (q (w 0x2a261ce836a94fb 0x169a545c4451135 0x28f2546c571089a 0xf343ec4a8f859a) (w 0x20c0874a91897a 0x5c453c4a9381ea 0x2a56548871494f3 0x15b243fc34d10fd)) (q (w 0x1eba54bc5590592 0x8ac28347af85de 0x5cc14c4a998756 0x2a6e0b886a302de) (w 0x10224fcc2cb13f1 0x15645334a9d8a96 0x2266137889894cf 0x2a0a54fc3c508f9))) (q (q (w 0x107c08c81130112 0x24f434f8167058e 0x14fa340c6810d8e 0x5d40b983f90aee) (w 0xc6407487b89507 0x3400484671543 0xe5c2204aa3889a 0x110455084648883)) (q (w 0x18fc2268a831546 0x37c2e985d90bb6 0x1a043598a9b052a 0x34004800502e6) (w 0x5c43518a7902de 0x262268982800b 0x1aec424855b1215 0x18e453a88af01f2)))) (q (q (q (w 0x142c01d83a90696 0x1dbc2d38409061e 0x36360853507ee 0x24f434f897114fd) (w 0xeac11586c70a0e 0x10542b7834d0b36 0x4cc0ba800d0a7e 0x1b340ae812f0242)) (q (w 0x5bc14a82ef14f2 0x140b886a302e6 0x18e407c814a801b 0xc5c3318097015e) (w 0x8ac363820904d6 0x15bc2d1859b064a 0x48409986c102da 0xbbc0ae812f0246))) (q (q (w 0x5bc0b886a3052a 0x25c22ecc44502e6 0x7435d869f06c2 0xd2c31c8a7500f6) (w 0x1024085803b0752 0x176429f83f7081e 0x48409981750d82 0x1b340ae812f024a)) (q (w 0x5bc14a82ef14f2 0x140b886a302e6 0xc5c0a54175801a 0x18e410480f90156) (w 0x54433180970132 0x48c006844502ea 0x574099812f0242 0xa5417780090d66))))))) (q (q (q (q (q (q (w 0x5bc360816d02e6 0x2ae00281710d46 0x26641d885350fa1 0xe5c31b860d02db) (w 0x2a0c0a984670882 0x29e435f86a7089a 0x22aa002c0ab000a 0xe5c29845d98ab6)) (q (w 0x1834363831d073e 0x114421f8637052a 0x1acc006817508a6 0x5bc0b980ab000a) (w 0x1a8c53c86bf0d4e 0xa24176400582e2 0x106c45d878e801b 0xad415b80e30aa2))) (q (q (w 0xc9a055c44d0ab6 0x15fc2aa416f82a6 0x143574171824a 0x5ce5168688800b) (w 0x18a20bac32f0905 0xeac526432f865e 0xd962ab83648907 0xca2314c5571445)) (q (w 0x135c302432982d2 0x18e61668a528c0b 0x178231fc2c71525 0x84c27e45e189ae) (w 0x198e2a0892a89fb 0xf02340c20d1335 0x4c04843c188a6 0x7ec13c408f811e)))) (q (q (q (w 0xa1c31c409184ee 0x9e61cb883884ef 0x20121e0c3d90781 0x152c4f846398902) (w 0xc242cc859d131e 0x102401e89e68d13 0x1e8c4c7859d0a96 0x1ec3f2469f8612)) (q (w 0x1a9e54c81328d47 0x63c14c46af8b3a 0x156416485688d67 0xfec07284188d77) (w 0xd4c25546bf86a6 0x2492363c4810d83 0x1b3620a836b07ee 0x6ca3d1c7451351))) (q (q (w 0x39420b47e5808a 0x20e61a98418900b 0x14e419d84eb0919 0x22ae2748988891b) (w 0x22be27487fb116d 0x11da45dc4e912a9 0x8e4297490b953e 0x14d450c492b8462)) (q (w 0x260e141800e927b 0x9824c7c2fb0b11 0x16cc2b5426182a2 0x93411389ec8ad7) (w 0x51c3cd812d025e 0x15dc22885a6844f 0x1e6e0b18144849b 0x1422884530bc5))))) (q (q (q (q (w 0xfc41f780169337 0x1c6428085949353 0x27c62a7840893db 0x2866233839708c9) (w 0x229a414c0051051 0x1437548a7800a 0x6be00281ae8dd7 0x16da3b8c0050ee1)) (q (w 0x142dd45b7800a 0x171e00285c68b77 0x170a2dec0050b79 0x1430845c3800a) (w 0xefe00283be8c23 0x1702307c0050c1d 0x140fc45c1800a 0x2246002889083f3))) (q (q (w 0x270a008c0050021 0x142f149c3800a 0xb6e00282da8bc7 0x25ca4bdc00512f5) (w 0x1427d4973800a 0x286e0028a1a89f7 0x178a002c0050da9 0x132c54b46d587ae)) (q (w 0x28b6210868c9447 0x293628985170ea1 0x18ea529c4210d31 0x170c308463b8c32) (w 0x170c30381b294eb 0x29fe067898514f3 0xd5428d85bd0ca9 0x2a0e3b487d10772)))) (q (q (q (w 0xaea54cc4c9152d 0x131c25e4a9b8eee 0x17f254fc4850382 0x6ca2fec1930b86) (w 0x16b2550c60f0c06 0xf942974aa388a6 0x2a9e22685ac954b 0xa62554c5c70701)) (q (w 0xd40f64aab830e 0x15342ca4aad83e6 0x241e4838698955f 0x2ac611582290265) (w 0x23a20dec1790379 0x18dc21e48e98586 0xb42fe4ab38c1a 0x14aa2fec295052e))) (q (q (w 0x2ad628985a70766 0x122eec5bb0bb9 0xa6c0738029041a 0xa5255bc107021a) (w 0xb044184ab9831a 0x112c223862a9577 0x2afe11a851a957b 0xad415c81bb101d)) (q (w 0x29ba407c2c90ab2 0xb0448b4a6f8ab6 0x2b062b88778922f 0x75a561c1ad1171) (w 0x2b1e03d8ac5830e 0x165a564c1c10985 0x130a2cbc4df09ca 0x2b0c4444acb835a)))))) (q (q (q (q (q (w 0x2b3627184e1103e 0x1db2567c55b153d 0x156c4914ad1889a 0x72403084c29247) (w 0x1d82030c4e309c2 0x3d430d45978b2e 0x227c1b84ad381de 0x227e0bf889e95ab)) (q (w 0x138c26f81d706e2 0x2b6627885e295af 0x2b6e27284df0b29 0x1b8256ec35306d5) (w 0x12f40d681c11112 0x2b7e27184e10ab6 0x1ec0eb889f06d9 0x1ec56b489f89a6))) (q (q (w 0x211e42382be95af 0x2222570c55b0986 0x137c44f4ae3835a 0x1bda44fc6e109c6) (w 0x166c3b048319062 0x127c387849c95cb 0x138c26f82010e1f 0x7660ec849e95cf)) (q (w 0x128a574c3fb0a7d 0x16443d4aeb8692 0xfdc2aa405d80ba 0x2bb627184e510f7) (w 0xa8a577cae70e89 0x165a578c2830586 0x9d22cbc2ef05f2 0x248a579c2070402)))) (q (q (q (w 0x2b92491c4e309c2 0xc841778af585f2 0x137c2728af495ef 0x2bdc37b4af585de) (w 0x18415a8283061e 0x130c0f387d900be 0x13942ad81c11246 0x138c26f838d09c2)) (q (w 0x2b22030caf304aa 0x2b2627184e10ab6 0xc843b682ef15c9 0x111412a84df09ca) (w 0x2ae617b8ab895cb 0x1d1411b8af79542 0x12bc4c2899315ca 0xb040f086f7093e))) (q (q (w 0x14f429c80e3056a 0x137c26a84150836 0xd4c22281cd09c6 0x10544e680610e9e) (w 0x1843a7872b06a6 0x14cc36049cd888a 0x2be62868ae58ef2 0x2bee030874f0eb2)) (q (w 0xb1c5284afd8e56 0x14341a9889495ff 0x2c0e030874f1603 0xa6c01282150009) (w 0x2a409086f70c36 0xad40a581470582 0x2c0c07180e701fa 0x54433c875911ea))))) (q (q (q (q (w 0x95438884d5029e 0x1a5c18980610e9e 0x954193830f15fe 0x2bd400786f6960b) (w 0x1cac57e8b0505de 0xada007c9cd0a8e 0x5fc0f0829504f6 0x2bd4190830f093e)) (q (w 0x3c12a84e309be 0x22842768aa083c3 0x2c0c28688f501ce 0xc4c57f86970eb2) (w 0x73412a84d50622 0x273618780610e9e 0x95457ecaf50641 0x7843a2872b139a))) (q (q (w 0x2bb4071883883c3 0x1d3c16082830576 0x1bdc007872b00c2 0x85c247400f83c2) (w 0xbe419041e18426 0x2bb611d85e2939b 0x6ba582c76f0ed1 0xc92583c27d04fe)) (q (w 0x3c5794b0982a6 0x2bce17d85e2801f 0x75a585c1870e89 0xd4c4544b0d830a) (w 0x2c3e0bf89489153 0x4ca588c44508f1 0xc3c4f94b1385de 0x79c57d8b0313e7)))) (q (q (q (w 0x81c100875904ea 0x72a007c72b001e 0x7620edc05503b6 0x3c27184df03ba) (w 0x5fc157883083b3 0x1640a582ef15ea 0x72c0b1832103a2 0x169439c86e104e6)) (q (w 0x1f440ec80e3088a 0x1d1429c8839082a 0xd4c48084af0962 0x6b412a82070402) (w 0x1cac030874f001e 0x1661df8658801f 0xc9a030c5110bc5 0x99c4a441d98526))) (q (q (w 0x1bdc0c3875903bb 0x1b841658697110a 0x22141648aef0592 0x9ce2b885868403) (w 0x80610085590ad1 0x1a5c0a987d50eb1 0x8042d7873910ca 0xbe44ad42af8e56)) (q (w 0x202c2e186068a23 0x80420e85b28cb3 0x8062ac856d055e 0x802418c2c915cd) (w 0x1d144188885858a 0x1bdc17c88b69063 0xabc3b08571110a 0x80610088310eb2))))))))) (q (q (q (q (q (q (q (q (w 0x252a157c17f0535 0xf042f1483186a6 0x1d64418872a910b 0x13243a784cb0e8a) (w 0x1f543954aef8402 0x2bee57786e095eb 0xbbc17c88090ded 0x29461878a509607)) (q (w 0x61c37b884d0925 0x99c03d81d7090e 0x2c5456a8744962b 0x137c03d81d702fe) (w 0xf9457d826709c6 0x11343954ad58eb2 0x2bd657a875895f7 0x13b627684eb0bc5))) (q (q (w 0x2b5434b84211219 0x22da56acaf5029e 0x15c43a287591606 0x2b5439c89f50ec2) (w 0x2b5439c841d0ab2 0xad4071889495eb 0x14341a98905035a 0x2bd426287590e9e)) (q (w 0x1de4187872b0402 0x1d644fa87610ae2 0x13143a78ad50e72 0x156420e820115ea) (w 0x2b6a482cad50e72 0x2b5610089050ac2 0x1d1449482c50ded 0x2bbc3708201098a)))) (q (q (q (w 0x24143ac8ad50ec2 0xb1440a86f695eb 0x1d8457786e104ce 0x2c0e482875915aa) (w 0x15c42b289091135 0x1bdc2cb816f0e72 0x2bd43a78561058a 0x1d8457786e104ce)) (q (w 0x804482875915aa 0xb2c34b8b03029e 0x10dc2314201920a 0x165e2268a088acb) (w 0xa52482c0dd0d65 0x38c20b4a0984fa 0x113c28b85a695ab 0x171c311834095df))) (q (q (w 0x1a063408a7495eb 0xd4c1fc84510829 0x192e2e0864a9607 0x75a008c27f0021) (w 0x21ba58ac18304ba 0x2c5e1ff828b01ee 0x2c660d8835d11fd 0xf741b8839b08d1)) (q (w 0x2c76184859a9637 0x105258fc3111375 0x2b9a1d8c3b1127a 0x24f626f84e5163a) (w 0x2b9e26f84e51639 0xd3458ec55b0985 0x1d1449e889f09a2 0x75c57386f7030e))))) (q (q (q (q (w 0x1384444807b035a 0x99c100869709c6 0x2b3244fc7590dc2 0xc642ad85870a46) (w 0x99c2b8876d0b4e 0x1caa49ec7590d2e 0x169419082f31336 0x14c429784ef0a2a)) (q (w 0x2084133871109aa 0x11e2566c7590ae2 0x11145668b2187aa 0x2c8249ec14f127a) (w 0x143444d852f088a 0x53c49e874f159b 0x15c43ac86e104ce 0x1d3c2698ade927b))) (q (q (w 0x1a5c24384e911ea 0x41a56fc2010eb2 0x135416d80d501a6 0x156c43d853e81ab) (w 0x138c272874f065e 0xa0c56f80d5159a 0xc4c37b83bf02ba 0xc9c192896d05f2)) (q (w 0x16c42b88821127a 0x1354133889f0ec2 0x1d6437086970e72 0x73c4c440d58402) (w 0x2b5c3a241cf9142 0x1d6434b84e90a46 0x227e57386f690f7 0x2b6a49ec23703a9)))) (q (q (q (w 0x1d84100845d0b6a 0x149443d4acd81aa 0x2bec2b887590b4e 0x220416b8af290f7) (w 0x2ad438884d50eda 0x16142c38439086e 0x2b5e2b8875910f6 0x161456b845f0ffd)) (q (w 0x354566857110f6 0x161206ac6e10eb2 0xf6a43dc5730852 0x2b362328467086e) (w 0x2b5e07280e70b8d 0x161a56dc4250809 0x178a56fc57505ea 0x122c14a4afb8872))) (q (q (w 0xd343a2827b06d6 0x70456484c715c2 0x14bc286874f1246 0x1d6427184e10a62) (w 0xd34564492381aa 0x2c8e20a8b218e9e 0x1d642bb83f91136 0x62c14d4b2581aa)) (q (w 0x13542f18a1b01ba 0x248c1d883df0e22 0x1d6418c8ae70dee 0x2c941888313061e) (w 0x2a7c3a249238d2e 0x178c3a784eb0ab6 0x14bc10b850d0a26 0x1c4426a84e10a62)))))) (q (q (q (q (q (w 0x227a593c0d50eb2 0xf7c2f14b2985ee 0xc9c59383b11652 0x1c4426a8b251246) (w 0xec618883130eb2 0x16b43b7850d1645 0x1d841d880d50eb2 0x248e28a860e8763)) (q (w 0x1caa593c2ef0b39 0x2a8425643b18762 0x226c3c7853301ce 0x12342f14b298a1a) (w 0xd343a284150782 0x1d3c2ad8ac9153e 0x13841888b251652 0x7343ac871109aa))) (q (q (w 0x2c8a592c69701aa 0x13544c9876f1652 0x1a5c06a81cd0eb2 0x1d64131825b164a) (w 0x2ca610785e29647 0xec61d88b230e55 0x15c418988211649 0xec43b683b10eb2)) (q (w 0x2c8e02f87d88763 0xe340e08ac9056a 0xec61d8872a964b 0xc82595c13d0181) (w 0x16f2596c2fb04c6 0x37420c8b2f86aa 0xa6c29e827f01fa 0x18ac2f18215052a)))) (q (q (q (w 0x14b457383990dee 0x1c4426a831b0a5e 0x166c17786970eb2 0x17fa598c4e509be) (w 0x36c2de85ff81ce 0x1c4426a8ab701ba 0x139426f859b05de 0xc9c131860f113e)) (q (w 0x169418983111662 0x114c34b875909aa 0x166c17783b108a2 0x47244fc4e509be) (w 0x17ac08ec57904fa 0x1c4426a86190bc6 0xf7c1aa836e8bd7 0x17a408e860e956f))) (q (q (w 0x36c2f58ab70b7a 0x1c4426a80dd0206 0xec422884530eb2 0x139426f859b05de) (w 0x47634b8ae70dee 0x1d142f4c33b06d5 0x156c5648a9f069a 0x16a42f5874f0a4e)) (q (w 0xa5c29b827f0ef2 0x96c57386f7023a 0x227c191832104c6 0x114c228859b05de) (w 0x1d6426f84e109ca 0x1cac3b083b101aa 0x138c26f84a2823b 0x1d140bf88ae89cb))))) (q (q (q (q (w 0x260c14082a305de 0x47406a82c10506 0xa0637b80d58eb2 0x1f042c384ef1565) (w 0x13542b8845308a2 0x1d6439583b10e22 0xa06140811d05f2 0x13bc2c283970a55)) (q (w 0xc4c18886108b0b 0xbac2c289d10bd7 0x1c4426a85710b4a 0xa043ac811d0762) (w 0x1bdc40980d50dee 0x47434b828101aa 0x1434459877881ab 0x2e454781ca823b))) (q (q (w 0xad40a5855b00ba 0xb0c1c68207057a 0x234a02ec0d501e6 0x58407980d50586) (w 0x107c06a420781aa 0xec603281108503 0x35415f81ad03aa 0x6ba34bc28b04ce)) (q (w 0x75c0ea81850302 0x1d3c1d8871109aa 0x35406686970ab6 0x2c2a34bc2670dee) (w 0xd401b81d709ca 0x1a5c30d811100ca 0x1b8437b82670502 0x442272c0d5058e)))) (q (q (q (w 0x156c0e484c300ae 0x138606a84e309c2 0x44403f83e90cf1 0x13843a7850d0a5e) (w 0xc3c18884e50502 0x1ce4103875904ce 0x2bf406a82c70dc2 0xb1c370875904ce)) (q (w 0x1ce410386f701aa 0x6b44788778840f 0x354140811289c3 0x35407982068503) (w 0x102c01b8118840f 0x81c1408ad3083e 0x352103c73901aa 0x81e39c820702c2))) (q (q (w 0x1e92140c55b057d 0x245c56944e380fe 0x12c2272c28301aa 0x46234bc2b5035a) (w 0x57c02e473982ce 0xfac1928679061e 0x1d823a2c20701aa 0x1743d5830f0eda)) (q (w 0x99c1618745029e 0xe3422e845b01aa 0x1d16103844d071e 0x19e23d2c701021d) (w 0x53c0af846707ce 0x1b843a287589027 0x1741878b048e8b 0xb341418a6f0e9e))))))) (q (q (q (q (q (q (w 0x11343a284e501aa 0xe3c1c6845d08b6 0x81c2268813040e 0x2c9c193405d81aa) (w 0x2144a744df89be 0x2a409083f30c36 0xe1c26f81550cf2 0x117406a800f071a)) (q (w 0x3e0a3814b040e 0x10dc175851315f5 0x15c417c8a8d0f82 0xc3c189800f0ec2) (w 0x135413385b515fa 0xe3422e845b0e22 0x264c02e86f7071e 0x1b84103844d0402))) (q (q (w 0x3e06a80f30eb2 0x3e007815901a9 0x226c02ec5330959 0x22a43a742018a1a) (w 0xb1c57f8b25035a 0x1da459040d581aa 0x354187876f0fa2 0x3e0078207089a)) (q (w 0x43a06ac4370bc5 0x10e41f142078112 0x16dc2e980de870f 0x8dc11d84ac871b) (w 0x3e007872a871f 0x290a1f1c3e508c5 0x6ac0f744d582aa 0x189c0c1861089bf)))) (q (q (q (w 0x1a4073810889cb 0xef41d9852e8c37 0x1b860a889148cf3 0x2b5c2e3835d0831) (w 0xe0422889928def 0x10b6216853e8e23 0x1054395c3b91169 0xc244b2474588a6)) (q (w 0x1d6627b85868e9f 0x74c0eb82310371 0x204e02681d28ec3 0x1d5a2bac5750b0d) (w 0x9ac298489f8a56 0xbdc0c6829a915f 0x1d6617d87589167 0x15d2469c2c30f55))) (q (q (w 0x99c49d48f185e6 0x253e532860e922f 0x23ce10088f30f6d 0x15042b789b50571) (w 0x269e01389a69487 0x2996013802d03ad 0x14fa547c2c30d39 0x1d8255bc4dd09b6)) (q (w 0xbdc14d4ac98c02 0xe02573c18115a7 0x16b42d583b90aee 0x2bf610881d695f7) (w 0x16aa585c0a900c5 0x183a590c57905ae 0x282212fc25f04b2 0x11c4094a0985ea))))) (q (q (q (q (w 0x12402181d29027 0xc82409c8130832 0x5e415b4b2585ee 0x140449c4b2782f6) (w 0xd54036836c9273 0x2cce28081a69663 0x1fd2104c00f0411 0x3c34547f5801e)) (q (w 0x201e00788068d17 0x20ea401c00f1005 0x3c3f4483b801e 0x212600788488fd3) (w 0x5a3f5c00f0fd5 0x3c00e4017801e 0x860078020803b 0x16e24e7c00f139d))) (q (q (w 0x3c51c45b9801e 0x25d600789749473 0x89a4d4c00f1351 0x3c4074227801e) (w 0x3e00781bc901f 0x6f60b980cf0bb9 0x19b259ac0ed0c8d 0x3e415a4b37802e)) (q (w 0x8e411b890e9673 0xeac55885069677 0x5743a74b3d8b36 0x2cf659e8132967f) (w 0x5c010801d0cb5 0x8400e8b369683 0x2d0e033836e966f 0x202a5a2c04306dd)))) (q (q (q (w 0x25c01f480b930a 0x293e2638a4e807f 0xa542fe820d0641 0xbc417b8610968f) (w 0x5ec0bb82a29693 0x26404d85069697 0xc8a5a6c1330b36 0x6745274b4f85e6)) (q (w 0x200c13780c0949f 0x25c0968133026e 0x2d4e05780c096a3 0x2d561a68971105d) (w 0x8223cfc0f50f3d 0x4cc09780990246 0xc541044b579006 0x2ac42cd4b59862e))) (q (q (w 0x2d76110859c96b7 0x29ba5afc121044d 0x23441044b618516 0x6fc59c48d19006) (w 0x3b60768b5e9673 0x23a25afc0250b8d 0x3e432f4b638ab6 0x16c423c4b6581ee)) (q (w 0x2da628a85a896cf 0xdb2076c01f01d9 0x2dae1aa84190086 0x2d6257fcb5915fd) (w 0x2aee3f58abb032a 0x2a7a5b6c39706e1 0x2a7e2ad89711146 0xc825b7c2150529)))))) (q (q (q (q (q (w 0xbac2f585a90a4a 0x2dc62b882f90b0e 0x2afe2d48abf0641 0x16fe5ac85bf0411) (w 0xc8234bc30f0d2d 0x14542964b738466 0x2d644018b5a96eb 0x15242a882bf062e)) (q (w 0x228c18b8a2696b7 0x1af2513c715097a 0x64a5bbc17b14de 0x64e14c82970426) (w 0x29aa109c39706d5 0x20d4365439781e6 0x1c725bcc1770d4a 0x12fa5bdc0f901ee))) (q (q (w 0x2df62648a919522 0x228a5bfc8a30979 0x13243bb8715049e 0x156415d8551056a) (w 0x2e0e0cc88429703 0x2e161f783f10e09 0x25425c3c4590e09 0x140410449518102)) (q (w 0x127c1d385089713 0x2e3641d82a69717 0x8224fac42313e9 0x6541044b8f845e) (w 0x2e4615082a7050a 0x5224a8c27112a1 0x13bc56c4b938252 0x2e56092870495b3)))) (q (q (q (w 0x2e5e0f481e70191 0x2dca5ccc1510ef9 0x96c5ba4b738626 0x178c1ad84149737) (w 0x9f45cd80051336 0x1ac084435b852e 0x1f9c25e4b9d81ce 0x2cd60788b348fcf)) (q (w 0xe025cfc50b0981 0xce44fd4ba195ae 0x2aa61aa8aa893f7 0x203a5d1c1c116f9) (w 0x564103480f96b2 0x3dc07c8646974b 0x15b6265856c974f 0x215a325c64b09f1))) (q (q (w 0xc5c15f485782a2 0x2eae0e08a9f1753 0x2df25d1c5591745 0x228c38a4b7d8aae) (w 0x2e7e1a68b9e975b 0x2bfc0cc827103d5 0x15245c14aff8116 0x166c27f8704975f)) (q (w 0x2ece2e185ea9763 0xc9a5d5c55b1755 0x200c3574bb584c6 0x2ee63ec84c2976f) (w 0x23aa1f5c15507d5 0xc742984bbb84d6 0x39c1ae8894977b 0x2f064018598977f))))) (q (q (q (q (w 0x1a1436c855713e9 0x285c39949f58dba 0x16c3ec4a178e6a 0x105c07188f29787) (w 0x1f64125889c91e7 0x6b444e4bc58a42 0x1ebc3544bc7869a 0xbb410446a98536)) (q (w 0x1ebe12887c885db 0x2cce24e8b330941 0x232a5e4c0b10185 0x7141764bcb84f6) (w 0x12fa176c55b057e 0xaac3bb82090f5e 0x163417687af8512 0x2f36242855b0e1e))) (q (q (w 0x1af25e7c5070b35 0x2d641764bd1953e 0x2f4e0e2880285db 0x82254dc55b1535) (w 0x86424f400d801a 0x3cc15f4bd58e1e 0x2e7e0d68b9e97af 0x16ac2d38311114d)) (q (w 0x2f6e079811097b3 0x2f225eecb591349 0x209410485210132 0x2d643454bc982b6) (w 0x2d642a887ae97bf 0x170c5a447af97be 0x2436165890c97c3 0x325c4c57d1711)))) (q (q (q (w 0x362cd850116b2 0x1c3a5f1c4ff0b29 0x1baa5f2c5950a92 0xe642f04be78626) (w 0x2fae034810a97d3 0x1c625f6c15310c5 0x2e242ce4bef874a 0x16525c4c8030b32)) (q (w 0x2fa45314bef97de 0x824282859c97e3 0x7145d44bf39006 0x147407c8bc49753) (w 0x71418b85d9057e 0x2cc25e2c4c50aae 0x7243ec4bf58672 0x14845fbc4bd0976))) (q (q (w 0x14045ae884297f3 0x24260b3890896bb 0x2d225fdc42f023d 0x143c0304bfd84b6) (w 0x2ffe04d83ac80c3 0x2f72600c1810529 0x2d745c487af8f5e 0x25d25eec55b090a)) (q (w 0x25d62ad8b59134a 0x1c724d2c55b1751 0x6043084ba980fe 0x2cc1288bb89807) (w 0x8fc0ed40b3816e 0x1e7e163879e83b7 0x177227dc21109f5 0x275c5c845dd82e6)))))))) (q (q (q (q (q (q (q (w 0x2ee65a588069723 0x2b6257fc2c715fd 0x135c2764ad989ae 0x18626c806089db) (w 0x89a059c2490165 0x1534521422782b2 0x2bee1958afa9487 0x2d6a414c9911051)) (q (w 0x545a845438a86 0x2d6e2a2840496a3 0x1a7a449c5af1125 0x56c4a846898d12) (w 0x25464c88afa8d3f 0x150a006c8030019 0x56c5a8454382fa 0x22a60d688a895f7))) (q (q (w 0x8225a8cbe90a5d 0x342a4857d1706 0x54403b810c980b 0x7042ad8a26980f) (w 0x15042a682be944f 0x2e1e22b8b869813 0x52c0a380b71729 0x30242cd84ff170e)) (q (w 0x57460281bb062e 0x1b925cac6cb05de 0x85c2964c0590c6 0x2d6447185be9817) (w 0x238e04281108b7f 0x11e2606c15d08f1 0x3cc3d24c0f87de 0x1e960b082c30506)))) (q (q (q (w 0xefa16ec57905b9 0x2e42608c26304b6 0x14743ec4b918fd6 0x305622b84769827) (w 0x142c15f830f0b59 0x38c25f84c10aa2 0x156c3e88417069a 0x15242cc4c17889a)) (q (w 0x306e1278a9e9833 0x30760fb82f10bf9 0x1aa260fc1530219 0x9fc14c46a9830e) (w 0x308e2f583249843 0xffc4374c2585ee 0xa6c0c7800490df 0x2ff46124c279166))) (q (q (w 0x30a60738416984b 0x119a615c5eb0645 0x1b8c1f2815310d2 0x1b42617cbed185b) (w 0x14544a74c3190c6 0xbdc18c87ef0b5a 0x221a619c29b05e2 0x1d8c39d8c358b5e)) (q (w 0x30e61338ac6986f 0x30ee3a48c350e65 0x156c61d8c39186d 0x1b9461a86d8987b) (w 0x1bec61a86ee987f 0x156c6178c3f187a 0x242c52a89d8987b 0x1aa24eccc1508fa))))) (q (q (q (q (w 0x1d1c39d86a98b5e 0x30543d14c399872 0x53c23e890b14aa 0x10742d7807b021a) (w 0x30bc2698c390e66 0x31060358c269873 0x1b6420e85af0e41 0x30e66178c390dca)) (q (w 0x1dfa621c0f70cd9 0x53c23e847714aa 0x1bbc20e85af10c6 0x30bc61c86fb0da2) (w 0x1140dc4a55987a 0x18043f781d7185f 0xbdc192831303f2 0x99c0c387bb05e2))) (q (q (w 0x30ca61cc6950f77 0x11340eb818700da 0x30e4619c267030e 0x1c6261cc695094e) (w 0x1aa43474c3d8af6 0x1a1434886991872 0x1aa652a869b0d0e 0x99c40e8bc71111)) (q (w 0x2f741568bc494ab 0xab62628a0b1712 0x2d645b28bcd0d15 0x5fc421881b0d17) (w 0x131424282ef1292 0x1a2a505c6b5029e 0x127c421881b0b26 0xab4505829b02fe)))) (q (q (q (w 0x53c26284850d6a 0x30dc61a826710c6 0x1aa4262855717da 0x2f7c59184be8d17) (w 0x2d740e285d90a3a 0x210e2ad84851712 0x2344505c5531195 0x2f7c5bd83490812)) (q (w 0xfbc23a4b238d96 0x2f1604c813296bb 0x19f45918bc78616 0xb54602814f02a2) (w 0x30fa345c6a90d16 0x1b942ab84c5185a 0x1be2345c6a90d16 0x131461a86ef14aa))) (q (q (w 0x1a2c37d86d10aae 0xf9449f468b8d52 0x1a6450aca1504ce 0x155c2628c350d1e) (w 0x1aa4345869b0d0a 0x1aa64bd8c228d17 0x165252ac44d1485 0x2f7c52a85990452)) (q (w 0x218c350810701c6 0x2f36345855d05aa 0xf5c1b3886d1435 0x54c5e6486d80e2) (w 0x5ec0bc82ba979b 0x2f3422e85b4980b 0x21725e6c68b0aba 0x5b42334c23861e)))))) (q (q (q (q (q (w 0x282e5058408985b 0x16642ca822917bd 0x157452a85b50d06 0xee45764a5588ba) (w 0x106c3c783f90ede 0x11344c98a19082e 0xa5a576c69502e6 0x4cc17788031796)) (q (w 0x3dc330865d012e 0x2bb40a7815501f2 0xb545738a5501c6 0x157434286870d06) (w 0x2bb60e2820894ab 0x29525e5c8130bb9 0xc9252ac68b179a 0x2f362f5832317fa))) (q (q (w 0x1b8c5e680710b85 0x1b4c36f8bdf0416 0x39c072810d10c6 0x157416a80e3180a) (w 0x41c618855b0d16 0x30c60e28b8897fb 0x2f7a61ccb890e65 0x2f1433d4c3f978e)) (q (w 0x2f162ad8c0517be 0x139c3838b9b17c1 0x1534190859b001a 0x6b415a82bb061e) (w 0x75c0ea8185030e 0x7ec5e28267122e 0xc2c2ad8c0517be 0x30140a7815117be)))) (q (q (q (w 0x2f162ad855d05aa 0x2f12622c1850ec1 0x2ff408080e50c36 0x19a2080c68b01c6) (w 0x4040a88bdf178e 0x157416a80e3180a 0x156c5fe814f0d16 0x2f1646588028203)) (q (w 0x2f1e2ad8c0517bd 0x1fbc14c81ad0f69 0x1ec08447b5830e 0x1a8461f41018202) (w 0x4dc4d480c2987f 0x25c032812d024a 0x30fc0718a110212 0x40436c81510cce))) (q (q (w 0x1a2c2ae82d514aa 0x52a080cbfd029e 0x3225fec4590162 0x30fe058814b078a) (w 0x311e27f83430945 0x1e42fbc5f702ad 0xc945b481d51692 0xaec18781ad0642)) (q (w 0x166c2a6856f0572 0x99c2ad8bdf0a02 0xa5c61183209893 0x1ed43488c4905de) (w 0x1a0c342869904ce 0x29542ad86870d2a 0x1a2c2ae82d50202 0xd545f34c2381c6))))) (q (q (q (q (w 0x1a6413384190642 0x1a540b982970a7a 0x404342868715ce 0x31243484c239846) (w 0x1a0c34286870f6a 0x94a3dac55b0d2a 0x244104851d038a 0x25c050809f12f2)) (q (w 0x4940918139026e 0x3dc32e812f0266 0x1a6434187b501f2 0xb5461182ef02ba) (w 0x40452a868f0aba 0x132435d40918d16 0x7041648b808203 0x38c4da8c08826f))) (q (q (w 0x1134512856f0382 0x17c38a468b8b32 0x6aa3dac4c91746 0x7b60f68aad044a) (w 0xadc0f6821f16b1 0x15440be84850b36 0xb2409b87b50a92 0x7b60e0855b0992)) (q (w 0x2440f685b50d15 0x20ac42a82be83db 0x7ba345c29704f6 0x54c345485586ea) (w 0x822345c1c10ab6 0xbbc3454a258482 0x2d620f6c09103da 0x19c435a8b6514b6)))) (q (q (q (w 0x38c2a882b71732 0x13241648b810f6a 0x7042ad81ed0e7a 0x1f5437c41ed8122) (w 0x7b4345c6ef02a6 0x295612d8c2683db 0x228a080c5af0201 0x153425e8715134a)) (q (w 0x7042ad85991832 0x12141f887189703 0x58c51384790a92 0x26c13789e09747) (w 0x2e8c5c383f11006 0xbbc42b867d02c6 0xfc45c349e19702 0x27825d1c5bf172e))) (q (q (w 0x278608087630d96 0x2a560e0855b1529 0x121438c83450811 0x2dec54a85490a9e) (w 0x278608089e101f2 0x14aa611c15d0d5d 0x2e8c3d64c4987be 0x2bc18b81630d96)) (q (w 0x25c04380c09747 0x9bc0578ba316f6 0x19f40b188030616 0x1d8c61182ef10ae) (w 0x40436589e1098e 0x4c2a18a9493c3 0x1c44254c4b8382 0x1d6c61285c3189b))))))) (q (q (q (q (q (q (w 0x301c33e4c258e36 0x15242a882ed0d3e 0x7ec26f42ed8d96 0x235c1b088a306ea) (w 0x1c7417684bd0e2a 0x2e540ae88731896 0xbb608081c10ab6 0x11bc2a8889917f1)) (q (w 0x2d642df82bf17fa 0x312c38e869f0102 0x1b2c0e0855b10e6 0x1a9c3b544df82c6) (w 0x57454a8549090a 0x19f2176c2ed01f2 0x137e3b1885709be 0x1f64260476b8202))) (q (q (w 0x11c41c188990a42 0x12142cd84050a0e 0x296c04385490a9e 0x1dac07c8b7b152a) (w 0xbb442b867d02c6 0xbb608087630382 0x137a3b5c8250979 0x137e08082ed05de)) (q (w 0x101423888991005 0x2dec54a80870a9e 0x19f40b184df01f2 0x1b2c17682ef10ae) (w 0x2e3a176c1010ec6 0x4cc5a48123013e 0x9601285c3025e 0x2f7c2df846f172d)))) (q (q (q (w 0x19f4237c69f0152 0x1c7461284df82a2 0x1d6c07280e7004a 0x5743b186cb0e36) (w 0x3022012c10110e6 0x4cc2cd809f16b2 0x137c0834b958d4e 0x21cc0128b950e3a)) (q (w 0x131c36581c102ba 0x11bc38e40258202 0x1b2c0e08873172a 0x19f40b184c70202) (w 0x4043b1802510ae 0x166c01d8a9c804b 0x11be0ae86a70266 0x404263802516f6))) (q (q (w 0x200c1858ba2804b 0xbbc42b867d0d96 0x137e0808763004a 0x2dec5d1c08715f5) (w 0xbbc42b867d09be 0x1d8c37d82ed004a 0x2440f689e10202 0x43412a89e8804b)) (q (w 0xc642d44101864e 0x93c60480e3020e 0x12f438a850b1146 0x156c2cc8c190ade) (w 0x21fc5c041ed8382 0xa5c29e8c190e2a 0x21c5b241ed83da 0x200c13789a503de))))) (q (q (q (q (w 0x54c0a886b50ce2 0xa6c13d817f0202 0x7040f682ef052e 0xbb613185ea83db) (w 0x4020f6c1ed0d15 0x2bec3384101855e 0x12140cf881a855f 0x21fe2ae85b489bf)) (q (w 0x7b6048802503da 0x142c2608777108d 0x14d43b785a7061e 0x211e2ad844d182e) (w 0x289a4f0c26f118d 0x4c42cd81410a92 0x6ac111822513d3 0x11bc192825503de))) (q (q (w 0x156c15f8bab061e 0x21520d5c15d0382 0xa6438a817f079a 0x70413d85510eee) (w 0xbbc03281ab10ab 0x41c08680e30202 0xe744cd41018382 0x21145b48491091e)) (q (w 0x6ae29b853b051e 0x2e6c551824d07c1 0x2b5c2de860f0a2a 0x22cc17881ab0d66) (w 0xc821f0c0e701ca 0xf8607383e114aa 0x1a7c273848f0ce5 0x289c2a483370b36)))) (q (q (q (w 0x14ec1478845088a 0x19dc33583e094ab 0x1daa335c6730cf6 0x88c2cd80cb0a92) (w 0x7042ad81ef044a 0x21cc19b476b84e2 0x296c3b58081152a 0xf8435c476b8382)) (q (w 0x296e35586c30d92 0x2694335876b16b2 0x156c15f8bab061e 0x8744f4476b8382) (w 0x295414c421d843e 0x8740f7817f0536 0x704187887308de 0x27a65d684bc843b))) (q (q (w 0x19410e8b5902fa 0x26945d5876b0212 0x8762ad81c1057e 0x154442a88d71529) (w 0x296c401476b8ab6 0x9540f780650212 0xbbc14d832102fe 0x26945d5821d061e)) (q (w 0x1dac2ad81c1057e 0xcdc1998714843b 0x215426f846e90ab 0x27a252ac0f701f2) (w 0x7042ad817d0406 0x2d640cb81f093d3 0x3e407b88550562 0x13041228802832f)))))) (q (q (q (q (q (w 0x5fc20c81ef069a 0xbbc14b829b0a7a 0x38c084806514aa 0x7c64f481c1043a) (w 0x7c210ecc1b159d 0x406080814f02a2 0x1c5442483a70811 0x26942a88553155e)) (q (w 0x2e04185880316b2 0x2bec33441f18d4a 0x4240a8866d00ca 0x38c41580f901ee) (w 0x19b434f86689057 0xc3c5ac846f0dc2 0x7042ad82bf1756 0x295643986f90d4a))) (q (q (w 0x11ac3bf83a70805 0x15442a9859b144e 0x29560ae8a550a9a 0x154c513846b0809) (w 0x164c18589750aa2 0x7c4352815d14aa 0x6aa080c1011056 0x6ae14d829904fa)) (q (w 0x4060f681010121 0xafc4d287831471 0x247c55741ed8ab6 0x1b220f8c54d0aa6) (w 0x7c40f686b5109a 0x197a0f6c55d0b6a 0x54c0a88065055e 0x3e407b81070212)))) (q (q (q (w 0x10940e081ed01c6 0x2cac09841ed8aba 0x79c0f488030132 0xafc15d89a516b2) (w 0x720f8c1c10ab6 0x2fcc2bd866306c2 0x2cf2157c8030b32 0x28c00e459382ba)) (q (w 0x1634331822d06c2 0x8c15785930af6 0x21cc40181f108de 0xc544d284c702ba) (w 0x2d6415d81e703ca 0x70415f830f180e 0x2d2461341e58ab6 0x96c28a823c855f))) (q (q (w 0x173c0db80a5055e 0x2962e185bd0c0e 0xc743318a7d0a61 0x106414b834d06ce) (w 0x6de05283fb04fe 0x42423880c70cd5 0x4c40328403027a 0x141411581eb0696)) (q (w 0xc3c1548b59043e 0x16fa09ec15d0aa6 0x5742358471125a 0x16c059893683d7) (w 0x7ac0a58023016a 0x4f415a81e703d2 0xa2c2a881c10ab6 0x279c201846b02ba))))) (q (q (q (q (w 0x11bc6038553098e 0xbbc0bf859b0b32 0x9ec2a682970532 0x130a09ec4c703ca) (w 0xd341b3831d127e 0xfec13f8419052e 0x4240c7806b014a 0xc3c1f081ab020e)) (q (w 0xafc60383c11166 0x1aac36186c90d72 0x129c09e817b02fa 0x131c0e0855b039a) (w 0xc7433187f0827b 0x106414b834d06ce 0x129c05283fb04fe 0xc6461341e58782))) (q (q (w 0x1ac0db81eb8626 0x198a0dbc3c100e2 0xccc2aa806b03d6 0xcdc19a863d0c8a) (w 0x19dc1178c40843f 0x2bec17788030ce6 0x7042ad821f08de 0x1940a880f701f2)) (q (w 0x1b240db86b8843f 0x54408484a70d86 0x1ac0f241b7820e 0x11bc324863d0c8a) (w 0xa6417783190052 0x6dc10f827b052e 0x41c0848a3502a2 0x4f407180f901ee)))) (q (q (q (w 0x2440e084c7039a 0x100c23585be827b 0x166433689e70d3e 0x58c352846f0b36) (w 0x4a406041b790e6 0x9bc057814303d2 0x6dc40183170f5a 0x131c0f8854d0aa6)) (q (w 0x2bea0dbc1630d4a 0x3dc084866d00ca 0x6de0db80e301f2 0x87e19182ed064d) (w 0x4f460381b70cd1 0x24426381ed0122 0xe82012c0250202 0x406275833b07be))) (q (q (w 0x312209ec3f90861 0x6de126838109d6 0x63c359833f0f41 0x1428a81b683db) (w 0xa6c13f818d0b8e 0x123431541b7852e 0x8ae20b889107f2 0x2f8211ec44d0782)) (q (w 0xc6429b827f16d2 0x1242176c29b0532 0x46c09e43378056 0x18c4313899b0886) (w 0x14c45a483df0bda 0xc742cd84e71736 0x160417782f705e2 0x87c0fa8b488237)))))))))) (q (q (q (q (w 0xe862e1813d979a 0xefc4cd895106d5 0x23ec28a84eb0916 0x794218ca5d07d2) (w 0x6dc17782f1063a 0x22cc0f681eb05da 0x3e44d241e58782 0x2a7c54a876b0887)) (q (w 0x55a282c485098e 0x12342c6c6190bea 0x19c20d841908a2 0xf040b981e506aa) (w 0x10bc2f3811e80cf 0xfec06b85f1082e 0xc7421880a502ae 0xbb40db828f05e2))) (q (q (w 0x22cc1e0817303d6 0xfa42c640a583da 0x10641b78451091a 0x19c05283550836) (w 0x129c1e085050d22 0x70434a8173039a 0x105a033c69908ba 0xfec13f80d717f6)) (q (w 0xf040db85c305e2 0x189a052c1ed0bda 0x106c20c8451091a 0x141434880a506aa) (w 0x1a540b983c1027a 0x9434380670d32 0x2e3c0fc40678122 0x7c42f8869f0512)))) (q (q (q (w 0x2e5433081570cba 0xc740d5843110e6 0x5cc17782f10632 0x53c0e086950d06) (w 0x1a6428286911166 0x122c228835a814b 0x12c5b584150676 0xa5c14d81b70a7a)) (q (w 0x79645981ed0782 0xafc42a869f16b1 0x1dac4398b950cc2 0xc7405281ab0862) (w 0x79417782f10632 0x5cc28286911166 0x7042ad86950d06 0x117434c814f01c6))) (w 0x189c1ef85e8814b 0xd5c41308a2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,53332488675353),(5,14563614787),(6,1139548160047562914),(7,1040433780048076967),(8,25994340330651076257693700),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,76473081297118850762088468),(25,7674638256168252850309),(31,882795696649994373),(44,1652879341253935148),(46,67627347927078),(48,279808000370424893023302664236),(51,626467483646330728604743417876),(58,216195324518277137),(71,92369178460297),(72,76473081297127651217694740),(82,344404141346328644968060621604520372396052),(85,8523251547149223862359),(89,1108012517094187151),(92,113260906021007),(106,20771337609745775615891122542405337132),(112,84030527453283572114432018),(118,122056529354899),(128,508962289404715020),(138,9076770962951627808903),(141,2821384568758540379458440075287640211754065938),(142,62129319755838),(147,8191210156570895892622),(154,14966513804),(155,136904701190294),(158,1819516378978623520),(166,22542136057878),(182,436896998047211552),(183,53330340872217),(184,76171403451734880096239771),(185,548888),(186,222108194734179),(200,15089670863666976956420),(201,88255274419400942389723140),(203,70126220793690994378989704),(208,101167217877125),(211,810742502202318980),(212,1026915284316102788),(213,8214655695968065907621125023088663),(215,2150190453584585897409895756611588),(217,1324083581899038726),(218,1324114368627277863),(219,153825244167947130732904389937327383822340),(220,1324114368627269638),(222,108099036849946628),(229,1035923583082487942),(231,4058770141607484596265),(236,238717171012993045),(237,126455716831369),(238,62125158727705),(240,55531914371117),(242,2292174759029554234533094445211668),(245,262473816140699861310733713414),(246,55528894136325),(252,1769972931565568044),(256,62129319952422),(259,6789163015433339715717),(260,102266259734690),(265,51132458647620),(270,127008962502825),(271,1819516378978680864),(275,999888188054118550),(277,2292174759029812583535615030771716),(281,8187682863),(286,279806489139394929686701326340),(289,68009752131199995640807559),(294,7382720599),(303,14610330271413866733609),(304,32988368936977),(313,8389492796),(315,1031423831812808851),(316,68726255394893),(320,1040435979473961110),(342,633901773859724332174046150816),(343,1000287592003346619396503273478),(346,104465954029718),(350,1107989974287294614),(360,1121499673456427161),(364,548905),(365,32038858743756181790359570),(366,279256166205636634),(369,1135011022027194523),(372,1108009767241474203),(373,563017031214342189),(390,9187586561773535666329),(404,123708816703633),(407,224307217989731),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,454917440850173957),(416,1459221259950268420),(421,125358017388676),(431,12027736550504854511622),(433,15436726471),(434,9187550532977523703905),(442,16040706225),(444,9076843046387410387110),(448,15053020595190753755202),(451,563003284902903825),(452,932334193106534532),(454,2435078315666797805572),(455,56631426015279),(456,119860593524899),(459,123709555146905),(464,279806487847924655903637291012),(472,972865490711134217),(477,4058707082415199346758),(479,1842030525603495980),(480,7584014415),(484,8191295734861366821014),(493,123314603042287727034376258),(496,18777495625970108289304116894562967572),(497,62128917299292),(501,62128917299217),(515,14497120435),(534,441403896880578610),(538,137453853434066),(544,1567320846287716433),(545,127005539819655),(567,1139536065151336581),(577,16913375373),(580,33551713339422674849775653),(585,8412530502476195242009),(588,1049447026616762533),(604,1769555),(608,1071984270166769830),(618,53330475032593),(623,1044962122512277637),(624,6789077426147014008871),(625,118757524643975),(626,17614319690372888063741565640026431525),(630,279807395833728110513388732462),(636,13429734148748914294828),(637,37480832969660160073408558),(638,110016271317446433922424869),(642,1040457419345797140),(643,130307430383788),(644,138554371571884),(648,68727060865077),(653,13503521126143398363182),(655,16040902862),(656,16040706222),(673,1139535511435870358),(690,563003286044237904),(693,9298280544711793377433),(694,9187586560124268249257),(698,68726724984891),(703,138555311210682),(705,1040435979876712614),(706,563017031214809165),(715,828731057825914967),(731,1751936540138848260),(732,828761849185288354),(733,1769950938648330244),(734,1787965337157812228),(735,8191129076934129139857),(736,1751958533056086060),(737,1823994134176776196),(738,3318039),(739,1842008532686258180),(740,945855437886111891),(741,3350793),(742,3318029),(744,3350799),(746,3252501),(747,3318037),(748,1071984270167023791),(749,3186967),(750,108099036648620036),(751,3252503),(752,307042076661112988414421516332),(753,262470492037476332793191841836),(754,1841985443277717510),(757,222108462866476),(758,3318043),(763,1824010627857973264),(764,3350817),(765,3252517),(766,2028404386586195586886435954900998),(767,47830903496711),(769,3252519),(770,15053034108739421585474),(772,3350823),(773,1787960941393371154),(774,14352044320389790793794),(775,1783483730447679532),(776,1819512527466643500),(777,51682885550142),(779,14499618272979467206722),(781,391835709247488007),(783,3252549),(784,3318085),(786,3318087),(787,14942340130748496445506),(788,9224493560170953719986),(789,14610298737421724516418),(790,3219805),(791,1126026915603955899),(792,3318109),(794,3318111),(796,463926291520200745),(797,12876304794493026664514),(798,80273342496875),(799,92919471218823),(800,12950091770787864870978),(801,756685010740740136),(802,1026900988382969956),(803,1134987379439861884),(804,80273342496880),(805,277331515939669825596911108140),(809,13540387581146570522690),(811,80273342496854),(812,255045269358210324930184134660),(813,1035908187637710950),(814,684627416702812184),(815,1008886589873487968),(817,1130530513351917630),(822,810728206269186100),(828,62128782958640),(832,20771337619641134942900394858547036164),(836,17181941941),(837,1008905278416388121),(843,6789077419549272883263),(847,95119098388615),(849,83572547723273),(851,130307430252704),(852,14905446625006609309728),(854,486444289657053225),(855,1153060608130121888),(857,454892702778163205),(859,116010826244260),(861,140754200363177),(863,56630687506451),(864,60480052543575),(866,454900949786730537),(867,60480052568151),(870,51682885632070),(874,2150175605558518084890695901233196),(880,62126567923729),(885,2150098844208105591415721020260358),(891,1012666085185398941849200246788),(896,8412544059460740776073),(898,1117012568181407864),(900,887298197302730884),(902,486444289120182308),(903,71335183677961894102401192),(904,123314344702291855880503355),(905,1044962122311188646),(906,1044962122311188649),(908,1153060609606844620),(910,1116972980930379896),(912,140754468765912),(917,68725785616455),(924,1013428675763445896),(930,68725315878991),(935,1139536062198382752),(940,68727664844845),(942,68727060865041),(944,10847144905045612494854),(948,56631157776466),(950,8389378110),(951,6308913214),(952,2048766033420227578026672261546020),(953,56631157776406),(954,563003286044123168),(955,1071984270166614182),(956,67077793439806),(957,1794264),(958,17593863946257),(959,1013432525396541492),(960,51682885394454),(961,2056408),(962,140754468831448),(963,84122774044758),(964,60480052568134),(965,936832844864536709),(966,1013428673683046536),(967,60479448473622),(968,60479448473670),(969,972878684850667656),(970,855768601864618126),(971,135802304004277),(972,101165338640520),(973,8302034716959037333646),(974,103366442524819),(975,104464947290247),(977,1026940575633997924),(978,1026944422246678681),(979,101715093651496),(980,1071984270166769833),(981,16980050101),(982,855785096015585430),(983,4990047236500270353052937391177878),(984,6510305342),(985,116010826121366),(986,1121523315976249495),(987,62129319952446),(988,51682885484566),(989,279806489176306413539254599700),(990,563012082607030325),(991,62126568054816),(992,8389361724),(993,136901613223960),(994,454896551270432809),(995,123160269275291),(996,8265037665812069138574),(997,53330340872209),(998,62128917020689),(999,563000534983155732),(1000,53332153090118),(1001,62128917299232),(1002,62128917241888),(1003,2271904730338006202848682145497134),(1004,13826056326),(1005,67707446749695258907492488),(1006,53332152991766),(1007,563003286044147789),(1008,6510329873),(1009,88517196365904),(1010,1324083581899038729),(1011,609136625549358410579149946928),(1012,9298203974172413624516),(1013,1139514621721690274),(1014,136901614051380),(1015,508962286787174438),(1016,9335178504565552709680),(1017,68727664902197),(1018,9298203974172413624453),(1019,563012082606932009),(1020,11990861078954968186946),(1021,67627213692964),(1022,12349513892),(1023,62129655382057),(1024,101167217918013),(1025,139100905914530),(1026,423386199231766547),(1027,1107986675550929046),(1028,16711647413),(1029,10847149439983603220503),(1030,16845094974),(1031,1121490876557967510),(1032,563012082338471968),(1033,391858250309730311),(1034,68723033899040),(1035,62125158744072),(1036,1121531562716233881),(1037,1044961022799282309),(1038,508960088904769561),(1039,43985163067417),(1040,68727664943149),(1041,563012079385387040),(1042,16040730798),(1043,38487470710809),(1044,4501510013224797978668),(1046,563017029805252677),(1047,1035926876180766772),(1048,62129320009815),(1049,125906430894253),(1050,16711590052),(1051,62128917102660),(1052,56630687973398),(1053,103915996954786),(1054,756695457309204614),(1055,101167217918125),(1056,103364831617157),(1057,77380587552799686726713506),(1058,6308741171),(1059,1044962118283829335),(1060,1013422079700615318),(1061,238708374114467845),(1062,62128917241881),(1063,454892702174330888),(1064,12617777299),(1065,563012079385313297),(1066,70126220694607953212260484),(1067,62126433706001),(1068,7674638263316085088398),(1069,53332488675360),(1070,1107989974287040563),(1071,15369699461),(1072,62126433837088),(1073,22542136057876),(1074,16712007833),(1075,454892702174330905),(1076,92365487071272),(1077,137455464104083),(1078,2150175606767665287957705822248969),(1079,11946606739),(1080,14094090387),(1081,1228947),(1082,1121531562716111001),(1083,1769619),(1084,14698381472),(1085,68726725271643),(1086,32988100558865),(1087,17248813177),(1088,67077793366063),(1089,1153058409308528856),(1090,2292174755705008275632159359090732),(1091,1153058410315186401),(1092,26391030841369),(1093,1044961022799618212),(1094,1769541),(1095,59380406312996),(1096,14647138180723541983236),(1097,139104932864184),(1098,495452589698629654),(1099,62127104729096),(1100,7674633757517434462344),(1101,67077793439838),(1102,1121523316177813670),(1103,60480388161616),(1104,60480052568102),(1105,16040648878),(1106,103365704196256),(1107,33551491928950896100589612),(1108,91816133902423),(1109,563012082741321764),(1110,62129320009766),(1111,62129655382033),(1112,65288783476248604302188677),(1113,55528894341140),(1114,8389509214),(1115,563017031214735420),(1116,9076870067985174544455),(1117,563012082741321808),(1118,12818817118),(1119,1107986675348594711),(1120,1121523316177961144),(1121,62126970511368),(1122,62126970707985),(1123,1071953480082833553),(1124,9076843046387410321479),(1125,127005942497455),(1126,116004315774998),(1127,115455499714596),(1128,1139506374780403872),(1129,16980025497),(1130,7517036615),(1131,9076843046387410083975),(1132,68727060881502),(1133,8389492828),(1134,43985028849681),(1135,1040432680938946695),(1136,60480052453414),(1137,7969714099905612619909),(1138,1031425481885761669),(1139,1108016912322150575),(1140,1107985025880760470),(1141,62129319575569),(1142,1040435979876712623),(1143,1040435979876737174),(1144,8389492795),(1145,6788910782514165637202),(1146,62129655570480),(1147,9664077865),(1148,999900284091367574),(1149,62129655119889),(1150,103365167284357),(1151,56631627399206),(1152,56631627538470),(1153,9334899240156768485456),(1154,454892702778204165),(1155,83572548050968),(1156,1153045214161739871),(1157,1153045214162182304),(1158,136903694483609),(1159,8389509182),(1160,125355601207437),(1161,126455917699124),(1162,62126567981073),(1163,7584178217),(1164,12148088965),(1165,950367834143244420),(1166,118758128533636),(1168,810732055700734004),(1169,14610330274165867102252),(1170,1720389),(1171,4612194978515151822873),(1172,563012082606710825),(1173,62127776063527),(1175,62128917282841),(1176,62128917086216),(1177,130307430383781),(1178,91812442480676),(1179,74357461319988526829650086),(1180,1139536612424048813),(1181,7584178224),(1182,283753167957860360),(1184,75319768064036),(1185,8191210140627239051399),(1186,1026918033095172228),(1187,37480611536681379444654146),(1188,26391030824985),(1189,62129320009798),(1190,508962289739964441),(1191,32040297616812779986280454),(1193,7584178256),(1194,62129655570512),(1195,563012082607079492),(1196,16912310332),(1197,68727060865084),(1198,15302434957),(1199,125358419968160),(1200,8389484636),(1201,68725651243067),(1202,1026924081281564832),(1203,8412224257701534048281),(1204,12617949348),(1205,307042983687519092713074475052),(1206,8389091360),(1207,307042983687519092713074475057),(1208,127008962560169),(1209,2435204416456364179460),(1210,76473265994257468210036886),(1211,7181475876),(1212,981897982155882520),(1213,1819512527466668073),(1214,9335097462319832539309),(1215,8389361723),(1216,815177923584851993),(1217,12617949353),(1218,56631425687559),(1219,56631627227183),(1220,59380540940324),(1221,59380540940356),(1222,22542538801177),(1223,68727664771117),(1224,876638),(1225,770107),(1226,56631627014151),(1227,140754468946029),(1228,67076719501344),(1229,262472003526792244406432153644),(1230,16980025508),(1231,53331616120840),(1232,119860593524822),(1233,108312969494662),(1234,127005539819670),(1235,22542538678277),(1236,1013429776952729733),(1237,454889953395154949),(1238,3221610528),(1239,91812442480648),(1240,90712930852872),(1241,9076838520244573225095),(1242,12818792542),(1243,14610325770565971460142),(1244,7181475908),(1245,7382483003),(1246,2271899778577775274351287710793772),(1247,15053047628335000698926),(1248,43985028849689),(1249,262471701406026817888745537580),(1250,99516138307731),(1251,56631627382820),(1252,563017029805285453),(1253,16040018014),(1254,68723637919792),(1255,1026940575633998021),(1256,14942340134597927993410),(1257,14610298741271156064322),(1258,53332622827552),(1259,103366442524835),(1260,9445872500154570113136),(1261,68726725247067),(1262,68722698330144),(1263,112712559624337),(1264,1071952929924366481),(1265,1026922432013565992),(1266,68726255534157),(1268,127558852354211),(1269,56631426162767),(1270,1153060609606647981),(1271,9150566960191495512184),(1272,1859780),(1273,101166210342935),(1274,626472922299831909709131350040),(1275,563012083211083824),(1276,139104932864153),(1277,1044961018638082117),(1278,7268773850052505419816),(1279,855785096015429767),(1280,62129319985231),(1281,972878685320454279),(1282,8412544059460740776068),(1283,6788865741569619705919),(1284,68723436593188),(1285,127006747852975),(1286,68727060865116),(1287,1121526065091354820),(1288,92369111253032),(1289,1121523316177813639),(1290,9187519006122944765993),(1291,77380439942792452984569952),(1292,53332622811168),(1293,2150168177918503742550628370685956),(1294,62126970576913),(1295,1035925232349929606),(1296,563003285842878496),(1297,136904567357609),(1298,860289795288826018),(1299,70126220951346118864928918),(1300,15101214873),(1301,7584096323),(1302,136903760986136),(1303,1013431975908999321),(1304,8301967182757513920662),(1305,6510272579),(1306,5839020054),(1307,548872),(1309,16711950546),(1310,828755250437603473),(1311,15033098307),(1312,68723033915428),(1313,138001058545758),(1314,140752589668568),(1315,6308945987),(1316,9445872513349582520531),(1317,139100905914480),(1318,15435948111),(1319,1040457421158785193),(1320,101166211080255),(1321,136903761199128),(1323,1153045214162190489),(1324,123709958062288),(1326,7584202769),(1327,138554371571901),(1328,7584145475),(1329,62129789599785),(1330,26391030702085),(1331,136904768684185),(1332,1107986674544197779),(1333,1013428675763445910),(1334,8449626711987856973988),(1335,1040432680939102358),(1336,11878776892),(1337,563000534513369133),(1338,262463237744553761983627837444),(1339,828746454143213704),(1340,19948973304261589440970756),(1341,53332153090070),(1343,2089330845372795292462036887445508),(1344,16980025513),(1345,18611443528643608144297874386730500100),(1346,101166815166614),(1347,101166815191190),(1348,59928753053766),(1349,122603734704231),(1350,68726859505751),(1351,1135008823070654488),(1352,9076843046387410321542),(1353,828755250907390087),(1354,1044962122310951046),(1355,136904768684201),(1356,136904701575337),(1357,8781695141205238923414),(1358,2056388),(1359,127008962363561),(1360,32038674249289998237229062),(1362,62129789739056),(1363,60479649800254),(1364,2150158273491163044394182490865668),(1365,454892702778335252),(1366,8560118009301034123397),(1367,140754468831411),(1368,15906218144),(1369,32040076413534073967444034),(1370,67077793480783),(1371,7181320242),(1372,55528894382125),(1373,9334912788343341523106),(1374,119687567288493311217205314),(1375,110621214004751793209720892),(1376,68727060881470),(1377,9076870067985173766183),(1378,454892702644117512),(1379,454892702644117529),(1380,14462706743492684611590),(1381,9076870067985174806567),(1382,1010196855158174857030877593632),(1383,130857387729065),(1384,68725987008574),(1385,29140078329876),(1386,83019436843090),(1387,15089828501747556081668),(1388,309519165997544756919495245870),(1389,136354475950232),(1390,56630687957060),(1391,68726724976693),(1392,589329282504707858800415850583),(1393,91812442480665),(1394,508967237945319486),(1395,29140078370836),(1396,549493036447842323),(1397,1062975421308764293),(1398,1040433780048060578),(1399,67077122302031),(1400,12148048025),(1401,2535563670948496279326199804018734),(1402,30225949706249592599789572),(1403,2150185499406392676243147325759494),(1404,62129319895102),(1405,9334813692656918528133),(1406,490917101146767368),(1407,8449369985366338248849),(1408,62129319895062),(1409,6912958551),(1410,56631157776446),(1411,2150190453584401461496005454520324),(1412,53330475089945),(1413,7305658333200229924999),(1414,238717171281231877),(1415,90712930852889),(1416,1153045213624926303),(1417,10738565181),(1418,55528357437448),(1419,147),(1420,463926292795170823),(1421,53331481591816),(1422,1071983720075411622),(1423,901179),(1424,6308732987),(1425,626472621802645713642883121272),(1426,34088417624109),(1427,135252682408099),(1428,2150158270771006118243477641109550),(1430,68727060545581),(1431,14647106646730057334788),(1432,47833319546887),(1433,626467786025566774630070681732),(1434,1134991228871409788),(1435,981897982156111924),(1436,104465954054279),(1437,8388993063),(1438,1139548159980568736),(1439,1139536065151279272),(1440,1035947774888738918),(1441,43985162870791),(1442,43985162919943),(1443,2028404387190916764624879892971526),(1444,1819512527668027438),(1445,12349513891),(1446,9335178526560819085457),(1447,68723637968928),(1448,20605326119331164229889256190315462700),(1449,6494042131851214160008),(1450,8449419526606472929332),(1451,1139506374109298833),(1452,12819202210),(1453,2023640),(1454,8302034751047723122833),(1455,1842045369547112454),(1456,1040432680334966931),(1457,1040431031470203030),(1458,123155436830816),(1459,9298276029567159894176),(1460,67077793103919),(1461,47834259292167),(1462,51132458631176),(1463,490925348289396781),(1464,1819522976518586421),(1465,8187772975),(1466,62129655119919),(1467,828755251108692070),(1468,10939727924),(1469,136349576364152),(1470,9187519004477435986054),(1471,74357498236005667568992422),(1472,77380587552799683975127190),(1473,9335097462319832473769),(1474,9150598490336890331256),(1475,1117016417612955768),(1476,1153060608197116066),(1477,76170886956420411942076580),(1478,828761848916770978),(1480,9334881263145949929634),(1481,8191210156570828718221),(1482,626466575586843911286030516357),(1483,70427603671345663134802062),(1484,1677901841),(1485,7584186415),(1486,47830433693703),(1487,1044962114592628775),(1488,2150158273491163044391430960373764),(1489,1139503624591908997),(1490,828755250437603461),(1491,138548599619708),(1492,74959046177398833338679416),(1495,9335183032362221281449),(1496,626473226892744838157574832248),(1497,32038969473756369778688004),(1498,62126433869856),(1499,9445872501801018998944),(1500,135252279730326),(1501,7584145425),(1502,508966136889974817),(1503,495452589698260999),(1504,1153060609606402210),(1505,13826056335),(1506,9335092936727154016418),(1507,127005942448278),(1508,8818381432432241025160),(1509,215426351327753424556980846596),(1511,9335178526561893056684),(1512,1031419983522193510),(1513,1139537712002687138),(1514,71335183677961894102442152),(1515,1107989973884518553),(1516,36876037950913222093062188),(1517,118757994471560),(1518,5192923326320926995807612074983574),(1519,1040432680536391830),(1521,1153060609606852813),(1522,633901773380113489854272471208),(1523,2150098845115058242068922226606086),(1524,307042076661112990063823175724),(1525,184665178586136583),(1526,53329065615380),(1527,1153060609606844625),(1528,20605326119331164229889256190315429929),(1530,108307734142983),(1531,9076870068535266394318),(1534,8301967182756507205777),(1535,1062963875027648657),(1536,270245118056177705),(1537,122105418752059091603234853),(1538,135252279582870),(1539,1677885457),(1540,138001461330070),(1541,508967235126427693),(1542,140752589668560),(1543,9445746397715132317841),(1544,1842034377115516977),(1545,1076487317890654342),(1546,1153045214363582624),(1547,8560329672981129912402),(1550,247607957310054215329660420102),(1551,53327991832584),(1552,29139474219027),(1553,1153060608130425020),(1555,262473816140686350512724017158),(1556,423386199231766535),(1557,1819512527600844832),(1558,436900846740561952),(1559,1324114368627269641),(1560,9445872503453977469090),(1561,18777495628450220752054251208222973972),(1562,1139547611433074913),(1563,9335160514356769063008),(1564,77380587516739549129375840),(1565,76473634933670026328965216),(1566,1153060608130375884),(1567,62568921720526574835605640),(1569,810730955048255540),(1570,88859811116179601865359365),(1571,1139536614974398628),(1574,29139205824517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695339,get4 s2695339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c20f8c0811615 0x297413589150912 0xd340f88661120e 0x9fc14c81ab082a) (w 0x197402080e907f6 0xbbc0ae8873172a 0x5cc282869103ca 0xf0407181c10d06)) (q (w 0x1a5434c813d0b8a 0x943438091014a 0x1acc11e406780ce 0x131c3c086990d22) (w 0x1a540b98847089a 0xc743f840a58382 0x9f414b41ab85de 0x296052868e847b))) (q (q (w 0x79418c880d0355 0x1a6434883e50fa6 0x5cc423844d098e 0x1a3c05281c10d2a) (w 0x94343809100ce 0x130c2a88582804b 0x1dbc1a6850b061e 0x156c20b841b0f1e)) (q (w 0x142c45c841480cf 0x30d2048c5ad0ede 0x26a41a540a58aae 0x6ae1d183c307ea) (w 0x165438c83a51819 0xbb628e84c283cb 0x3c4e783c70985 0x11e418583a30356)))) (q (q (q (w 0x152c2bd84090d5e 0x1abc5f783030a92 0x6ae2ad815d08f2 0x289a18ec01d0fb1) (w 0x12144b88a9500be 0xf3418e435b898e 0x3c1a184bf097a 0x152c2be857b0812)) (q (w 0xc7626384850a82 0x104e0d5815d06b5 0x1094390442f888a 0x2e040938bdc8863) (w 0x2a7c10e8b6504a2 0x10c426384df159e 0x49e222842f0d6a 0x15342b789cb15c1))) (q (q (w 0x9462b789b50a92 0x15142a98141057d 0xeac2048135025a 0x9442ca8719074e) (w 0x1abc1858303001e 0x6ae39081ab08da 0x2b3c1a6850b0f21 0x6ae0d5842f92e2)) (q (w 0x49c0d5842f0861 0x1b143508bc4824f 0x2eda0d5cc2305de 0x6ac35c88cb02ba) (w 0x152c2a684090672 0x232c5c441e583ca 0x12364e084898d42 0xce40ae847907aa))))) (q (q (q (q (w 0x14162a5854d0812 0x183c295822f1495 0x60429f85790b3e 0xd043b083770522) (w 0x16f430e860102ea 0xd542db85bb0b86 0x1224246881f00f6 0x374253855307ee)) (q (w 0x210a244c48701b6 0xce424a848d02f6 0x139c2cc84890812 0x11e41ea85050b2a) (w 0x2914005844502ba 0x7ec5914489888a 0x12363658b8902ba 0x122622281e50912))) (q (q (w 0x152c2bd89cf0811 0x164e0c3870c8b1b 0x922cfc26503ad 0x19a244c2d50912) (w 0x200c5e381c501c6 0x25d22e7c30b0d42 0xea40d581350d72 0x16342c884090672)) (q (w 0x1abc185854b0a9a 0x6ae22c872108da 0x1c641d58135178d 0x1abc18581ab0b2a) (w 0x6ae0f2872108da 0x3f429f85790d51 0x1d8420b82910302 0x1024300817507ee)))) (q (q (q (w 0xd5419c85bb0b86 0x129c03d86cd1382 0xf544c880db01ba 0x29142e784790016) (w 0x121c282859902ba 0x7401083308017 0x5d61a483430722 0x105c1c880e317bd)) (q (w 0x152c1fb8be313da 0x116422b81750812 0x2e0d5848d0016 0x2a0d5c3350811) (w 0x2e01282d50912 0x217c0d68b650f65 0x109444484050e42 0xe820f2c73b04ce))) (q (q (w 0x36c06e810300d2 0x2c0f286d880d3 0x10c2005c12705aa 0x11740e08847098e) (w 0x7960e08846824f 0x2f02236c1270015 0x113412880ab062e 0x123622e84308913)) (q (w 0x232c60b81790019 0x152c2a983f7092a 0x1094202840b0f0a 0x10c2246c45d091a) (w 0x117424481c51712 0x38c1858bc68863 0x122612880670b32 0x2c23682d50919)))))) (q (q (q (q (q (w 0x130c4ae89f08017 0x2c405487d90a42 0x7042ad8b970196 0xdc2236c1e703d2) (w 0x12361ea8471111a 0xce41a689f10e29 0x27c2282c37106de 0xd5454a836d0672)) (q (w 0xf7c1c085c70082 0x3f41d045058a0a 0x153606d80dd01ce 0xdc41b7833b1551) (w 0x42c03585c28af3 0xd2c54e458d827a 0x4cc051859b0b23 0x200c468846f0d4e))) (q (q (w 0xd5402745cf82ba 0x18242e380a7036a 0x15e41ef83810ba2 0x73411788990ce6) (w 0x11b433285ce809f 0x129c28281e9009e 0xc6c2d440a782ba 0x6d626e84d91276)) (q (w 0x6d4053c48d014d 0x5741ad845308a2 0x3dc42a446d888a 0xcc5cb80810a0b) (w 0x2bc13788990b7e 0x1b2433d85cf03f6 0x54451a848d08da 0x36c06e80fd0206)))) (q (q (q (w 0x11b60ae844506b6 0x1d0c4dc83690a55 0x170c09e84d709b2 0xa444bb436980d6) (w 0x103c2a68ab70e86 0x36c06e83690216 0x28dc07f8a34881f 0x1922207c40f0ba3)) (q (w 0x16fc07c80f715f6 0x1b2403280770cf6 0x150c059814a8bcf 0x179c2f4c10b01c6) (w 0x1b242e781fb062e 0x7042ad846d081e 0x11b60ae844506b6 0x29c2e788c70cf5))) (q (q (w 0x130426181e702fa 0xd341dc850b12e2 0x106c3c7832d07f2 0x3f40818151082e) (w 0x7042ad80db01ba 0x28d41b440a79322 0x28dc2a641e78216 0x36c06e81e701fe)) (q (w 0x42c023841a83cf 0x36c06e854d0b86 0x26da196c991027a 0x106c3c788910772) (w 0x9ec55c861086d3 0x38c07389a50b86 0x1d1c2e7822f06d2 0x29c19686c9085e))))) (q (q (q (q (w 0x36c06e84a71326 0x29e2368a471322 0xa2c20480370661 0x232c0278b390aa6) (w 0x57425385cf062e 0x15541aa88cc809f 0x4bc1c0858f0b8e 0x2c9c2bc813907be)) (q (w 0x5ec0be8b770d72 0x6d451a848d009e 0x103c07e810302a2 0x156c06d80dd094e) (w 0x11141ad845308a2 0x226433d404f82ba 0x1024085803702a2 0xa2c071848d0c92))) (q (q (w 0x23e42f38b390aa6 0x173c0fd83171196 0x11141ad804f0d92 0x173a027c0a702ba) (w 0xad45bb81fb043a 0x13c03380e3178e 0x13e0e084a7014e 0x29e081806b0741)) (q (w 0x94005804f0b69 0x3e460984be809f 0x232c47c85510eee 0x18a09cc55b038a) (w 0xd8405a81c901f2 0x2640ba8331011e 0x4cc4288409013e 0x200c468854b0af6)))) (q (q (q (w 0xd24198408f801a 0x154c14580f90812 0x23e04788cb11f2 0xc3c0eb82930641) (w 0x1a84593826700d2 0x173a034c6ab0d86 0x57404784d30272 0x1a603486c8811f)) (q (w 0x154c0ba88cb0b9d 0x116422b84050816 0x1a404fc08f08d6 0xb5401285b50ab6) (w 0x2a0a005c04f0016 0xfe412687b10626 0x13e22683d71436 0x2b22034c26911f5))) (q (q (w 0x18741a040b58b76 0x4d42a989a4836b 0x16541d383ab0812 0x1dfc21782510b9e) (w 0x1a940e08413088a 0x11145718488865b 0xb54368808f04ce 0x2c35286f9065a)) (q (w 0x49c16a8430865b 0x2c19686ef0d4a 0xcb60738bea824f 0x16fc01980811885) (w 0x19a413780af1132 0x1a940818151091a 0x102a1b4c1fb02ba 0xfbc1f88125139e))))))) (q (q (q (q (q (q (w 0x2bc44c814908e2 0x57403280770cd2 0x173c18b83690bd2 0x7040ae855b06b6) (w 0x4d44ba43698d4a 0xea41d3855303f6 0x10bc20584050b9e 0xda4222846b0efe)) (q (w 0xb5404f43698d4a 0x1a9401285b506d2 0x942005c1270016 0xff421a409f838a) (w 0xdc0cb41278af6 0x2df42a889f10b06 0xb240e08b6501f2 0x132405286b5026e))) (q (q (w 0x65e1aa83a0814b 0x2c26481e50149 0x10744418720814b 0x2b1c39943698b5e) (w 0x30ea1d0c267098a 0x15740a782ad158a 0x1ec13386b50aae 0x7640eb42ad8e76)) (q (w 0x153c464841883b3 0x4e42b1840507ee 0xab43388b57038a 0x1ec085814f02a2) (w 0x11141b486b50aae 0x4e61b4873b0742 0x1f1403d83190215 0xd3425d84851876)))) (q (q (q (w 0x1e3c20d876f0a16 0xe8409c8781082e 0xda439d85570aba 0x1c0c2a680248273) (w 0x1cec36c81390e6e 0x4e6052800b06d2 0xcac3718153032d 0xab60a9814c832f)) (q (w 0x264406d80dd032e 0x1f520cbc44d0836 0x13c233432b81fa 0x36c22689911636) (w 0xcac38b804f81ba 0x940cb80fd01fe 0x1bba052c139014a 0x1be41b48139909a))) (q (q (w 0x1642005c0a50016 0x4cc4208b4d0136 0x54c13381d8814b 0xdc061419780f6) (w 0x13b4296403b8076 0xc4c188831b0b4a 0x55c1f48b428657 0x17542db85f306aa)) (q (w 0xe860b980df0ba6 0x29c2047c2d5011d 0x14742cd825305de 0x7ec4bc8507016e) (w 0x266c5a482dc816f 0x198c05b83930c4e 0xcac55c822f062e 0x7041ad86910b9e))))) (q (q (q (q (w 0x11441a68127011e 0x33c20b8419088a 0x941fd827f01a2 0xf0434a868302e6) (w 0x53c00586870d32 0xfe40748416816f 0x17bc30b85db08a2 0x230c1ef81570be2)) (q (w 0x4017802706e2 0x5cc01280b70742 0x1a641e0868f0d2a 0x9ac04a40b78016) (w 0x4042758ab90a62 0x189c21f869107be 0x1114228808f06b6 0xfec13f80cf082e))) (q (q (w 0xf04341817301be 0x4f431885d70b9a 0x2dc0ae86950d32 0x1a3c01286870b02) (w 0xfe420b408f8016 0xf7c313809588a2 0xbc01380e906e2 0x9404780030002)) (q (w 0x4f42e283c102e6 0x1a1c05b86950d32 0x5cc1c640038016 0x14bc2798922811f) (w 0x18ac12f83df0a62 0x33c013808e816f 0xfdc19c84171262 0x1b34202840b06aa)))) (q (q (q (w 0x113422e83e5084a 0x2c01280030d32 0x9e0ad8b568007 0xda434784c903c9) (w 0x106c024881681a3 0x105a074c35500da 0x40604781bd07f6 0x99c532844d01d2)) (q (w 0x344342869903cb 0x9400183690d1e 0x2f9c19040038016 0xe5a068cae7004b) (w 0x12543f3425f858e 0xb762cd80a509ce 0x8c16e82ef0049 0x99c4628ae702f2))) (q (q (w 0x152c31e8643066a 0x9619c83ff0a9e 0xf540ba83d108e9 0x15c1b884d30986) (w 0x724088806511ae 0x102c19c855b01ea 0xdc5ed435b883e 0x5d40798bfc871b)) (q (w 0x1f141908645061e 0x23c16e827f05de 0x23140bc8a650046 0x94321833504ce) (w 0x3ec0b98b6b06b6 0x153c1fb854b0ab6 0x59c1c6825f0672 0x102c20283ff07fa)))))) (q (q (q (q (q (w 0xd6c3244025883e 0x59c12f838d004a 0xff41ff854f0816 0x199a012c41f080a) (w 0x2d8216ec26704d6 0x19c21d0c2c701de 0x53c0b2830f122a 0x197a1d4c63f0f3e)) (q (w 0xb1c1d083a9174a 0xc5c60443a98e76 0xeae35785991712 0x130c09283d108b5) (w 0x2cc3e487950296 0xeac185880316b2 0x30e21d5c55b0a86 0xeac0d681c50fde))) (q (q (w 0x1ad41d486d902b2 0x942da80f30e76 0xdc3c640258006 0xfe444880b68753) (w 0xea4336440f882e 0x107c205840507fe 0x53c1ad43a98006 0xb1c1878267064a)) (q (w 0x72408a82bf0f4e 0x154c2a783fd0752 0x107c37c855b080a 0x3cc01286ef0006) (w 0x2a406140258006 0xea617786c486b7 0x1b12209c9250d89 0x1e0c2cd442f911a)))) (q (q (q (w 0x10fe1df89be8863 0x45a1a5c34b0805 0x61c07981179282 0x13144fa873304ce) (w 0x129c43282cb0992 0x564210873b01f6 0xc01283690dde 0x9440bc8c30804b)) (q (w 0x1222128c44d0b32 0x1eba236c00f058e 0x1a84269880301e6 0xc2c181855b08da) (w 0x113422e85b50d5e 0xeae0e283aa88e3 0x11b43508b8901e6 0x117412883030616))) (q (q (w 0x11742da8471089a 0x211c0bc8bd284a3 0xc0e0e686af09a6 0x11b62a28553056d) (w 0x1052238c4b9082d 0x249435644898a72 0xfdc29c88ce892b 0x50c3e3814a8973)) (q (w 0x19f2283c0af187e 0x157c202458380ee 0x2e74002455f8a8a 0x106c45f8900800b) (w 0x1b1c349458f86a6 0x6340f680048b23 0x115c21a40058536 0x71c1b084c2886b))))) (q (q (q (q (w 0x1a8c0eb41c78a3a 0xfdc3b4459591ee 0x176e3c18bee8b9b 0x179e20e8a491475) (w 0x25aa1c8c3910669 0x1f144c4833b03c2 0x78624081870c72 0xbc4bd88130b85)) (q (w 0xa6c29e827d04fe 0x61c4bb87c50d8a 0x17be01287348bd3 0x14f41fc851703c1) (w 0x2bda0f0c7690d8e 0xc922f8c9950a7a 0x1da4414425784ae 0x167a2f9c3f90aee))) (q (q (w 0xa444c4459f80f2 0x17d61938c2709f6 0x2c52303ca650201 0xc4c12b461980de) (w 0x3f40178bca84af 0xa6c29e827f0f02 0x18f636281870f8a 0x1c5c3a385e90df1)) (q (w 0x93431345e984ce 0x87e193821f0a4e 0x87c37186890bd1 0xc9c2338a1902da) (w 0x87e22689911466 0x1a1412888310db9 0x53c2ae86db0dc6 0x1be22f4c21f02a6)))) (q (q (q (w 0x1d1c31e863f8d12 0x200c07989a48cc7 0x1d02332c6a51226 0x2abc332863d0606) (w 0x298c3ff850d09ce 0x1134331814f0aba 0x30cc348430385de 0xc0c303850d0d0e)) (q (w 0x26441f280e9154a 0x87c331826702a6 0x1a2417785e9089a 0xc0e0a786ae843f) (w 0x17a637188690fa6 0x1f4c3a384950c7d 0x16742cc84e70a96 0x1ffa24ac44d0bd2))) (q (q (w 0x17a62ce84e707ca 0x87e10f83030929 0x23ca181c21b04e9 0x1da224ac89b0a6a) (w 0x19ea303c89b0a6a 0x157456d463d87ce 0x198e34480028c7f 0x189a332c9d70d49)) (q (w 0x28642f5816d0be6 0xc9c12e832308ce 0x1d5c38b82ef089a 0x1fc324416d8dc6) (w 0x116c1e2878b0186 0x21cc0a181250252 0x2bc07985bf16b2 0x1a6433d830b1712)))))))) (q (q (q (q (q (q (q (w 0x5b40a7815302aa 0x1f540b6c21f0d92 0x19ae30386dc8be7 0x1574342844d04a2) (w 0x3a40f280d084a3 0x24ec226826702e6 0x53c0a9825104ce 0x3a6177816d0be6)) (q (w 0x3cc55283ab1225 0x99c07486a51006 0x17cc0a7815304a2 0x1a4a074c68902da) (w 0x1a2400182d5092a 0x17cc0a9844d01d2 0x3022074c55d02da 0x16ac18780f31152))) (q (q (w 0x11342b7809f0ea2 0x152c2be82090c7e 0x1b242ce85990a02 0x94204fc21f01d2) (w 0x17a43ea814f02a6 0x2f9204fc0e9013e 0x129c47a84e709a2 0x152c4cb40e98aba)) (q (w 0x1cd20b6c4130b26 0x5b4399802501d2 0xbbc344830b0dde 0x27c36c873b04ce) (w 0xb0c079880682db 0x139c47a85ee843f 0xa3436c873b04ce 0x1a242ce86ef013e)))) (q (q (q (w 0x43a04fc16d013e 0x1bc56b416d80fe 0xeae037884a84a3 0x104e28783590f11) (w 0x164e184815912c9 0x87a2ccc9170ead 0x99403a45e98ab6 0x17be2268c2c80eb)) (q (w 0x27a2f9c1651679 0x18fe22e809f90fe 0x146e2d3823b0a35 0x128c252848509a1) (w 0x75c19c84e702fe 0x9a403c88dd0a62 0x1aa62db861c8d4f 0xd4c29c880b0835))) (q (q (w 0x76c15f46ad8ed2 0x1c3600e83348d5f 0x110238cc50d0499 0x1ab41fc86010c5a) (w 0x2bbc31544418ed2 0x1ab429a83f90c06 0x9a29ac9910ed2 0x19ec045815f1132)) (q (w 0x18fc3e983e70d92 0x43a316c46707aa 0x251c0b283f915aa 0x22c3ab80fb02e6) (w 0xf5c1f3867b058e 0x3c411343e78fa6 0x25c09480ed0712 0x9bc3ed80c1078a))))) (q (q (q (q (w 0x9c0528899015e 0x1b240aa867b0116 0x18fa076c14f08ba 0x3cc51e4227858e) (w 0xe8410380228ec3 0x2a4c3b0867501e6 0xd4c1138155029e 0x3b41f2863f0d9a)) (q (w 0x1672076c62d0c7e 0x1d8433a42078b6a 0x119450c83e6844f 0xb1c3b043a188ce) (w 0x25c411343e78cf6 0x1b341a68353058e 0xe840aa83e707ca 0x3b6076863f0b02))) (q (q (w 0x89e26c86c70e99 0xe8626b84d9113d 0xdbc1b5802b0681 0xf9c30f8abc87cf) (w 0x24e04981328c5b 0x171a076c44d01d9 0x14d23b0c0dd01b6 0xa3400186931432)) (q (w 0x3b40b9863f039a 0x1dae3d68b908a6b 0x14d43438a810c7d 0x1034255453581da) (w 0x113429a47858a72 0xa5401681008a6b 0xd74016c319052e 0x4063c0841b0f72)))) (q (q (q (w 0x14e43b789850059 0x1a4c3b481010a7a 0x3b429a80030d0e 0xb631f8a81089a) (w 0x406425818f066d 0x119219bc84b0b85 0x119c31f81cd0882 0x13c08644418b02)) (q (w 0x28642338a4710da 0x11043a686f3109a 0x11340768003005a 0x240a027c63f1502) (w 0x54c02740ed8a1a 0xc349402d805a 0xe941d1849c809f 0x14d61a988268883))) (q (q (w 0x1da43b983fb0bb9 0xd041328b0c8bbb 0x18ac319861f07da 0xdb41b783950c2e) (w 0x18ce229845107db 0x14e41fc89eb07d9 0x1c421f6c6330ed2 0xcfc4f581af0b8e)) (q (w 0x2c644808227162a 0x2cca113c3950902 0x11fc0d8838116be 0xf0436084b109b6) (w 0x1afc40f8339072a 0x93416c83530a6a 0x2424303447f8a1a 0x1b8c41886da8c67)))))) (q (q (q (q (q (w 0x107c2ed8a568c7f 0x1a4441886988bb7 0x89c3a345db8bb6 0x188c41883408e23) (w 0x75c0d880310b8e 0x1c4413381d50edf 0x1afc29a881f072a 0x176c16c835300f6)) (q (w 0x18ca2edc09f0c7e 0x18ce3718685083e 0x18fe20f816113b1 0x298c126820b17d1) (w 0x14341e080e911ea 0x160431f80e984ce 0x3a434c463f890e 0x121c2c086330c7e))) (q (q (w 0x38c27040e982e6 0x1b0444a84b10a66 0x13861a986e30a1a 0xfb61a983ed0df1) (w 0xb6403d881f08fe 0xb41a984e10b32 0x3ec16a848709a2 0x27c2ed80e90aba)) (q (w 0x252c36d40e98d12 0x2c944b5447f8dc6 0x293422885a512de 0x1b1c0f089890676) (w 0x1be43a381870c72 0x5841ea8a2e83c3 0x181c5318691088a 0x5cc0f0850d1062)))) (q (q (q (w 0x1dbc44444e18b02 0x207c0f0839504ce 0xb6435f807b0a6a 0x16041a9847f09c2) (w 0x89c40f41e1813e 0x1a6435f807b0a6a 0x11fc16c87470f4a 0x2524348422786a6)) (q (w 0xe642f087a5042a 0xf0447a8a63049a 0x89c133850d1062 0x16041a9847f05b2) (w 0x185a0f0c1e1013e 0x180447a852f0732 0xc4c55081b304c6 0x14cc02487790622))) (q (q (w 0x1b0444a84b1049a 0x1b7c37183c10a1a 0x100a113c3530da6 0x139c19c849d0a9e) (w 0x2bd223fc7ff06d6 0x75c1ef81b10062 0x1ec29a881f1112 0xdba270c3530d7e)) (q (w 0x17721d8c41f0762 0x11d4039806d088a 0xb41d883d507da 0xb642cc8353090e) (w 0x1a640b080f3083e 0xec416183968763 0x16fa1d8c699083e 0x11ac19a859501f2))))) (q (q (q (q (w 0x102c111803902fe 0x214409989690812 0xce41f6830902ba 0x3ec03d8535103e) (w 0x121c01686c90762 0x89c16c859906a6 0x85c0ab83268763 0xe641c085e10bf2)) (q (w 0x138452e824d14c6 0x99c1e0850d11ea 0x89c2cc82d90762 0x784243802d0b02) (w 0x292074c09f01d2 0x22343a086c505de 0x5840eb80790cea 0x1d443a08267030e))) (q (q (w 0x1e943794157883e 0x27c07486dd02ae 0x61c59f86f282af 0x55c349807b03ae) (w 0x1b743a882670e82 0x6f20abc09f01d2 0x169423880d114ca 0xbbc21840d18642)) (q (w 0x11fc273835501a2 0x1a4c20f87ff14c6 0x346385874d04ce 0x2742528039034d) (w 0x2d040ba84ff075a 0x11d433a845908ae 0x58406883d507d2 0x55c2ae84d10de6)))) (q (q (q (w 0x1a4c20f86dd0ea2 0x9d204ec09f01d2 0x5ac1f780c90486 0x247433a80ad00fe) (w 0xd244be8175118a 0x102c2a783fd0672 0x1a4c20f809d1452 0x1af436e855d09a2)) (q (w 0x55c04f80e90ea2 0x1ffc4fd89c0813b 0x266c071840e815b 0xc3c1888313056a) (w 0x114452140d18782 0x39456b811b0702 0xc94149810901c6 0x6140c080d10642))) (q (q (w 0x1d3438582d50de6 0x1ec07d82670782 0x13fc25240d18dba 0x116422b81751682) (w 0xf7c4ce80d08237 0x75c0d6817f015a 0x55c04e807b1112 0x3a436e875104ce)) (q (w 0x276016855d09a2 0xafa056c0f9057d 0x14342c840d180aa 0x180413f85ba81d3) (w 0xe3c2d181b30a7e 0x5ae418873a82af 0x78601681bd8e66 0xb1c113c41f072d))))))) (q (q (q (q (q (q (w 0x13b413188f48487 0x2284126835d1542 0xc44286894b0826 0x3a434c42758626) (w 0x78404e82430d22 0xd7429b8af681d3 0xc4445087890b4e 0x17c420a41e18626)) (q (w 0x22ca1d8c4a90836 0xd740ab8aa101ba 0x169445087890f0a 0xfb618983110902) (w 0xb0448c8b650ed5 0x39453a440f8d6a 0x1ee428c8ab9132a 0x24142d68993108a))) (q (q (w 0xc5c55d4413908a 0x2eca207c6b5081e 0x105c3c083fb1572 0x26241ce85f48863) (w 0xabc0c680fd0922 0x170c29f85eb1692 0xd7421880e50822 0x7842d083b1095e)) (q (w 0xc4c18884811322 0x40406e81ea83c3 0x104a0f0c1e10002 0x37414b41eb9322) (w 0x18040fc85bb05ee 0x1da435680e70a7a 0x29e2157c6bf0ee6 0xec6450878906ba)))) (q (q (q (w 0x1046073835d0835 0x1962209c3fb1009 0xec2218c3530d7e 0x36c06e88c70a16) (w 0x200c61381bb04de 0x5aa235c1cd05de 0xfb40f0416b805a 0x55a0f0c4810eae)) (q (w 0x26441ae818f081a 0x9d44a588a112ee 0x55e24081e10a1a 0x19ea0f0ca610e2d) (w 0xbbc235832302a2 0x35a13ac6c90eae 0x2cf206bc3fb01ca 0x278440143ed84ea))) (q (q (w 0x42c0a88b3d0cf6 0x23fc28581ad008a 0x4073835d0762 0x1b240e683ed000e) (w 0xec628c86c6800f 0xa4c147811f01ad 0x2d243b885ed0b86 0x404192832305e2)) (q (w 0x2d6434f867b02a2 0x19240df80f91812 0x120413a846f10a2 0x57400386c90eae) (w 0x19ec4f085ce81af 0x6b4022810b02a2 0x35c073835d11fe 0x1c2b785a90a16))))) (q (q (q (q (w 0x5ac364815d0762 0x55c0f5845108a6 0x20c40f08581039a 0x35e54086f8800f) (w 0x2382003c0071062 0x1d0c19382631542 0xc4c18887470a1a 0x31c1e88b928203)) (q (w 0x231c05783d50a3e 0xc6c339852f04de 0x200c0dd810102a2 0x143435c81cd05de) (w 0x2cf2080c30f0e8e 0x19140df80f91812 0x574080846f10a2 0x27407480070e66))) (q (q (w 0x2efc572830f005a 0x27400387470a1a 0x6b457f400781d2 0x143452e84b10ce2) (w 0x1ad434783530e76 0x90c003809d005a 0x13cc47a40e9813a 0x2a8430082630c2e)) (q (w 0x225425880490366 0x143412683530782 0x1de4080c3130622 0x1a6428686c10a66) (w 0x2740e680e90d2a 0x136c08040e982e6 0x40657c850d0d82 0xb438181cd0e76)))) (q (q (q (w 0x55e13e8c1c823f 0x98422285bf0cf5 0x55c55085a705ee 0x2efc25880e30a66) (w 0xd4c0f088950d82 0x7ec36487570d7e 0xbdc550416b845e 0xdb20f5c157168e)) (q (w 0x12bc0f5806b124a 0x14f41fb85390a32 0x1dcc41c88950b4a 0xaba0f5c6bf06a6) (w 0x3022121cb050626 0x6b400685a9061e 0x1b04258816b0a66 0x5ae3648353090e))) (q (q (w 0x2a8406e818b15a5 0x62e1a984af0862 0x170c19e807106d9 0x2d1c17b8b49114e) (w 0x14642d2818b0a76 0x55c121845102d6 0x5740f580e301ce 0xd4c35f81010eae)) (q (w 0x2e6a0abc1e1090e 0x5ae0fa825b16a2 0x1c08f81cd02ad 0x35a003c0e9013a) (w 0x73400381e10202 0x97c04e4007813a 0xb439a8693083e 0x26ec4cd40d7800e)))))) (q (q (q (q (q (w 0xc8429383df04c6 0x8bc228832b0af2 0x79c2e7822b0206 0xf0435e80db01ba) (w 0x1cd4385874d0ea2 0x35c0038741005a 0x42403581b681d3 0x1d441e080e903da)) (q (w 0x1c3a0870b0e9a 0x54433a40e981ae 0x1d440ae81e7014a 0xb439a80d70e9a) (w 0x11142df40a5800e 0x7b433a822b0d3e 0x196c07c80a5180e 0x3a4177846f10a2))) (q (q (w 0x1d441e0815d0d7a 0xb439a870b0e9a 0x35c0038741013a 0x22cc0f68bb2814b) (w 0x39c072854d07c2 0x1c2c3a68751014a 0x29600380d70e82 0x3a659e854b12bd)) (q (w 0x1bcc08fc30902ba 0xb40038735014a 0x37406d858c814b 0xf1c22c847882af) (w 0x2bc13782530a3e 0x5745c481bb062e 0x196c07b8bfc8317 0xc5c12980810a3e)))) (q (q (q (w 0x9bc44c80330376 0x62c2468027015e 0x55c0a881030cea 0x1d4435e874d0e16) (w 0xfbc28f415782ba 0x2bc137889904a6 0x196a0c5c1bb062e 0x6de42082090d3e)) (q (w 0x34401857d10a2 0x42433a80650316 0x57435e8157180e 0x7a40f1811a82af) (w 0x7ec0c58a870b7e 0x6da08dc15d0d7a 0x46c00688030afa 0x15344398c070cea))) (q (q (w 0x1d34385815701c6 0x2740ae87510d7a 0x35c052802d0e6a 0x2a0437940a5800e) (w 0x1e003809d014a 0x164c04ec02d004a 0x5fc03a8670814b 0xc3a7899d02b6)) (q (w 0x1c36c80a50d1e 0x2a0404e4075805a 0x24cc152407580ea 0x53c23a40a58b36) (w 0x46e50889a481af 0x32c06380511079 0x2941d3859a80a3 0x2b60e480ac814b))))) (q (q (q (q (w 0x1d20abc1771339 0xa9203ac09d023e 0x27208fc59b0936 0xb6016809f081e) (w 0x27e19881c70fd5 0x47c04f82c31695 0xffc1fe834902ea 0x102c2a2854b0aa6)) (q (w 0x27e242841f1452 0x46a0c5c1a515d5 0x110c32e411b8506 0x71e184809c836f) (w 0x284443589b30669 0x8242be83150c5e 0x121408d855b0506 0x6da08dc00700ea))) (q (q (w 0x30bc30085bb019a 0x1f9a066c4a7045e 0x15f42cd84e7092e 0x1b40d680cd0412) (w 0xa0c0eb81d100e6 0x121434c82670ab6 0x46c16c817f000e 0x27403a81a3034a)) (q (w 0x214407c864880e7 0xa0c5ac8163057e 0x74c13381ad0ab6 0x1654039807b03ae) (w 0x5fc0d181a50236 0x27404f81c712d2 0x55c0038075005a 0x9140f7402d813a)))) (q (q (q (w 0x3c10488d70eee 0x1ce184811e801f 0xa1c142800f0661 0xc74039400f8a8e) (w 0x2740ce8a4f001e 0xb426384df1706 0x27a40038075090a 0x1c03a802d098e)) (q (w 0x21a430386e2800f 0x1f42007c6d90dba 0x1bec0c383530972 0x1cf43a486e50ea6) (w 0xb62668865000e 0x1852039c44d0c0d 0x1a6203ac26d0b82 0x20c461b409d80e6))) (q (q (w 0x1ccc39e8559099a 0x2c542f5409f8e6a 0x36c06e8b050b86 0x1c5c3ab8bed089a) (w 0x1d1c03d89010362 0xd4c04e800f103a 0x65c3dd400f805a 0x1b7434981530ea2)) (q (w 0xb4007874d0e82 0x1a1a007c007013e 0x3e016800f0d16 0x1d24016c8310ec5) (w 0x159a066c5af013f 0x46e20e88930abe 0x33408d8007013d 0x27e0078007099a))))))))) (q (q (q (q (q (q (q (q (w 0x224c2af84cd1869 0x3c003809f0ea6 0x16d404fc689001f 0x10845ad830c819b) (w 0x27604e868e8237 0x119c2c783e50e8d 0xb141418559089a 0x46c04e81bd02a6)) (q (w 0x27600784cd019a 0x218416282831001 0x1d4408d869302a6 0x1d4c39a86dd099a) (w 0x3e0078007013a 0x1d4a04ec3110bc5 0x27c2d78749005a 0x30ca007c007001e))) (q (q (w 0x1bec3ea84a703ca 0x1d8c3a4875b0d12 0x1b9433180fb000e 0x1c39e800f000e) (w 0x1b2c2f4402d8b6a 0x336331800e813f 0xb406684210e41 0xb442a98404819b)) (q (w 0x1264151411b8842 0xc1c202840b0aa6 0x206401284210236 0xb2c016800f0aae) (w 0xb143d5411b805a 0xb4007811b0006 0x152c2a980a48237 0xc242b184050816)))) (q (q (q (w 0x3c00180a58f56 0x55e0ac8118823f 0x29ec07187e30225 0x298a0cbc3e5089a) (w 0x65c2b083650a16 0x65e2a783f707ca 0x1f8433d83a90be5 0x2940cb87470df2)) (q (w 0x102c19c84050a96 0x27f20cbc44d0842 0x56416581191406 0x3c0cb88770816) (w 0x33408d811f0842 0xda4007402d805a 0x260434d40cd805a 0xc00386e504ce))) (q (q (w 0x3c06680070ec6 0x46c0a7874e8237 0x3a08dc00f0006 0x46c00380cd013e) (w 0x3c016845d004a 0x1d5c1f283a0801f 0x135c3f9875e805b 0x13743f9409f89ba)) (q (w 0x2b642c3411b89ae 0x65e22c8b5c823f 0x6de22c83c908e9 0x6f64f583b30911) (w 0xa5c02180710021 0x1ac2008c107021a 0x8c40eb4043800e 0x71e0c3807b109e))))) (q (q (q (q (w 0x78e24f82230e1d 0x1214261817915d9 0x79e12e89dc83cb 0xbcc4cd41e982a6) (w 0x131425d41eb85f6 0x100a0f7c557090a 0xbf460041f582ea 0x2b9c5b986ea8457)) (q (w 0x91621b83808487 0x266422680091432 0x94e0a983bf0ae2 0x128212fc3e90d4d) (w 0x54443e426d898a 0x42c0718bb884eb 0x5e40be84be850b 0xabe00386ec851f))) (q (q (w 0x60c4c4821103a1 0xb2c0798c0485a3 0xbc634186cb0ab2 0xc362628b7f1139) (w 0x2a4218ec3f114b1 0xcae0be81790036 0x8a19ec6bd0ab6 0x16c412f847b07de)) (q (w 0x7c26386430d92 0x15141a5801b002a 0xd2e20f8383002a 0xd2c26183c308e9) (w 0x113435a8161083e 0x5f40bc876d088a 0xd2e00386cf0aba 0xbbc17c82a50d49)))) (q (q (q (w 0x10521aec17702f6 0x84a1b4c3f90852 0x14a41f342138736 0x3cc14043a189d2) (w 0x5e40bd834b061e 0x2c72140c33d0d7a 0x5e435882810fb2 0xa0600d86bd02fa)) (q (w 0x11521a5c39f1565 0xc3c5eb43a98c82 0x1ac400386cf121e 0xcf4140850b0966) (w 0xa0635e817902f6 0xcf6321826713ed 0xec60be8177093d 0x145c4e1844d1565))) (q (q (w 0x191436384f70a32 0xda41cf84e70762 0x1aac2b887c10b0e 0x1b3c1ae83530d86) (w 0x5400f801b000e 0x1c13986ce8763 0xf8629186488793 0x1ad420f816108e9)) (q (w 0x162420a845f088a 0xf5425585330a72 0x139c251833906d6 0x5f40bb835d0792) (w 0xd4c00386cf0d72 0x128c19c836b07c2 0x5dc35c83c909ce 0x1b3c1ae835302fa)))))) (q (q (q (q (q (w 0x7c1788281000e 0xf26341801b002a 0x17ac20f80d7169d 0x13dc31386b5114e) (w 0x16242c3836908be 0x1b1c1ae86c30d56 0x6f41ea848113ca 0x11141a980070d9e)) (q (w 0xda427b89c281af 0x15c42c4858701ae 0xd4c36186ab037a 0x8e424089e506ba) (w 0x1c36786c71202 0x5ec16682a281af 0xfec2dd41bd82ee 0x1f9453f86010832))) (q (q (w 0x1140de866d184e 0x35c1b7836b0056 0x24042678239039a 0xf2424384810d8e) (w 0x1b3c1a9835d0762 0x7c36186ab000e 0x129c2ae801b002a 0x11617886830502)) (q (w 0x6c00a801f0cad 0x6f627f84a281af 0x35a11cc3b70bc5 0x27cc44a4045808a) (w 0x199206bc50d1582 0x222a140c2ef05f2 0x127c284817d02ee 0x7c2268656859b)))) (q (q (q (w 0xf94233801b002a 0xb32178c04502a6 0x7f60be817703fa 0x1aca166c43713b5) (w 0x63e06e818f111e 0x22da186c5570619 0x15c414785610502 0x80c2d788a30d9e)) (q (w 0xa062ab82f10d6a 0xc34322850b0679 0x7c0bc817d0406 0x221a147c01b002a) (w 0xa042ab828f0992 0xbc435a830d0c8a 0x7c0bc817d0406 0x332140c01b002a))) (q (q (w 0xc3414086cf16fa 0x80c0be81790036 0x107435a42818d62 0x2d2c352428f85e2) (w 0x15840ae847a867b 0x1b3c494828f067a 0x191406686430796 0x131426487d90786)) (q (w 0x1ac414084bd0986 0x1ad40be81790aae 0x6c00a801f05e2 0xa34162833c8503) (w 0xa3c288866c851f 0x6c00a801f0d9e 0x58c2b08476851f 0x8c2228559164e))))) (q (q (q (q (w 0x2b044758607061e 0x190c133841d0d62 0xa3c35c81fd0996 0x196c17886b50d9e) (w 0x6c00a801f0502 0x7f42d785e683fb 0x16bc39082f10d6a 0xbc435a841d03fa)) (q (w 0x10245fa897283fb 0x2d9a140c3f707f6 0x1af41a684c3104a 0x105c41c8419088a) (w 0x1ec0848a650502 0xc8418782bf01c6 0x5e4160864304ce 0xa34355820302fa))) (q (q (w 0x2d2c42b802302d2 0x5dc0bd82a505de 0x7f438e86b1000e 0x6c00a801f008a) (w 0x1af20bcc2f10d6a 0x5432185350ab6 0xce4160801b003e 0x2d2c0bc85450812)) (q (w 0x30a20bcc0450d62 0x10f42e183f908a2 0x5ee31880dd01b6 0x90c350810117a1) (w 0x5dc251833916d6 0x22dc35c820302fa 0x5ec14b853d09ce 0x2dc42b8858709de)))) (q (q (q (w 0x1aac17887c10d86 0x1c367804505f2 0x7f438e81790cda 0x195c00d801f002a) (w 0x6e00d801f002a 0x2abc2ce89a51005 0x12ec12585208203 0xcc40d54177897e)) (q (w 0x88445241798036 0x6ae55884a302fb 0x155c00184c910e9 0x80e28686c083fb) (w 0x8861fc887b0829 0x25a2121c41f0815 0x12140d2818b14be 0x152c1fe8bb08497))) (q (q (w 0xa06001829d0812 0xa3e4e283ff05d1 0x79428e81750501 0x1b2c2be857b0412) (w 0x125c2cd42818ab6 0x21ac38e81c9097e 0x68c0d284850502 0x22d2140c55b053a)) (q (w 0x195a178c6790a26 0xc7a1aec0830112 0xc7e240838f130e 0x1c821b4c15510f9) (w 0x11a21d8c41d0bce 0xf2e1ee83c98872 0x7421f0c2671549 0xf420541d184ce))))))) (q (q (q (q (q (q (w 0xfb613389cc807b 0xc9a206c44b0835 0x1c4a207c2170422 0xb8c0994417890a) (w 0xe541a042e3825a 0x9b6242826c872b 0x1f24283823f1615 0x108408944318152)) (q (w 0x83414d44438596 0x108c5354469841e 0x101401b891a88d7 0x59c1218a030232) (w 0x11be44986cf0846 0x2cda238c3430815 0x2be223dc3f107de 0x20bc25881ad14a2))) (q (q (w 0x1f0c376850d094e 0x230223fc6f901f6 0x108c23f86f30fda 0x12262118a6688ff) (w 0x11bc169800f0dd9 0x19a2246c6fd08fe 0x1a6274808500d2 0x210409980a107e9)) (q (w 0x256c23e890b05de 0x108c03481190ac2 0x1234244847f0de2 0x20c4376406982ce) (w 0x1324379847f0de2 0x1be403486d10912 0x3ec3e1846a80d3 0x2182034c0691242)))) (q (q (q (w 0x131440c40a185de 0x1cc37985570006 0x1bca235c6fd0df2 0x3340fe86f900e6) (w 0x1be2066c6fd08d6 0x1fb400141fd80e6 0x33437e81fd0de6 0x2eec33440cd8dda)) (q (w 0x1dec23981fd88f6 0x107437c8607088a 0x1bbc37e85af0dda 0xc376446b819a) (w 0x1bbc034846b0de6 0x14aa066c6fd019a 0x4940a4446b87ca 0x5c6174817088e7))) (q (q (w 0x16f2095c1230255 0xf9a23fc07100d6 0x14bc12d860f0c3e 0x1bd4374897f00c2) (w 0x13bc278842707aa 0x17ac487425b89d2 0x96c1a886270a1a 0x1bd437484f109de)) (q (w 0xf544aa425b884e 0x20bc1b5425b84b6 0xce425383d50dda 0xe04131819086a3) (w 0x28043fb85310062 0x13a44c4898b13ca 0x1bd437486f10902 0x1aa20c8c42707aa))))) (q (q (q (q (w 0xdbc1f3802b00d6 0x20bc35f8add0426 0x100c20f86870dda 0x1ba40c8848706a2) (w 0x96c25383fd07aa 0x6461c2838b07e6 0x96e06682af0df5 0x6460c883518dfa)) (q (w 0x16aa1f9c2ef1081 0xee41b544898a36 0xee622783d70b4e 0xd7a12dc58104b5) (w 0x11e1b58371008e 0x22d411d8b2115e5 0x31a1afc5710b56 0x93c29043d78152))) (q (q (w 0xb7c10d8a24891b 0x7542858aca8437 0x2aca16fc26714c6 0x162248c8db0442) (w 0x1db42448b210476 0x1662b88451049a 0x106c20a85391015 0x1266003871e892f)) (q (w 0xa0c15082b30b91 0x129612782be8937 0x12ce2ad81c50bb2 0x156c24280191521) (w 0x155417482e50936 0xa0c242855b07fe 0x127c11482a485d3 0x12140e282090346)))) (q (q (q (w 0x2a44174801f0506 0x66242855b0032 0x7e250881b0661 0x12ec0e48333034a) (w 0xcac00c8485097a 0x5e432442298ab6 0x7c24dc1a505d3 0x17c25988a2803f)) (q (w 0x121400f81c90e26 0x156c19580190506 0x6b44c640198452 0x6e00d86c8803f) (w 0x69400b83470379 0x8a652f84a2837b 0x183456b83f90831 0xf7c1ec861d0c46))) (q (q (w 0x252440f8031072a 0x8a2195c267104e 0x1e6a114c29d0612 0xcca1a3c12508ae) (w 0xafc02f841981ee 0xa0c0d281a316b2 0xccc1a482288973 0x17c3ec838301ee)) (q (w 0x121418b82b7057e 0x6c25b855b0506 0x8a600d883b0032 0x12dc14184b90549) (w 0x8a42ad80190036 0x68c18382a48453 0x7940e284a48667 0x6c141855b0412)))))) (q (q (q (q (q (w 0xc1415244a58452 0xa3c25283058346 0x3dc242855b0506 0x15fc1c58520851f) (w 0xc161418304896f 0x102412580f90661 0x6c252857f070a 0x12141418555051e)) (q (w 0x3e41c444b98ab6 0x148415282bf034a 0x12e410282e505ce 0xa3c114801b0986) (w 0x156c24282830aaa 0xb9424d82a485cf 0xb9c25a81c903ca 0xa3c1148019060a))) (q (q (w 0x156c24282830aaa 0x14740ba840885cb 0x15f419981e50412 0x8a400d82e50af6) (w 0x156c24282830aaa 0x109409a8c0c85cb 0x297c24183a50816 0x311c38642e78b62)) (q (w 0xa7425182e7037a 0x6f61fe81750036 0xa940d280f90669 0x239c28e82c3037a) (w 0x156c0f284a50412 0x6c2628283090a 0xb9414782290032 0x79617f82a4837b)))) (q (q (q (w 0x1cb2056c55b0159 0x29b214ec6d7102e 0x72449b42e78346 0x8141c182290ab6) (w 0x12141a182e7037a 0xcd40d281e4840b 0xa0c17281bd040a 0xd0c173828f0036)) (q (w 0x5a423c41e5890a 0x1b84553867f0e7e 0x243c3b285b10e62 0x180c0dc829c840b) (w 0x1cb405b807b02d6 0x81400386d70dfe 0x2c7c2d484dd0aee 0x1fac15240b7921e))) (q (q (w 0x8a414187ab0502 0x64262872f0036 0x5ac487876682d7 0xebc1e883c7016e) (w 0x121c187824f091a 0x142c02084c7094e 0x12142ad81c90986 0x2b400c84c50452)) (q (w 0xc3c05640b78506 0x1a34003869d121e 0x6426280b70d36 0x8a40e484c30a16) (w 0x662ad84850506 0xb0c05bc0f511bd 0x6f200cc2830032 0x92c15285010602))))) (q (q (q (q (w 0x6417481a50316 0xa3c141848503ca 0x1a8c47b81d48033 0x1b64531873a82d7) (w 0x6e60ba849c8317 0x14941de84290fad 0xc842d585a9046a 0x1fcc1cf858112b2)) (q (w 0x6f617c87c10ae2 0x161c55f839f0ca5 0x162421485710f82 0x243c3b683bd0ae2) (w 0x3c6078816c83cb 0x119423384370da9 0xcfc1b5416d9432 0x189c1e083b509f2))) (q (q (w 0xe64544420589b2 0x16f2114c21311b6 0x178c10283b5168a 0x106c20a83f907f6) (w 0x183c4cd8651116a 0x22d2102c611077e 0x2ff2125c76d0476 0x16bc1d8428182c6)) (q (w 0xa7620f878c851f 0x16fa172c4d9087d 0x121418642e782b6 0xc061a7840c85ff) (w 0x3082182c01b1791 0x26441af430d81b6 0x97e0e6825e867f 0xd7e2418ab105c5)))) (q (q (q (w 0x9821b5c4571819 0x5c174426185f6 0xe9609281210713 0xec62b984290b11) (w 0x11f448583f10f45 0x836106848e877b 0x242a1e3c3090265 0xa3c3a9440d8b62)) (q (w 0x1caa20dc727000e 0xecc45a43b7876e 0x27c425043b3876a 0x126e0cf843f8692) (w 0x12c2252c0070dcd 0xdb211bc2370476 0x2a5a1cac36f072a 0x12e637384b5883a))) (q (q (w 0x1d543b288310e95 0x1b9c25c84c90996 0xb2c23744b98e62 0x1ec4d8883488df) (w 0x133e25c846f0d3a 0x99c2678ac50df9 0x1d2c237869d00f6 0x2be2237c7650972)) (q (w 0x2e9c15e84cf861e 0x6447287550e62 0x11bc2ac82c50506 0x136e26782b889a3) (w 0x137605484cf0295 0x58c26d828b0c8e 0x23ac303867f088a 0x99c2ac88c10eaa)))))))) (q (q (q (q (q (q (w 0x2e9c25c841d08de 0x19fc0b1894289b7 0x137e30388eb088a 0x1c3c0d3888b0a11) (w 0x1d5426282ff03f6 0xaa4155864709be 0x99c0e685510516 0x136c5d384d10972)) (q (w 0x72417f428b88de 0x137a154c4c50966 0x191c1548755099e 0x11bc133828b162e) (w 0x11bc42f8ba70972 0x2ee2145c731083a 0x1f640bb42a9858a 0xa2e145876485ff))) (q (q (w 0x1f22237c41f0e71 0x2cc12787d900be 0x171a059c8a3079a 0x22c459a43cd830a) (w 0x21403f86468973 0x134607d8a8e899f 0x58423784b90225 0x11be268873f083e)) (q (w 0x2c1225cc6cf043d 0x136e1a9844d140e 0x1cc425c855b0eaa 0x3c2237c46f09a2) (w 0x94408644b982be 0xf6c1e44251820e 0x2b3422584470702 0x92e226824a8793)))) (q (q (q (w 0x123a223c5711041 0x14cc2b9823b09ca 0xed42ba88b70642 0x1ffc13c826713ee) (w 0x26bc260423b89d2 0x884269834d06ce 0x142c13c85e30dda 0x2ad44fb87ff16ea)) (q (w 0x15742b8844711e2 0x73424386e90dea 0x99c1a886f309d2 0xad42b087768443) (w 0x50409d80ad0392 0xbbc1f981310cda 0x11d43bf809b12b6 0x1d741ea866908fa))) (q (q (w 0x107443b86f30ffe 0x142c11086fb02ba 0x99c4fb835109d2 0x2204442413186a2) (w 0x1bbc21b8439089a 0x1bb42b886e90dea 0x13a447884470262 0x28341a8413186a2)) (q (w 0x73c4fb41318262 0x90c377413b89d2 0x4ec13c8061059a 0xce417982fb0ffe) (w 0x1ba437a898b0476 0x4ee1a8813109d2 0x50627482cd07b5 0x21ec37680e50ee5))))) (q (q (q (q (w 0x18437a8889035e 0x12044d589e50dd2 0x4c409d868704ce 0x8ea030c35109d2) (w 0x6be1a886e90dea 0x6bc179806113ed 0x1a1c133807b162a 0x267a030c3510276)) (q (w 0x1dec23d413b869e 0x102a0d7c41d08ea 0x1db406641cf868a 0x252c37840cd888a) (w 0x132c3798221905e 0x1b4211dca971532 0x8ee20e823b0f7e 0x8ec0a881af0cd1))) (q (q (w 0x53c11d40cd819a 0x3360348687019a 0x1bcc20e8a230441 0x142110c41d1532) (w 0x127c5ea81e302d2 0x14bc273866907aa 0x1bc4133852d14ba 0x6ba028c6d100c2)) (q (w 0x181c334844502c6 0x884368826711d6 0xe0c42441af8de6 0x12f40e482b30fb2) (w 0x1a4028850b03de 0x1bc426284850ab2 0x230418786d100c2 0x1b4403086f1035e)))) (q (q (q (w 0x1be4066841d0442 0x155c2b540518dda 0x3cc0ac844280d3 0x1be40288138819b) (w 0x270a028c6870dda 0x334028413993aa 0x6be2ff85c680a3 0x9ca0f1c601092d)) (q (w 0x10dc19f81ef881e 0x26642328a1904a6 0x15c40a9896d0496 0x148c1394221889a) (w 0x1ba437a82208477 0x88607d80030dfa 0x94e3e0834b04e5 0x7c41a682290921))) (q (q (w 0x2c5c420866d01f2 0x1d74177866902ba 0x1ba437a88b709d2 0x7c62b883c10dde) (w 0x8a41268b1f0bc5 0x2a7c5aa850b045e 0x20840f886f1159e 0x15c437486f50382)) (q (w 0x3ec00186fd0782 0x22d2159c2210df2 0xb7c28583d51622 0x22241a681ad0986) (w 0x99c19585b102ba 0xc37e86e90dea 0x1bc4242807b00a2 0x1b4425380fb0262)))))) (q (q (w 0x1be4377855b0566 0x11da098c6ed0442 0x14412d81610b62 0x8860988687083e) (w 0x107c11084710efd 0x88637781310d0e 0x88437880610df1 0xc6410282728443)) (w 0xb940b68373076e 0x1ba437a80610eb2 0x1db41258a8d0ae2 0x30c44d1326)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139537711398584407),(2,2150185508171584528834970257661972),(3,16979533911),(4,53332488675353),(5,9335092931777203462169),(6,1139548160047562914),(7,139103523110999),(8,25994340362177373765050388),(11,119860593524869),(12,15504023733),(13,163),(14,119860593524871),(15,91811972677657),(16,119860593524883),(17,657604719426961424),(18,1139537711398125655),(19,139099899183249),(22,876641),(25,7674638256168252850309),(29,7674732831760427630725),(30,14496866437),(31,882795696649994373),(33,16979878009),(34,1335320),(35,12027736550504988786756),(39,9334863232799689334808),(40,16711581748),(44,2535578531065556493629093774336044),(46,67627347927078),(48,445696196838190564056660082729),(51,8523224515651023069206),(52,9298280536465456169113),(57,62129319977047),(58,277330607474187983474303238160),(71,108097937136992260),(72,74357461319966529617059902),(73,12617777165),(74,6107619350),(78,262470492037476332793527386156),(79,16912310325),(80,103911432462368),(82,1157564209167106229),(83,2292174748450198749639049369165828),(85,8523251547149223862359),(86,127006345150599),(89,74357756490422701180641440),(90,252559716803036370987714134020),(91,1040432680938971271),(92,113260906021007),(102,2039961),(104,9076653866060902113415),(106,20771337609745775615891122542405337132),(107,55616712584317496348827718),(112,84030527453283572114432018),(116,139103523274912),(118,9334899240156298723408),(120,828750302635237511),(128,9445872506202890715286),(138,9076770962951627808903),(139,534845713462633788495095996452),(141,8389484597),(142,62129319755838),(143,2535603291981519605144082547425326),(147,16980361435),(149,103366643679372),(152,127005673029657),(154,14966513804),(155,136904701190294),(156,2150175606767775945898651042545696),(157,53332153065480),(158,1819516378978623520),(160,1010196855158174859230102298690),(166,22542136057878),(171,118759605084296),(181,83572547723302),(182,2535563673064706714421764238442528),(183,53330340872217),(184,9298267022916855414939),(185,548888),(186,125908712800453),(187,9076843046387410649286),(188,80273342496881),(189,8214613602077204696530230297436181),(190,11611185312),(197,1008898682890485840),(199,486444288650190853),(200,8080615255570534686772),(201,88255274419400942389723140),(203,1013428677307007121),(208,101167217877125),(211,810742502202318980),(212,1026915284316102788),(213,1031448572636536992),(215,123615875086319827846053892),(217,1324083581899038726),(218,1747451636101980164),(219,8302007724501015724182),(220,8707908163813708087502),(222,563006032944021557),(227,454892702577008665),(229,1035923583082487942),(231,14497194117),(232,62125158744100),(236,1955571067137462280200),(237,126455716831369),(238,62125158727705),(240,843843),(241,14462711276232793178152),(242,37783064411067312673112124),(243,68722496970784),(244,563003282755493913),(245,309517049860838085356178350126),(246,55528894136325),(247,68723503636512),(248,3651252202565612843831248946913332),(250,1031444175932506318),(252,1769972931565568044),(254,68010121075090314192805940),(256,62129319952422),(257,62129319985239),(258,20771398479255693815495819495978942508),(259,1139547061006106812),(260,102266259734690),(262,486444291670286381),(265,6241755206),(269,105016045478050),(270,127008962502825),(271,135252078248089),(272,1040430476411961385),(275,15101001881),(276,8389238854),(277,562979093835259945),(281,8187682863),(283,56629546967087),(284,2150170653798176453410861072367660),(285,563012083278028860),(286,32989308690452),(289,15101100185),(290,1010196854899879905402200621122),(293,68725987008559),(294,7382720599),(296,123615875086324776118198292),(297,37782843005095835620360252),(299,3154452512),(303,1117018609252900881),(304,68722496839697),(310,1121523316177797284),(313,8389492796),(314,32988100501521),(315,1031423831812808851),(316,68726255394893),(320,1013423728363749521),(322,9076626846104485568520),(325,138555177050236),(327,16980582625),(334,123705327009928),(340,136905707921558),(342,53329065615382),(343,139100301500468),(346,104465954029718),(350,1107989974287294614),(360,463926289976598566),(364,548905),(365,32038858743756181790359570),(366,92368641335345),(369,1135006073687900300),(370,33854018585804027250196524),(371,999893686149103761),(372,9798992004),(373,563017031214342189),(374,74357461319989076585472166),(376,68727060684848),(383,9076843046387410649222),(384,53332153065494),(385,103915728519336),(386,1076462577201062024),(390,29139474259987),(398,1013431976446238865),(399,463926290983280672),(404,123708816703633),(406,391835709717291015),(407,224307217989731),(408,887298196832829572),(409,1139536611954278573),(410,950348591616016516),(411,1002751381052680664796064972806),(414,12349366324),(416,1459221259950268420),(419,1013430322749120654),(421,32947139726638968994381890),(429,7674566190327542120583),(430,761192459464155222),(431,138554371375264),(433,15436726471),(434,9187550532977523703905),(436,53330340814865),(437,140752589643984),(442,16040706225),(444,9076843046387410387110),(448,15053020595190753755202),(451,563003284902903825),(452,981897982155833478),(454,972885832146034821),(455,56631426015279),(456,65894242622850078675615876),(458,1459221259547115524),(459,123709555146905),(464,97927603583770076916531249),(466,113263389139078),(468,262472306053458114634320543810),(469,238713322386694149),(472,68725852823612),(473,8389271631),(475,8389255239),(476,67076719501380),(477,4058707082415199346758),(478,633894217187849471257369256036),(479,1842030525603495980),(480,7584014415),(483,139100368928908),(484,1010196855158174857030407831584),(485,68725986926624),(486,123615100264526885496700934),(491,7674638256168252833927),(496,62129789739049),(497,62128917299292),(499,1459221260218761286),(501,62128917299217),(502,563012079989465129),(515,14497120435),(518,9298276029566757232800),(520,463922444504342535),(521,51682885181459),(523,1044962122512515238),(524,896305396423114884),(525,139103657795686),(534,441403896880578610),(535,972833048876195881),(536,554654568033363142252432523399),(538,137454054760658),(543,127558718095493),(544,1044961022799651021),(545,136899936329878),(564,29140346839060),(565,62129789829217),(566,116011228922022),(567,138550613057660),(568,15369699533),(569,999919526551486606),(575,1787965337627672585),(577,16913375373),(580,13503566162689428013134),(582,16040706239),(585,8412530502476195242009),(586,828724460756123735),(588,68177841807427),(589,127558718136453),(594,756672915240050728),(601,8560329707621182726294),(602,136904768757929),(603,1135045110847193262),(604,101165338599559),(615,9297848144166682435708),(618,53330475032593),(621,101161982763095),(622,549693740010169745505652629591),(625,118757524643975),(636,13429734148748914294828),(637,37480832969660160073408558),(638,110016271317446433922424869),(642,70126220694607953547804804),(643,554654568070324189892155941000),(644,138554371571884),(648,68727060865077),(655,16040902862),(656,16040706222),(666,463918594938707993),(673,1139535511435870358),(678,279806488622746465339936268309),(690,563003286044237904),(694,9187586560124268249257),(700,17614319690375608294463698737041571844),(703,138555311210682),(705,1116971880478351369),(706,563017031214809165),(711,74355727109816184658968663),(714,83572547723300),(715,828731057825914967),(719,2751758353),(731,1751936540138848260),(732,828761849185288354),(734,1787965337157812228),(736,1751958533056086060),(737,1823994134176776196),(738,3318039),(741,3350793),(742,116005389713495),(744,47833252306965),(746,3252501),(747,3318037),(751,3252503),(753,262470492037476332793191841836),(754,1841985443277717510),(757,222108462866476),(759,53332153065504),(763,1824010627857973264),(765,3252517),(766,2028404386586195586886435954900998),(767,47830903496711),(769,3252519),(770,15053034108739421585474),(771,62129319952471),(772,3350823),(773,1787960941393371154),(774,14352044320389790793794),(775,1783483730447679532),(776,1819512527466643500),(777,51682885550142),(779,14499618272979467206722),(780,454888304127713285),(781,391835709247488007),(783,3252549),(784,3318085),(786,3318087),(787,14942340130748496445506),(788,9224493560170953719986),(789,14610298737421724516418),(790,2150183035314890539879303909785666),(792,3318109),(794,3318111),(797,12876304794493026664514),(798,79172354187345),(802,1026900988382969956),(805,277331515939669825596911108140),(811,80273342496854),(814,684627416702812184),(815,1008886589873487968),(821,8486258940772507901992),(832,20771337619641134942900394858547036164),(836,17181941941),(843,6789077419549272883263),(847,95119098388615),(854,1324114921604702248),(855,74357424264355398252937353),(859,116010826244260),(861,140754200363177),(863,56630687506451),(866,454900949786730537),(867,60480052568151),(870,51682885632070),(885,2150098844208105591415721020260358),(891,1012666085185398941849200246788),(896,8412544059460740776073),(898,1117012568181407864),(900,887298197302730884),(903,71335183677961894102401192),(906,1044962122311188649),(908,62129319927895),(910,1116972980930379896),(930,68725315878991),(940,68727664844845),(942,68727060865041),(944,15089733919008555704326),(950,8389378110),(952,2048766033420227578026672261546020),(954,563003286044123168),(955,1071984270166614182),(956,67077793439806),(957,1794264),(958,17593863946257),(960,51682885394454),(961,2056408),(963,84122774044758),(964,60480052568134),(969,972878684850667656),(970,855768601864618126),(971,135802304004277),(972,101165338640520),(974,103366442524819),(977,1026940575633997924),(979,101715093651496),(980,1071984270166769833),(981,16980050101),(984,6510305342),(985,116010826121366),(986,1121523315976249495),(987,62129319952446),(990,563012082607030325),(992,8389361724),(993,136901613223960),(994,454896551270432809),(996,8265037665812069138574),(997,53330340872209),(998,62128917020689),(999,563000534983155732),(1000,53332153090118),(1001,62128917299232),(1002,62128917241888),(1003,2271904730338006202848682145497134),(1004,13826056326),(1006,53332152991766),(1007,563003286044147789),(1012,9298203974172413624516),(1015,508962286787174438),(1017,68727664902197),(1018,9298203974172413624453),(1020,11990861078954968186946),(1021,67627213692964),(1022,12349513892),(1023,62129655382057),(1024,101167217918013),(1025,139100905914530),(1028,16711647413),(1031,1121490876557967510),(1032,563012082338471968),(1034,68723033899040),(1037,1044961022799282309),(1039,43985163067417),(1040,68727664943149),(1041,563012079385387040),(1044,4501510013224797978668),(1046,563017029805252677),(1048,62129320009815),(1049,125906430894253),(1050,16711590052),(1051,62128917102660),(1052,56630687973398),(1053,103915996954786),(1055,101167217918125),(1056,103364831617157),(1059,1044962118283829335),(1062,62128917241881),(1064,12617777299),(1065,563012079385313297),(1067,62126433706001),(1068,7674638263316085088398),(1069,53332488675360),(1070,1107989974287040563),(1071,15369699461),(1072,62126433837088),(1073,22542136057876),(1074,16712007833),(1075,454892702174330905),(1076,92365487071272),(1077,137455464104083),(1079,11946606739),(1080,14094090387),(1083,1769619),(1084,14698381472),(1085,68726725271643),(1089,1153058409308528856),(1090,2292174755705008275632159359090732),(1092,26391030841369),(1097,139104932864184),(1098,495452589698629654),(1099,62127104729096),(1101,67077793439838),(1104,60480052568102),(1105,16040648878),(1107,33551491928950896100589612),(1109,563012082741321764),(1110,62129320009766),(1111,62129655382033),(1114,8389509214),(1117,563012082741321808),(1118,12818817118),(1122,62126970707985),(1123,1071953480082833553),(1125,127005942497455),(1128,1139506374780403872),(1129,16980025497),(1130,7517036615),(1131,9076843046387410083975),(1132,68727060881502),(1133,8389492828),(1136,60480052453414),(1137,7969714099905612619909),(1138,1031425481885761669),(1140,1107985025880760470),(1141,62129319575569),(1142,1040435979876712623),(1143,1040435979876737174),(1144,8389492795),(1146,62129655570480),(1147,9664077865),(1150,103365167284357),(1157,1153045214162182304),(1158,136903694483609),(1159,8389509182),(1160,125355601207437),(1161,126455917699124),(1164,12148088965),(1171,4612194978515151822873),(1172,563012082606710825),(1173,62127776063527),(1175,62128917282841),(1178,91812442480676),(1180,1139536612424048813),(1182,283753167957860360),(1186,1026918033095172228),(1187,37480611536681379444654146),(1188,26391030824985),(1189,62129320009798),(1190,508962289739964441),(1191,32040297616812779986280454),(1193,7584178256),(1195,563012082607079492),(1196,16912310332),(1197,68727060865084),(1200,8389484636),(1201,68725651243067),(1202,1026924081281564832),(1203,8412224257701534048281),(1204,12617949348),(1206,8389091360),(1209,2435204416456364179460),(1211,7181475876),(1212,981897982155882520),(1217,12617949353),(1221,59380540940356),(1223,68727664771117),(1225,770107),(1228,67076719501344),(1229,262472003526792244406432153644),(1232,119860593524822),(1233,108312969494662),(1234,127005539819670),(1235,22542538678277),(1236,1013429776952729733),(1237,454889953395154949),(1238,3221610528),(1245,7382483003),(1246,2271899778577775274351287710793772),(1248,43985028849689),(1249,262471701406026817888745537580),(1251,56631627382820),(1252,563017029805285453),(1256,14942340134597927993410),(1257,14610298741271156064322),(1263,112712559624337),(1265,1026922432013565992),(1271,9150566960191495512184),(1272,1859780),(1276,139104932864153),(1279,855785096015429767),(1281,972878685320454279),(1282,8412544059460740776068),(1284,68723436593188),(1285,127006747852975),(1286,68727060865116),(1287,1121526065091354820),(1288,92369111253032),(1289,1121523316177813639),(1290,9187519006122944765993),(1291,77380439942792452984569952),(1292,53332622811168),(1293,2150168177918503742550628370685956),(1294,62126970576913),(1295,1035925232349929606),(1296,563003285842878496),(1301,7584096323),(1302,136903760986136),(1304,8301967182757513920662),(1309,16711950546),(1311,15033098307),(1312,68723033915428),(1320,101166211080255),(1321,136903761199128),(1326,7584202769),(1328,7584145475),(1329,62129789599785),(1330,26391030702085),(1331,136904768684185),(1332,1107986674544197779),(1335,1040432680939102358),(1337,563000534513369133),(1339,828746454143213704),(1346,101166815166614),(1347,101166815191190),(1349,122603734704231),(1350,68726859505751),(1355,136904768684201),(1357,8781695141205238923414),(1360,32038674249289998237229062),(1362,62129789739056),(1365,454892702778335252),(1366,8560118009301034123397),(1367,140754468831411),(1368,15906218144),(1369,32040076413534073967444034),(1370,67077793480783),(1374,119687567288493311217205314),(1376,68727060881470),(1377,9076870067985173766183),(1378,454892702644117512),(1384,68725987008574),(1387,15089828501747556081668),(1388,309519165997544756919495245870),(1391,68726724976693),(1395,29140078370836),(1396,549493036447842323),(1399,67077122302031),(1400,12148048025),(1406,490917101146767368),(1408,62129319895062),(1409,6912958551),(1411,2150190453584401461496005454520324),(1412,53330475089945),(1413,7305658333200229924999),(1415,90712930852889),(1417,10738565181),(1419,147),(1423,901179),(1427,135252682408099),(1428,2150158270771006118243477641109550),(1430,68727060545581),(1431,14647106646730057334788),(1432,47833319546887),(1437,8388993063),(1448,20605326119331164229889256190315462700),(1449,6494042131851214160008),(1452,12819202210),(1457,1040431031470203030),(1458,123155436830816),(1460,67077793103919),(1462,51132458631176),(1463,490925348289396781),(1464,1819522976518586421),(1465,8187772975),(1468,10939727924),(1469,136349576364152),(1474,9150598490336890331256),(1475,1117016417612955768),(1476,1153060608197116066),(1477,76170886956420411942076580),(1478,828761848916770978),(1484,1677901841),(1485,7584186415),(1487,1044962114592628775),(1488,2150158273491163044391430960373764),(1489,1139503624591908997),(1491,138548599619708),(1492,74959046177398833338679416),(1495,9335183032362221281449),(1498,62126433869856),(1500,135252279730326),(1501,7584145425),(1502,508966136889974817),(1503,495452589698260999),(1505,13826056335),(1507,127005942448278),(1511,9335178526561893056684),(1516,36876037950913222093062188),(1528,20605326119331164229889256190315429929),(1531,9076870068535266394318),(1535,1062963875027648657),(1537,122105418752059091603234853),(1539,1677885457),(1540,138001461330070),(1541,508967235126427693),(1543,9445746397715132317841),(1544,1842034377115516977),(1546,1153045214363582624),(1551,53327991832584),(1557,1819512527600844832),(1566,1153060608130375884),(1570,88859811116179601865359365),(1574,29139205824517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695339 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc21c888509f1 0x194418c87c104e6 0x1db412583bf02da 0x1be212dc44d1326) (w 0x15c4030825b1042 0x88437682af0dfa 0x14437d86e90dea 0x22f40554061894e)) (q (w 0x1a1c3d386ed089a 0x18436881c10262 0x2ac15786fc8157 0x1bc2055c0510df6) (w 0xad437c821d03e2 0x70409886870f4e 0x1bb405580610da2 0x14437d82af0dfa))) (q (q (w 0x186098868701e6 0x7f2055c0d30a7d 0x2a2c0ae84790322 0x1be437e85710de6) (w 0x14437d82af0b62 0x4c64898a8c81a7 0x1bb409880d30ddd 0x14437d82af0dfa)) (q (w 0x8d4258405180c2 0x18611b83250462 0x34e21c89c908c5 0x161a098cbaf0b35) (w 0x6461ef84ef177a 0x25ca0f8c39b1059 0xb0c5dc41fd934e 0xbbc049421d8a8a)))) (q (q (q (w 0x54403b88570176 0xb8406c409384d6 0x1e8c104864507fa 0x50c05880af0152) (w 0x3e432240bb8d72 0x25c05d8221962e 0x26c094815b0132 0x115c22c87a28177)) (q (w 0x1ae45ac80ba8253 0x2fc1e940bb8132 0x8d604b8220817f 0x32205fc057017d) (w 0x90405f80630786 0x8d40a58247049e 0x4bc3228125003a 0x25c04d815b10a2))) (q (q (w 0x10c2031c0af0176 0x25c0ad82410442 0x2f402a88c6817f 0x2f405f80c8817b) (w 0xf141e88129015e 0x56c05d88790f46 0x1912031c0630136 0x18e04b8063162e)) (q (w 0x50a05ec6b916b1 0x82409180bd0442 0x25c04c86b900c6 0x2ec43c87a30162) (w 0x4b2031c09b02b6 0x18e090806302b6 0x258a058c0070ec5 0x246402840bb85ea))))) (q (q (q (q (w 0x2fe0038764817b 0xad20a1c27f15d1 0x142110c05500a6 0x85414d421f843e) (w 0x1a7211ac2fd04e6 0x28644a3424788de 0xace0038726855f 0x1c92166c0070e45)) (q (w 0x2e2c13642df800e 0xb860d384c5090a 0xba2195ca150dad 0x36c2fe433f90be) (w 0x21ac19f4351852e 0x4da1b3c4850aae 0x12dc43541378f6a 0x7fc0fd84850aae))) (q (q (w 0x284a1b9c01905c2 0x7ec1b982e91146 0xd9400c813705c2 0x1c3a170c4c5090a) (w 0xe0c17f43658a12 0x4c26284850aae 0x131424287f505c2 0x121409b42e185c2)) (q (w 0xc396832b06e7 0x1314432801905c2 0xe0c00982fe85c3 0x9b43f48225034e) (w 0x13142428557141e 0x12dc509836685ff 0xcae0fd81ff1146 0x131424285af06ca)))) (q (q (q (w 0x16ca1dac8830032 0xed21e1c7230006 0xcac38743b5874e 0x12141e185af076a) (w 0x642628a671106 0xed629b87f28657 0x283c112885f034d 0x1c8a136c26d0032)) (q (w 0xd9a1e2c0030b5e 0xe2c1b281ff0afe 0x6424287d90706 0x12f425d81c9098a) (w 0x220c1e2826d0656 0x1314242855714ce 0x7fc2bf426d8032 0xe2c20083650c52))) (q (q (w 0x12143ec82ff0706 0x16cc50b82ab098a 0x9b424384a7083a 0x12f40e484bb0032) (w 0xcae2428557098a 0xbfa1b3c28b0e7d 0x7ec3878365074e 0xbfe26284851146)) (q (w 0x7fc25b84010aa9 0xaac1c187e906ca 0xbfc25f8177038a 0xcac20e85b3142e) (w 0x12142438557094e 0xb8400c826d098a 0xc20e872282ef 0x1314136817710ca)))))) (q (q (q (q (q (w 0xb8a0bbc2e10032 0xdcc0bb41ff82ba 0xadc2a8813682ef 0x4de0e082c90aae) (w 0xf0c0018aa50e59 0x8645e7426d8b66 0x9542d9826d053e 0x9b626484b48433)) (q (w 0x6c10d841d0431 0x142c54b86bb0592 0x15442a4848d0706 0x4dc12788a30e2a) (w 0x141210cc4c902ee 0x86455681f300a6 0x154453781c10036 0x4dc12788a30e2a))) (q (q (w 0x29bc07982c90992 0x93c45187150aa2 0x7ce09b84c90592 0xf0c0018b090d19) (w 0x2d6441f826d0b66 0xc3c35d801b04aa 0x1324164813701e6 0x4dc5568418826f)) (q (w 0x13240e082c90036 0x1ea454d877700be 0x132416481c103e6 0x2104428817880bf) (w 0x37406d81ae826f 0x6be1808381020e 0x4f20f9cad70791 0xfc423e421993a2)))) (q (q (q (w 0x20d401e8a048437 0x5dc14182c5007b 0x1444028424f80be 0xbec1df424f849e) (w 0xaae165839684db 0x93e0bb824f0d22 0x93a170c17f1069 0xed414b424f883a)) (q (w 0x235c18284bc85ff 0x1ecc4d283150ac2 0x155c0e480f9015a 0x11d2182c54f0aa6) (w 0x19140e789a90252 0x107443b83bd060a 0x215c1fe867302ba 0x5dc28882f91476))) (q (q (w 0x107401e4129849e 0x14401ec283058a 0x4a602f81770252 0x4a4127c28f0515) (w 0x27e4001872c8253 0x107421786e2860b 0x144182828b05f2 0x202201ec03d0e8e)) (q (w 0xb1400d88cb1076 0x4a401e43058506 0x4e201ec05f02ee 0x216c12b8775086e) (w 0x54c094c1e9089a 0x1cec3b287570e2e 0x17c00786e3007a 0x1a434c413982ee))))) (q (q (q (q (w 0x17c007803d0272 0x10ba09cc72d02ee 0x4a43b241e985f2 0x1a640a9872d0016) (w 0x1b8c18281390596 0x17c39d87170eae 0x25343a54129807a 0xc4b34139924e)) (q (w 0x4a409cc0510272 0xc560bb82c50596 0x1a3449480030d39 0x4a40bb83150d22) (w 0xc5616280510596 0x41209dc13b0af1 0x54c09d80e501b6 0x10dc274818f07ca))) (q (q (w 0xc0431541058f7a 0x4ee06d80ff08fe 0x63c0a981f3020d 0x10dc082813b09d2) (w 0x1b9c082c7bd1022 0x1a1436b81530016 0xc5436f86d30db6 0xb2c094805f02ee)) (q (w 0x14209dc2c500a2 0x3ec09c418f8926 0x4e60bb828d0252 0x61c0798159022d) (w 0x3c3468a2d04ce 0x4640b2867e822f 0x99c0eb806500f2 0x61c494869d0842)))) (q (q (q (w 0x5dc02f813b022e 0x5e203cc1390252 0x46450180ef010a 0x45e21081650886) (w 0xbe408b83690ce5 0x1a44392800f0e96 0x17c09d813900f2 0x1b5a03cc12902ee)) (q (w 0x1d743334139801e 0x54c0824117822e 0x1b4c36f81170d0a 0x4ec09c86e70dae) (w 0x5dc03c86db0252 0xc14028407980be 0xb840ee407980f2 0x1a434741058db2))) (q (q (w 0x1cfa034c581020a 0x1a63918069001e 0x1c8c007892906cd 0x1ccc03480510db2) (w 0xf40bb805f0252 0xc391400f80f2 0xb1402889290e7e 0x1ccc36c800f0596)) (q (w 0x17c01e812900f2 0x20ec099400f82ee 0x20a41a78204807b 0x1a6052805080bf) (w 0x444471807f0669 0x2960e7801680f3 0xba2082c3d506b5 0x1fec3f9406380c6))))))) (q (q (q (q (q (q (w 0x13a40a087fe8223 0x5e00b8390822f 0x86010801d0711 0xfd2094c1690435) (w 0x4c1d2812d012e 0x4e62bb83a8825b 0x12f209dc83b00a1 0x5a059c4bf0166)) (q (w 0x144c56c4017803a 0x50630681b4803b 0x161a0bbc43d12c1 0x1420bcc2fd16de) (w 0xb2444941b5859e 0x7ce17c87c0839f 0x32c05783030265 0x25c0ad80370076))) (q (q (w 0xee1c28c3c806f 0x86e27484ef07cd 0xb3e00780730db9 0x2832150c2a100a1) (w 0x7bc2f542e19566 0x1f5c30086ac83df 0x156415443018c2e 0xa1c02842a981c6)) (q (w 0x4561658114850f 0x11fa165c43708c9 0x2a41d243038d7e 0xa040a3814b063a) (w 0x1454119852e860b 0xcae003875e862b 0x43219ac21511e9 0x37418c82990052)))) (q (q (q (w 0xdc2014c5bd06a2 0x14214cc1f107be 0xa7c0284195832a 0xa8e1518050853f) (w 0x1420d0c1a100a1 0xb1402842bd857a 0xa961528050858b 0x142153c2a700a1)) (q (w 0xb04028419b8336 0xb0e16180508583 0x142141c28300a1 0x68c028419d833a) (w 0x6960d280508347 0x69a16ac28d05a9 0xc2402841a7851a 0xc1e18380508613))) (q (q (w 0x1421a8cbb900a1 0x20fc0284365906a 0xe26472805086e7 0x1421c5c70100a1) (w 0x16e4028439192d2 0xe964f18050872f 0x1421d3c83300a1 0x9dc02843b58ffa)) (q (w 0xef64c1805084ef 0x1421e1c68900a1 0x23a402843c58f2e 0xf4646980508793) (w 0x1421e9c8ef00a1 0x1e7402843db96c6 0xfd65c6805087e7 0x2a200c7ab00a1))))) (q (q (q (q (w 0xa34012400b851a 0x13e146804e804b 0x142207c96500a1 0x20040284285850a) (w 0xe14680028833 0x142171c28d05c5 0xccc02840198032 0xd7e146835e8667)) (q (w 0x1421e3c3c700a1 0x1adc028443188de 0x118e5788050888f 0x142123c24700a1) (w 0xa340ff421d843a 0xa36154805083ff 0x97a01ec03d00a1 0x2b0c1b740518aba))) (q (q (w 0x3dc32b42a983aa 0x252436b446f81f2 0x6e425184c702fe 0x14943938343090a) (w 0x22d446c84e70e4a 0x11ee4d0827312b6 0x13a455a887b05c1 0x8cc59442e18ae2)) (q (w 0x2ad4296887b05ae 0x161445a890f04e6 0x924064448d8ae2 0x32609d8169047e) (w 0x22aa124c2f304d9 0xec41a5418d831a 0xba2136c7c104e6 0x84410641218242)))) (q (q (q (w 0xd2e2a382a2841b 0x3a20c0c18115f9 0xe7c27c40e98612 0x5b64e8816c8923) (w 0xaaa249c9990bc5 0x108e39182ab8846 0xbbc17c859d0e61 0x1cbc22e8422892f)) (q (w 0x22c0af81188847 0x9ae1358aa48233 0x1c9a08cc1190cdd 0x1cbc396800f1776) (w 0x28b439782d30232 0x298a08cc72f01f6 0x1cb425ac3e50a1a 0x108c391800f0e4e))) (q (q (w 0x46639781190dae 0x21ba211c3490811 0x12de32b8787050e 0x195c25c859f0cdd) (w 0xa9c1f9817f034a 0x1c8c1b4866e8977 0xbbc089816102be 0x3c425b41138976)) (q (w 0x1c8c1b4866f02be 0x6943c38113083e 0x1c8a078c4bb05de 0x994202841f0f96) (w 0x108c32b84b90cde 0x3c422382a3050e 0x108a078c4bb05de 0x1e62089c19d088e)))))) (q (q (q (q (q (w 0x9dc1ae81130f0e 0x1242078c0f10dae 0x7dc5048adf030e 0xffc1fe80168227) (w 0x14e02982be802f 0x1d9a0b0c2f905fd 0x113424a41a59046 0x944196876084ef)) (q (w 0x1be037810c84a3 0x7fc41c80190db9 0x102404b81ab07ee 0x2e641a4866713e2) (w 0x1b5c0ae80e31422 0x8440b78ab283ff 0xe7c36986df17b2 0x145c2b8858904e6))) (q (q (w 0x7e40f1416f916a 0x48c104822f03d6 0x96c36c815d025e 0x1a8436f83530452) (w 0x68c17d82f30da6 0x129417c82ef0722 0x1b7c363826d0db6 0x2a3445a84530da6)) (q (w 0x2a842574123894a 0x14e41fc816f05f6 0x16941a98411082a 0x1b7c18983110246) (w 0x8a40f54123894a 0x1134229851904da 0x48c3b6890f06a6 0x48e25286d30dbe)))) (q (q (q (w 0xbbc17c8019081d 0x68e0f7832282df 0x10320cbc169032d 0x1b5c003855d02ba) (w 0x7ae00b840483c7 0x78e0f1840b0746 0x5a40f7c5b108f9 0x102c19c8a1d0cce)) (q (w 0x1b5c37180070aba 0x59c0f741f983c6 0x1c2ae81f90d0a 0x17a0f1c1e30dae) (w 0x5bc36e41ef8ae2 0xd5442e802882df 0x814307830f05aa 0x1db42ad81ff0032))) (q (q (w 0x1b6c1cf84131326 0x256c3e0827304da 0x208436e816f16e6 0x1b7c2b883c10246) (w 0x1c22e855d0da6 0x107c34284a502ba 0xa60f186e30dae 0x10dc2f188210fad)) (q (w 0xedc00481231326 0x92c54686d30dbe 0xa436c844d01a6 0x1f5a0b7c4a50ae2) (w 0x48c2f7846707ca 0x2a3436986df02a6 0x15c422680d30496 0x5bc3e883f9094a))))) (q (q (q (q (w 0x1b72091c0290db2 0x2d641cb88ed0b2e 0x129401486d906e6 0x1a143d382830d42) (w 0x1b7c18041238246 0x1f0421b801d01a6 0x48c2b887f305f2 0x1b64546824b1326)) (q (w 0x5be36984a50052 0x1d1429e817903dd 0x10dc00e816f15de 0xbe43e089930fe6) (w 0x2a342b8824b01a6 0x129436986df10d2 0xa609180290db2 0x10dc108896d0925))) (q (q (w 0x54c5b983270872 0x15c417c87c10fe6 0x5be22482ca8247 0x47a014c0290dad) (w 0x16a438c84530626 0x1b5c369889b163e 0x3c36e850d0ae2 0x47e37180290dca)) (q (w 0x10141fb828d1071 0x3c36e811f05f2 0xa4372841d0dae 0xb744758666823f) (w 0x16bc23b86e302c6 0x3c36e811f0516 0x47e01486e5083a 0x1b5c01482cf0dc9)))) (q (q (q (w 0x47e371811f0db2 0x19aa0f1c2c50801 0x111401486e5001e 0xa637186d7023e) (w 0x98c14a82150a59 0x134550411f85ee 0x24e1f4809283f3 0x1720ffc3d90a55)) (q (w 0x17628683151256 0x303a108c519121d 0xc3c309425b88b2 0x1b2c543839684c7) (w 0x2dea136c2c10506 0x1a72136c26d017a 0x266a143c6991046 0x23642c28b1f0626))) (q (q (w 0x15c4410850d1582 0x45c0ae868e8517 0xef448880290266 0x2e6c1778249054a) (w 0x6434884e912b6 0x1a540b9828b0d26 0x114c1dd41178506 0x1a62146c3b30a2e)) (q (w 0x1a34003869d022e 0x14341f08028822f 0xb3e00787270e5a 0x99c00788f50e4d) (w 0x218216ec0290e5a 0x1cb416e84e7092e 0xb3c39185af0052 0x1c8c162889285bb)))))))) (q (q (q (q (q (q (q (w 0x11ba16ec2dd059e 0x11e417384731352 0xc5c05781fb0d62 0x76c029808c85e7) (w 0xeb406180c7006e 0x13fc04d83f1155e 0xc5c17984570042 0x3c3588b89015e)) (q (w 0x544337825b0ab2 0x53c2ae81190d1a 0xb3c39185af05ba 0x8420e8128806f) (w 0x19bc12d80370076 0x16bc16e814f02a2 0x46434682cf0e46 0x6d420040378aba))) (q (q (w 0x1df4337403b806e 0x2a1c071846f1746 0x1ac40a988030592 0xdc2ae81190d1a) (w 0x2360e7872280a7 0x4c2029c03700a6 0x126c23741298a02 0xdc26586b1101e)) (q (w 0xdc02984cb0252 0x11ac27582188253 0x1c9428683e501da 0x1bfc39481530252) (w 0x14c00787270e5a 0x157408c868d0076 0x22ba01bc037011a 0xb0c078403b87d2)))) (q (q (q (w 0x92411989ac80a7 0x5bc31383810346 0x2362b88155070e 0x18f2076c19d0051) (w 0xfcc38e40f187ca 0x4c62b680288253 0x1cd4338826911d5 0xecc366419d8e76)) (q (w 0x20c01441a388a6 0x2de14180b68107 0x26ea088c1870221 0xc4c5b441b585ae) (w 0x76e1f288ba839f 0x2c9c15b81bb0275 0x302167c2c10506 0x90a060c23f0716))) (q (q (w 0xb0c11342d78e12 0x8841b98b5885bb 0xf241fa42f38506 0x53c08780350696) (w 0x3cc07d80450586 0xbcc438865e85ef 0x114161810f043a 0x15641a8421d81f6)) (q (w 0x3cc17b821c85e7 0x75a10ec2dd029e 0x12dc0148ad10636 0x1fe032807f0116) (w 0x1fc33a85970cdd 0x10c4087815505ee 0x118c0bf814f07a2 0x114141839707b6))))) (q (q (q (q (w 0x87416180f301f6 0x268c07c89fe80ff 0x2c5c204834b062e 0x1514141833d072e) (w 0xadc00f80288117 0xa8418b817f059e 0x45c19e83970546 0x7e045807f0506)) (q (w 0x22e33081530ce1 0x8760a881550d1d 0xe5c05e80af0181 0x68404b8b59056e) (w 0xbcc39e40c18712 0xbde179869a859f 0x1fc00f82cf02a6 0x3062ac80c0859f))) (q (q (w 0xa0c022869b0cba 0x1cf40608b6485f7 0x3dc17d81530d6a 0x87404582cf01f2) (w 0x7c03f814f0506 0xfbc1f8812c8117 0xba4019c0af0066 0x30607b80f9047e)) (q (w 0xe2404b838b0185 0x10d45bd8b8504da 0xadc23685410ab2 0xa0c18b80af0182) (w 0x2de414183968183 0x22c00f814f0182 0xadc13289348183 0x2f45ac817f0052)))) (q (q (q (w 0x3dc32e837306ca 0x1a6c330855901f2 0x7c03f8283008a 0x22b433d40458182) (w 0x19cc5ac82b7035a 0x19d400a83890342 0x3dc00785590046 0x1140a8867d01f2)) (q (w 0x5600f82830182 0x7c0a882f30cf9 0x7c03f82f7002a 0x541794023802a) (w 0x2f604d835a808b 0x2d6409d81a10251 0x1c72060c6cb062e 0x72c50f88710066))) (q (q (w 0xf4c15a826d0a8a 0xf12019c0c1057a 0xaf415a82210192 0x21644a2829e8183) (w 0x2d6409d83a70d3e 0xd1c5c280c1062e 0x1b2c01980130152 0x22c00a8023008a)) (q (w 0x4e0a78283003e 0x5627a81f11315 0x4c16281170d35 0xccc074401f80fe) (w 0x166a011c14f0506 0x70c0108c0909fe 0xc2443c88d11462 0xce0748b5901f2)))))) (q (q (q (q (q (w 0xe4409780390241 0x8c0198309078e 0x10c3654023829e 0x8e00982c50046) (w 0xce0a482b10289 0xc5c5ac80a30079 0x1161a781a28087 0x22e4c98535129d)) (q (w 0x135c0eb81d5042a 0x22c0c1874a8183 0x7540eb80c104e6 0x11ec398408b92b2) (w 0xcc4020808b0e5a 0x102419c834502ea 0x8fc03282bf0a8a 0x8bc06380c304aa))) (q (q (w 0xf409a813f05de 0x26c19489df0086 0x11e41b584450042 0x2c5c00d80290506) (w 0x16c400f814f04b6 0x4c16082c50046 0x115c0548032807b 0x4b401082e9024a)) (q (w 0x2c5c12d803d07e2 0x4c16285b1029e 0x6433940338046 0x1ffc254848b0cea) (w 0xf640f89c114c6 0x1db445a83190475 0xf41ea8479088a 0x1fc0a7816b0b2a)))) (q (q (q (w 0xa4011867f0b62 0x544019867b0582 0x8e00982c5003e 0x13a4019c3c30e7d) (w 0x143439a80190e66 0xc24103403d8e76 0xec44cd83a88087 0x22d417883130632)) (q (w 0x10c39f84f1121e 0xf458f818b0732 0x16d439b870309ce 0x8c162873b04ce) (w 0xb04014801f02a6 0xb843b6403d8026 0xcc4ad82790632 0x23d439a80190e66))) (q (q (w 0x1cec133803d0a62 0x1c0c16080290b6a 0x4c16280230e6e 0x1cfa009c01f02a6) (w 0x7ec013401f859a 0x8141a981ee8047 0x5bc4e140339326 0x3ec005403d9332)) (q (w 0x10e16180b68017 0x96a03fc16511c5 0x1a41e1408b82c6 0x2de2ac811480d3) (w 0x1062060c4d70c95 0x13643eb40c385f2 0x32626b89bc818f 0x72074c15b026d))))) (q (q (q (q (w 0x15c45b9401d8a2a 0x1e60b2807881ef 0xe8208ac3590519 0xdec02c411789de) (w 0x486169802880b3 0xa2094c2710051 0x132c014412d832a 0x4d62638028825f)) (q (w 0xa209bc2c90051 0x224014413b84de 0x21e04380288113 0xa2040c0810051) (w 0xb1c014413f8336 0x5261608028828b 0xa20b1c1df0051 0x704014416b8376))) (q (q (w 0x60e0cc802882df 0xa20c5c19f0051 0x7340d44029837e 0x6660e681a6832b) (w 0x13320cdc1cd09a5 0x73416a419f839a 0xbf40c082728343 0x69e07684a08347)) (q (w 0x127425082250331 0x6ee0b784be8353 0x6fe14182c30541 0x1a020ddc55b0375) (w 0x71c5628a090092 0x70603d818710ce 0x30aa0e1c2f90f9d 0x1d20e3c15104c2)))) (q (q (q (w 0xc542f140758466 0x15c421c844f08be 0x5ac12082b48397 0x58c53482e8839b) (w 0x58e0a280890106 0x77e33e8583112d 0xd4c0ef41ef970a 0x188c1ca42078ea6)) (q (w 0xfc41a18bfe842b 0x1d8c47a8752843b 0x874273876304ce 0x81c397421d883a) (w 0x107c34d821d0ec6 0x26c0ef4207883a 0x1d4c20f83530d36 0xeb420e87630e5e))) (q (q (w 0x1d4c1a9876303de 0xd0c397841f0d36 0x7fa0efc385083a 0x52422341ef8a1e) (w 0x15cc3f980ed0812 0x5a4589858a83ff 0xec0f7867d1566 0x7fc38d875b08ba)) (q (w 0x13fc241841d0ece 0x1d4c1c981df09ce 0xd0c20e8763040e 0x314429867c8077) (w 0x6ec3ec805700b6 0x4d43b184850706 0x16c1ba8bf680b7 0x13fc24187670ab6))))))) (q (q (q (q (q (q (w 0x4d40dc8441034e 0xec1c284850706 0x69202dc343083a 0x16c00c869b0016) (w 0xec3b1841f0e5e 0xd7c1d6405b883a 0x54433e83f10136 0x1a6c005805b029e)) (q (w 0x10741a1872f083e 0x2e01d80190076 0x1a7201dc3f90a7d 0x1544048405b800e) (w 0x38c15a82bb061e 0x19e2ad816f00ce 0x9fc58380490169 0x61c55581ed0212))) (q (q (w 0x1cea048c86700f6 0xba2062c18703ba 0x2de2a983ff016e 0x206a0b4c13f08c5) (w 0x69609a84850316 0x197c077816310c9 0x58e2ac80830112 0x3cc0b181210f25)) (q (w 0x69e0b5820882c7 0xba20b1c42102c5 0x87a07ac0f501de 0x57c0ce41bb8d6a) (w 0x58c00780f30886 0x2dc42f819e82bf 0x21942108405016f 0x2d4447a4163801e)))) (q (q (q (w 0x1a5c08e41dd8a1a 0xa2c39d411d8a1a 0xb3439f87370e06 0xed20efc15f0e7a) (w 0x29440de40ed81da 0x1cd40b781450e06 0x3bc0b4865e83db 0x156c14180430576)) (q (w 0x77c39a816f028a 0xb3439f81df03da 0x6ea021c15f0e7a 0x3be0ef87350ab6) (w 0x128c0bf81d10e75 0x1fcc27384850692 0x3cc15f81ad0ae2 0x3bc0de830f0ab6))) (q (q (w 0xb3439f80430e06 0x77c39a815f0e7a 0xffc0b880d88377 0x156c24281bb05d2) (w 0x3cc0de830f015a 0x77c39a870301de 0x57c39e82cd0e7e 0x1d644cd803281b3)) (q (w 0x16243f9839f1252 0x37a019c57105f2 0x6142eb832f0286 0x290414b85eb077e) (w 0x1ccc06c827b0456 0x6f418880f70066 0x1c0c02180ef05f2 0x1cfc2b880fb0e6e))))) (q (q (q (q (w 0x77c0af873d059a 0x10e17a823c8067 0x13bc50483cd0701 0x187c1a040d995b2) (w 0x36431580011662 0x105a000c4e909de 0x218206cc16f026a 0x4c16182830186)) (q (w 0x62c097843e8187 0x3c39a88310e66 0x2d9408e40ef8e76 0x1cd439d80ef06a6) (w 0xc4c10840ef801e 0x3be09b80ee823b 0x1e2445a838f0471 0x15c424088a70b52))) (q (q (w 0x264094822c8287 0x224174415f8306 0x4b415340838106 0x1c8a044c149060e) (w 0x30441c040338066 0x5c6215842c825b 0x5820c1c1ad11c1 0x57a0ddc0430182)) (q (w 0xcc347415f8a02 0x26409480ca83a3 0x111450d40cb82b6 0x77e47e82a48253) (w 0x207c297819b173d 0x9a41f480511112 0x4c19240518aba 0x21c17441ed87da)))) (q (q (q (w 0x76443140878102 0x33c0c941d980f6 0x169413541938b7a 0x4020f7c3eb09aa) (w 0x1f1406041018036 0xd041dc41ff8456 0x193c0c280c90c42 0xbd40898a090f8a)) (q (w 0x15c40fb827d15be 0x69a089c4370872 0xae415a820b0512 0x2040148b0a830b) (w 0x20609a849e8053 0x4be09b812f0ad1 0x6c18781850bd5 0x82414482b8830b))) (q (q (w 0x1d8a0d3c01b16b2 0x67c43241f78fa6 0xc2c0af419f801e 0x8e00d802282bf) (w 0x81e1f783f10041 0x2d4a105c4b306f1 0xc41a042118276 0x82600d82088063)) (q (w 0xe5a10ec01b1005 0x6c5ac421f8036 0x3600d800c844b 0xb9a115c01b11a1) (w 0x6c013422d8036 0x1e600d8078804f 0x82200dc01b05ad 0x4ae108821d0256)))))) (q (q (q (q (q (w 0x2e1a098c1370261 0x82623e84770882 0xd4c286818301ad 0x1d6c38d8ab281af) (w 0xd4c30384290426 0x2aca0c1c75300e6 0x114c45a422f812a 0x18ec21d42398a26)) (q (w 0x181c109842908a6 0x1d6c38d807306a6 0x1d9c00187530e5e 0x60c39742138e5e) (w 0x8ee1cf87f28307 0x189c55981530279 0x8ee2b8823a847b 0x8241b0800b0e09))) (q (q (w 0x69409a84170e3a 0x1d22005c16f090a 0x16c43b1800b12b6 0x2e58b815d0b02) (w 0x128c0d5803905c5 0xe6174835f0692 0x3e415a830f07d9 0x1d2424280390392)) (q (w 0x2c5c00581a11252 0x109c21b873d02ba 0x1d6c38d823b047a 0x16040c1869b05f2) (w 0x84c11c87630426 0xfa005c72f0ec6 0x21c5bd83490316 0x57c116403f962e)))) (q (q (q (w 0x23ac33e803f807e 0x11142868b1f025a 0x1d4c3b1860708a6 0x1d6c39787670006) (w 0x60447a412d8e36 0x1c6c03d826703ba 0x1d4c34d860708a6 0x4b439787670006)) (q (w 0xfa096c7490ec6 0x1d2409683df14c6 0x19f430384450a1a 0x1d9c00187531776) (w 0x1434363872f0ec6 0x1cbc3b380030ea6 0xc3a987190ec6 0x7cc39787630ece))) (q (q (w 0x140c1d6400b8016 0x1214040403f8146 0x11fc3b08c1e8103 0x28842258abd0702) (w 0x313456b40a382a6 0x2bbc21c8381035e 0x4b60a9857110b6 0x4b2051c3cb0145)) (q (w 0x1d84431412d9442 0x119c58183dd0702 0x54c2f7844d0bfe 0x1f241e78bc282bf) (w 0x86c28787f88303 0x43a0c1c5310a5e 0x514033410f8106 0x1cbc0398753089a))))) (q (q (q (q (w 0x10cc176845a80cf 0x2bc11685430f2a 0x8ac33e8181038a 0x7dc5588155044a) (w 0x156c2da844d0202 0x56407980730ea6 0x2be22e872f0ec6 0x178a0aac26703d9)) (q (w 0x14540aa83110fbe 0x15c417588b50aca 0x2bc3b3415587ca 0x1d8c03383c102aa) (w 0x1134005875b0e36 0x2c5c08740678e5e 0x2be0a280f302b2 0x602087c1c91615))) (q (q (w 0x2ea20a2c34d04c6 0x242c4f74085810a 0x3620c0cc1508fa 0xf54531418b869a) (w 0x1d4a0d5c44508ea 0x16c433e8bbb004a 0x1cbc58b8181010a 0x90c0b3841f0ec6)) (q (w 0xa7400580670e7a 0x19c39e800b01e6 0x21dc03c84048017 0x107c0b3838d0036) (w 0x46434640258486 0x1e62ac813080cf 0x143438c8bf111e9 0x256c3a0408584ce)))) (q (q (q (w 0x1c64129411980f2 0xdc39841318782 0x20e0418156806f 0x1a4c090842110ee) (w 0x3c39a884d02af 0x3bc09b82768303 0x3be00580370302 0xda041c1210105)) (q (w 0x1cd20c0c00b109a 0x2c01b800f1602 0xc2c26e80e8835f 0x674222815b045a) (w 0xd9c00787350c0e 0xdc0c081af01c6 0x2432077c0ef0016 0x334349415982b2))) (q (q (w 0xdc039800b001e 0x33607781d10016 0x141a077c2af08c9 0x8c0d38225039a) (w 0x119c078808702b6 0x1f740718b17089a 0x3c3a8813711aa 0x1cec3b2855902a6)) (q (w 0x8e00580cd006e 0x1d443ab871702bd 0x33439d8023001e 0x299a011c00b006e) (w 0x56201bc00f016e 0x8c05bc69914a6 0x2c127800b019a 0x1c942ac812e8047))))))))) (q (q (q (q (q (q (q (q (w 0x8c2c081db0b66 0x336005800f0e4e 0x332078c0f905d1 0x4dc06b40cd909a) (w 0x33439a87230046 0x28a066c00b001e 0x4b2051c0e501ce 0x1d5c38b802302a6)) (q (w 0x1cb4005800f0ea2 0x8a066c0cd0e76 0x1ffa06bc0cd124e 0xbe409840e789de) (w 0x3c39a87370e06 0x2c01180d70e46 0x54c05182ac81af 0x2e82051c7570e2e))) (q (q (w 0x11942f7810b0872 0x28c0a982cb0756 0x1d5c38b802300f6 0x33406b873b0e5a) (w 0x33600781568147 0x28c0e8844d00cd 0x3c039869281af 0x2c21081d100ce)) (q (w 0x172c03e412d8146 0xf9c1b786230056 0x217c1748041106e 0x20c43b83e50d22) (w 0x100a015c8770f9a 0x12044ab83390b9a 0xf8c1a984390056 0x19c00582f9019a)))) (q (q (q (w 0x35c05181d10046 0x39c316402b825a 0x1f6494835307ca 0x10e41a983e50305) (w 0x5cc03e856507c6 0x1f634a826707ca 0x20e00781590d25 0x19e011807d00cd)) (q (w 0x19c01bc0370809 0xac005812d0106 0x352015c0a303a2 0xac05b40678872) (w 0x7e2015c0a30016 0x2b0445683130622 0x1e4392818d1296 0x2c00787290e4e))) (q (q (w 0x1074007811880fb 0x1e43a1408385f2 0x11744a58a610262 0xbe403e808306a6) (w 0x8c005802b083a 0x1f6090822680f3 0x6b4041c407057d 0x111422b820102ea)) (q (w 0x2e40ba80828147 0x51c0a58305024a 0x57423781b70146 0x1c9442f8ac1061e) (w 0x107439385591252 0x8c005800f0056 0x1584110408380f2 0xfc0d4835b044a))))) (q (q (q (q (w 0x5d42a7847d0136 0xd1c0fa82070042 0x215c33a81970152 0x217c174815d01f2) (w 0xac20e88770e82 0x24a417c800b001e 0x181a05bc0790046 0x10740ae850d0356)) (q (w 0x6dc05183048173 0x2da051c15d01f2 0x1e401580830172 0x5f40cc40838016) (w 0x5d44858561093e 0x10142a7877b10be 0xdc34940b7883a 0x29743304037801e))) (q (q (w 0x1434560830f0146 0x217c17489290d22 0x107443b86910ab2 0xd7c05b40a39252) (w 0x59c1218227033e 0x1e404180370146 0x2c20e80230b02 0xcdc0c240378056)) (q (w 0x42c19180e301ca 0xbe40a880770bfe 0x107418e81ea80ef 0xba407c802880f3) (w 0xd8c03c8457014a 0x4dc03b867b032e 0x21dc03e86990ab2 0x3c3ab8717083a)))) (q (q (q (w 0x2c01580370e5a 0x89435740778046 0x101c01f83d706b6 0x8410381750136) (w 0x19ec0cb80a9068e 0xbe40ae80f904ea 0x10bc3a3833f0e8e 0x3c20e88770ab2)) (q (w 0xaac34c403f85f2 0xac0118077007e 0x852005c0370016 0x1341ca402395ae) (w 0xde1078c0a8057 0xfe289844f0b4d 0x113c312839b008d 0x21343e9813d0432))) (q (q (w 0x54c51583e5125e 0x136003872c808f 0x1c5c09180778eca 0x11e005802d008e) (w 0x1f4c235839f0431 0x1dc0a9850d125e 0x2c01681e10246 0xb340054047808e)) (q (w 0x4d424280b280ef 0x256c338873302b6 0x1dc39f82f910ae 0x11c39d816f0ab6) (w 0x10f203cc0470e6a 0x15c446c83b10b0a 0x1dc39f82f90f82 0x143439b813d0c62)))))) (q (q (q (q (q (w 0x7c00540778e76 0x18d4178845480fb 0x23645b883b10636 0x1f417c8ac10516) (w 0x1cdc381807900ee 0x1a32023c0470e76 0xfc04e40038006 0x10e421b80f705d6)) (q (w 0xbe43e08571037a 0x5cc34980030d3a 0xe34786950d32 0x1cc3464077808e) (w 0x11c34c868f00ee 0x136026800a808f 0x99c02681230ec9 0xb416c815303b2))) (q (q (w 0x2c00f802d808e 0xe04148803a803f 0xcb412880b5065e 0x36c0e087230782) (w 0xb641d588630216 0x1cdc03d85710532 0x222402486ea8077 0x42413382f901ee)) (q (w 0x15c4175807b05b2 0x74a024c73b0e6e 0xa4c31085c30056 0xb6405d85890c22) (w 0x96449e8b688057 0x3f4117802a809b 0xf0402480dd01b6 0xb6401d80c50e46)))) (q (q (q (w 0x13439b829905d6 0xae03d873b0ae2 0xf0435f8b030001 0xac286848d0e46) (w 0x1cdc00f8571009a 0xb6403d802d0e76 0x11840aa401f808e 0xfc16c82f90f82)) (q (w 0x7c001402b8ae2 0x1a64023868f096a 0xacc3aa4003803e 0x81c05e8020803f) (w 0xa41a38361005b 0x38c17780e90152 0xa60ae81070022 0x84402080970cad))) (q (q (w 0x37406d80270b86 0x19bc58b80870052 0x1bfc09e815d0126 0x11bc04b812a8053) (w 0x49c10380cb045a 0x4aa01dcb17010e 0x84103809b0196 0x21c01d845908ae)) (q (w 0x53c0a8866f162e 0xc39887270052 0xaec18589388043 0x872014c55b178e) (w 0x11bc07483491416 0xb7c337802901f2 0x2b140d681510836 0x99c0d0888903b2))))) (q (q (q (q (w 0x1ca4010807b0aba 0x86398800b0006 0xefc1db86051169 0x1f0431081170a4a) (w 0x1fcc40a896d01ee 0x15c417582f916e2 0x11ea023c6ff0053 0x10f421383b10116)) (q (w 0x16c43e0866f0c62 0xbe40a88b710322 0x11742ae8571008e 0x8400185810016) (w 0x860108581013e 0x6cc13f88a10325 0x183c2fd860308fe 0x440358071036a))) (q (q (w 0x46286810d020e 0xf641ef81390f6d 0x11e02e8313039e 0x12623483350535) (w 0x231c07182810a3d 0x42c09d831702d6 0x183c06d847f004e 0x78402384a70022)) (q (w 0xdc5da401188ba 0x2c7c52e866f0022 0x8428680030e62 0x12ac0fc84ac8023) (w 0xa5c18c8778804f 0x2c7c013853b0a66 0x252c1ca40278a1a 0x36c08185c306ae)))) (q (q (q (w 0x1844310802701ba 0xea013c50d163e 0x47c29b889b088a 0x1cc40a8866f004e) (w 0x784001845d008e 0x440a780210a1a 0xde01b80488023 0x15c4175811d004d)) (q (w 0x8400881e10052 0xd5c0d884b08023 0xde2868036804f 0x298c47a83df09f9) (w 0x1944075830d04ce 0x6d430883bf0b8a 0x1ec08480370dd6 0xb64023850d004e))) (q (q (w 0x300c4a4403b88ba 0x36c2e18267163e 0x1174023803b01ba 0xc286802705b2) (w 0x4639480110042 0x121409a8ba70415 0x73c002874b034a 0xcac14b827b0a6e)) (q (w 0x2c0b7855b0932 0x2a41a3802c8043 0xbbc42080e9174e 0x2c5c04580870042) (w 0x16c4603867f02ba 0x1c00f80030aba 0x16f2010c00b0022 0x412013c603188a))))))) (q (q (q (q (q (q (w 0xe415484c300ae 0x7ec04c84850a42 0x22c5e3874b035a 0x16c40d080911112) (w 0x19fc58b8ae704ce 0x53c071855b00a2 0x8403d88630212 0xc2ae8007003e)) (q (w 0x2c00884990656 0x6d40428aa08043 0x14ec2998297039e 0x80c01b88e1177e) (w 0x8428688310782 0x2c008832b0932 0x11fc29183708043 0xc421e837d049a))) (q (q (w 0x3dc31086310c1e 0x13c408d82f916e2 0xa6c13f84ef09d2 0xbe40b081c3052e) (w 0x5da016c04308ba 0x82018c37706fe 0x860088003005a 0x2e9c0dc8bc3068d)) (q (w 0x694242813501b2 0xf7c0948478805b 0x374053403787aa 0xdc2bc403b81b6) (w 0xb41ce87fe808f 0x11c1b8874b0282 0xec2a68095006e 0x16c41af867f0116)))) (q (q (q (w 0x1c00f815d0126 0x8406d80dd0aba 0xc1e084990656 0x852016c00b0022) (w 0x2efc44a876101fe 0xb41a9850d1062 0x37400580110932 0x2cbc1b6402d8042)) (q (w 0x1f0201bc1410c56 0x2dc4014819102f6 0xa62b885d105f2 0x19dc07480410b6d) (w 0xc41f482ef0c6e 0x374014895312b2 0x11742e8858101b6 0x44010802d0006))) (q (q (w 0x8607f80228023 0x2043a380f70009 0x58414d84e702fe 0xbe438b87570ea2) (w 0x1600580070eca 0x22c06c80ad0fb1 0x5e433d874704f6 0x5ec2f581c709ee)) (q (w 0x9cc2d8830f073e 0x15742b881bd0f82 0x1d9417c875108ba 0x1cb438b8757000e) (w 0x1cb400180050016 0x9c32640058022 0x2441cf84f901ca 0x70c57381610212))))) (q (q (q (q (w 0x5ea011c07b0c36 0x68c13985eb073e 0x8c17c81bd0f82 0x1c3b2800500f6) (w 0x2c001845d0e5a 0x1600887570e2e 0x243a011c0110e59 0x8d445385e3046e)) (q (w 0xd4c08a8b030452 0x29cc0a140278086 0x2acc01b853d0176 0xe0406e83030dee) (w 0x2c0c11480270c56 0x1d9435f8353022a 0xc22e8023000e 0x1400887570e2e))) (q (q (w 0x4634680058016 0x1a44277818b0409 0x9cc07b83111042 0x5cc0de857112b6) (w 0xbe434c86930d2a 0x14008804f0d3a 0x1a540b9828a8047 0x14011869900b6)) (q (w 0x2dc2011c0110016 0x24a4348825f0bee 0x1a6422e855d050e 0x13c34e80230d2a) (w 0x1400580030022 0x2c02d80108007 0x33c0004029800a 0x2b042468895046e)))) (q (q (q (w 0xf0458180270a1a 0xc014801106a6 0x5cc34c86950046 0x274c2444001800a) (w 0x2cec0ea40038caa 0x2ea002c5710466 0x2a3439b40118226 0x1c39f402389b2)) (q (w 0x15c44cd805e804f 0x174c00285c08053 0xbc04780df00da 0xa5414d86c504fe) (w 0xa2002c1871412 0x1f0407b8311073e 0x236a014c1e504e6 0x1db43d8801d0396))) (q (q (w 0x10e4122402d921e 0xde11a81ba8063 0xc201dc0af0001 0x1f443a2804b0bca) (w 0x7fc29e827f0f02 0x34c1888437003a 0x2a3422687c104e6 0x5cc125857115a2)) (q (w 0xbe401d800101f6 0x139c0798100803b 0x12d43ff85b5003e 0xf94005803b0aba) (w 0x1cb439880010066 0xc5c00682de8083 0x2c01d81d7030e 0xa740328055057e)))))) (q (q (q (q (q (w 0x15142a9878705d2 0x21dc2028783071a 0x420f81670486 0x1cb401d82670e62) (w 0x1b4047400d8082 0x9740d1827f14ca 0x10e401b80c103fe 0x3dc3e082730022)) (q (w 0xec00080fb02e6 0x46006848705f2 0x1c9408884f70009 0xec00080fb0022) (w 0xcc00682f90e52 0xac43040058002 0x34394803b05f2 0x1600280010066))) (q (q (w 0x5a008c1e90075 0x1c942388405081a 0x2c2ae841f0022 0x140b3800d0b02) (w 0x2c05f80058002 0xec0f7867e801b 0xe2008c0010066 0x51400f8485021e)) (q (w 0x3cc0b284b5089a 0xcc01d8b17099e 0x2c00280070022 0x6b442340118002) (w 0x1d2c0cd801f0fde 0x40198011096a 0x2c00280070aba 0x231401d40118076)))) (q (q (q (w 0x5e00082430672 0x4400b80250cfd 0x140038001001a 0x74019400d8016) (w 0x14003809f0002 0xc82002c00d0016 0x15415f830f11ee 0x942a28553053a)) (q (w 0xd24202801b05d2 0xbe401d824310ee 0x4002841f001a 0x1420f81e90e8e) (w 0x2e006803b0002 0x15142a980d10539 0x21dc202801b05d2 0x4121841f0692))) (q (q (w 0x90c19c88c48023 0x1401d800b0002 0x138c03f8062802f 0x4400b867301e6) (w 0x4002841f03d2 0x3400583ed061e 0x2c0c45340018076 0x41e840058d8e)) (q (w 0x3b2005c0010862 0x82006c0010292 0x218c1a9810b005e 0x34008c07b0a6a) (w 0x1cc400c8013003e 0x1c7c005869d090e 0x2c3c15240178002 0x99c14180010612))))) (q (q (q (q (w 0x2c006868d0e5a 0x5e0008017000e 0x14b40ee821710c1 0x1d4c303850d08a2) (w 0x1c6c24380190026 0x1cbc00083c104ce 0x5e00b800d0ec6 0x3400dc07b0509)) (q (w 0xd9c162855902a6 0x400b800b0d3a 0x5c00081e28017 0x114063400b8016) (w 0x2acc0f88b6c802f 0xe640f889c0803b 0x15c446d898f0192 0x8600081fc803f))) (q (q (w 0x10dc30486ad018d 0x17bc12580230062 0x113454680d308ca 0x1a32012c57108ba) (w 0x5a015c00100a6 0x1f0406984370186 0x2a34125844d09b6 0x6fc17782c30ae2)) (q (w 0x13e200bc00b0002 0x193c12488f110c2 0x288431383810bc6 0xebc1e581e700c2) (w 0x11c43bd89790026 0xd4c34a800b090e 0x5cc00680170d26 0x5c21280010032)))) (q (q (q (w 0xac006817303a2 0xbe00082dc802f 0x2c0c114896d0bc5 0xc61a98061022a) (w 0x1a540b9801303ce 0x400c86930002 0x340058017005e 0x1f4c01240178056)) (q (w 0x7400f402b889a 0x38200ec57100f6 0x183c06785d50bbe 0x79c12b896d0216) (w 0x1ec394801310c6 0x5c006800b0002 0x8c44b6894e803f 0x4c4b9802114ca))) (q (q (w 0x4407280010e9a 0x218c19681e70216 0x416c807b0026 0x640058487003e) (w 0x2e0008017001a 0xe2458b80f106a1 0x2c2ac82c50506 0x6c34c400b8002)) (q (w 0x400982c50ab2 0x4600082a2801b 0xa9200bc0010541 0x414140198002) (w 0x7e00083508037 0xdca019c0010f85 0x430540378002 0xee00082da8073)))))))) (q (q (q (q (q (q (w 0x87a020c001031d 0x41d240438002 0x1260008284808f 0x118a025c00100d1) (w 0x4123404d8002 0x14600082c2809f 0x4fa029c0010589 0x400940558002)) (q (w 0x15e00081488027 0x22202dc001037d 0x40b4405d8002 0x600081de80bf) (w 0x17aa030c17f0031 0x1d4192831302da 0x25b43ac8999011a 0x1842031c5710796))) (q (q (w 0x42032c3cb02da 0x19427d401180aa 0x271c247820d0676 0xc8c18f83270622) (w 0x7c2ad87270902 0x4c394805f0f0e 0x5fc02887250dfe 0x2c02d82ef009a)) (q (w 0x3cc53b866e80ab 0x654193803504ca 0x14401b82ef00aa 0x4c00d804d00b6) (w 0x87400b40358016 0x17411282b502d6 0x1cc200bc0570036 0x44237801700c6)))) (q (q (q (w 0xd4346804100ae 0x1ca400d86ff0e4a 0xd6391800b0026 0x13a459688f10059) (w 0x13c3c38016805b 0xbbc430895b00be 0x1c94009868d00b6 0xc4c03340378016)) (q (w 0x2834410896d007e 0x5c3988571005a 0x10402b801108de 0x1c943918013006e) (w 0xd400d87290dfe 0x1c027402d8016 0x17c07a8016806b 0xb402780350d36))) (q (q (w 0x5cc0098024806b 0x2a12012c02d006a 0x10c01ac05702d6 0x1c0088ba7006f) (w 0x5a003c0570036 0x15c00d801116f6 0x1e01680070ece 0xb40a98a3f0055)) (q (w 0x163a003c007004a 0x1d4400bc01b0ab2 0x3c016844d0e8e 0x1e0058007026e) (w 0x9602780b10059 0x105425482d10075 0xfe43d8824d02e2 0x3ba015c481089a))))) (q (q (q (q (w 0x18642de403b82a6 0x934015800305ca 0x2450c803b0aee 0xcb420989930bde) (w 0x1d2c3af871f04ae 0x2c40058153089a 0xe003802d004a 0x34c12581e70079)) (q (w 0x4c004c44d0ae2 0x1c0b9802d0046 0x8c00440258006 0x940a9802d147e) (w 0x5a001c003000e 0x58c34886930066 0x3c003802d089a 0x122004c00b0006))) (q (q (w 0x54c2ac805300f6 0xe00180070012 0x1d2a003c0bf0ec5 0x26005874905be) (w 0xb400180130fa9 0x1cf4025873e8007 0x2c001802d004e 0x445b28036801f)) (q (w 0x5e001801b00ae 0x26ac29f83f90ee1 0x8e2e180390312 0x3941fd80ab020d) (w 0x1c0c24081150046 0x183c30881d1065a 0x1ccc2b8875904ae 0xc009896d0e6e)))) (q (q (q (w 0x532011c00b005a 0x84037402581ca 0x253c01285c30043 0x95c19686110046) (w 0x1d64009896d002e 0x1cdc38181d10e66 0xb4001800f0ae2 0x2c39240038016)) (q (w 0x1d2c1478008801f 0x1a42004c00b0006 0x5e0058003005e 0x10c58b80f10069) (w 0x11c011c01b0022 0x16400e40278016 0x79c0188029008a 0x1c1c22e8013004e))) (q (q (w 0x3c00b80030e86 0x8a004c00b0012 0xb64002400f80ae 0x243968571002a) (w 0x9401085bc800b 0x56196860f129e 0x25644bb82ef00c1 0x25b400282d9002a)) (q (w 0x160400d801304ae 0x1cb400485710eb2 0x641118194800b 0x600581330002) (w 0x3a004c02f0005 0x1c0048699000a 0xc15580058e5a 0x7c43b80f0800f)))))) (q (w 0x6c001841d0022 0x26002855900a6 0x2400280070019 0x5740508000800b) (w 0x3c00d80050026 0x6 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h63 h64 h74 h78 h79 h91 h96 h100 h106 h107 h110 h120 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695339 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1064 85),(R u106 Z2145 106),Z3500⟩,⟨Z173,(R Z1256 u27 27),(R u57 Z2490 57),Z3920⟩,⟨Z570,Z1533,Z2797,(R Z4084 u107 107)⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z3158,Z894⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1107 85),(R u106 Z2265 106),Z3639⟩,⟨(R u78 Z291 78),(R (R Z1337 u74 74) u122 122),(R Z2591 u122 122),Z3982⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2856 u120 120) u127 127),Z4100⟩,⟨Z926,(R Z1931 u166 166),(R u63 Z3226 63),Z926⟩⟩,⟨⟨Z88,(R u85 Z1157 85),(R (R Z2354 u14 14) u42 42),Z3752⟩,⟨Z400,(R u91 Z1422 91),Z2645,Z4006⟩,⟨(R u79 Z766 79),(R Z1737 u42 42),(R u121 Z2935 121),Z4141⟩,⟨(R u91 Z971 91),(R Z1983 u167 167),Z3323,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1196 32),Z2439,Z3895⟩,⟨(R (R Z484 u14 14) u42 42),(R u85 Z1478 85),(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨(R u79 Z810 79),Z1810,Z3096,Z4159⟩,⟨Z1026,Z2025,Z3427,Z1026⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 (R Z1075 u69 69) 85),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3506⟩,⟨Z181,(R u121 (R u91 Z1274 91) 121),Z2548,Z3926⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1545 78),(R Z2803 u120 120),Z4088⟩,⟨Z899,(R u101 Z1894 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z899⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1111 85),(R u37 Z2278 37),Z3663⟩,⟨(R u79 Z331 79),(R u91 Z1368 91),Z2613,Z3990⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1666 1) 37),Z2875,(R Z4127 u107 107)⟩,⟨Z932,(R u101 Z1938 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z932⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),(R u63 Z2385 63),Z3774⟩,⟨Z404,(R u91 Z1429 91),Z2682,(R Z4010 u120 120)⟩,⟨(R u79 Z774 79),(R u106 Z1758 106),(R u121 Z2939 121),Z4145⟩,⟨(R u91 Z982 91),(R u101 Z1988 101),Z3328,(R u91 Z982 91)⟩⟩,⟨⟨Z149,Z1201,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨(R (R Z533 u15 15) u27 27),(R u85 Z1490 85),Z2764,Z4036⟩,⟨(R u78 Z818 78),(R u36 Z1831 36),(R Z3100 u122 122),(R u78 Z818 78)⟩,⟨Z1035,(R u36 Z2030 36),Z3445,Z1035⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),Z2185,Z3524⟩,⟨(R Z193 u100 100),Z1296,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3932⟩,⟨(R Z613 u74 74),(R u63 (R u32 Z1557 32) 63),Z2813,Z4092⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),Z3193,Z904⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1130 21),(R Z2299 u173 173),Z3670⟩,⟨(R u79 Z335 79),(R u91 Z1373 91),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3998 u107 107)⟩,⟨(R (R u78 Z721 78) u110 110),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4131 u107 107)⟩,⟨Z946,(R u37 Z1959 37),(R (R (R Z3312 u96 96) u120 120) u127 127),Z946⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1171 85),(R u63 Z2394 63),Z3817⟩,⟨(R u1 Z411 1),Z1436,(R (R Z2698 u100 100) u120 120),Z4017⟩,⟨(R u32 Z794 32),(R u36 Z1771 36),(R u121 Z2943 121),(R Z4150 u120 120)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z3390,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z156 36),Z1220,Z2478,Z3909⟩,⟨(R u79 Z543 79),(R u32 Z1501 32),Z2768,Z4042⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 (R u57 Z3106 57) 63),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1039,Z2052,Z3470,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3559⟩,⟨(R u78 Z287 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2583,(R Z3936 u120 120)⟩,⟨(R Z617 u74 74),(R u32 Z1609 32),(R u63 Z2824 63),(R Z4096 u120 120)⟩,⟨Z922,(R u37 Z1908 37),(R (R Z3207 u110 110) u122 122),Z922⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1142 21),Z2343,Z3743⟩,⟨(R Z349 u69 69),(R u91 Z1390 91),Z2636,Z4002⟩,⟨(R u79 Z762 79),Z1712,(R u57 Z2926 57),Z4136⟩,⟨(R Z962 u27 27),(R u37 Z1970 37),Z3318,(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z126 65),Z1189,(R u79 Z2417 79),Z3825⟩,⟨(R Z455 u74 74),(R u21 Z1452 21),(R u37 (R u21 Z2716 21) 37),Z4025⟩,⟨(R u79 (R u78 Z804 78) 79),Z1782,(R u121 (R u91 Z3029 91) 121),(R Z4155 u120 120)⟩,⟨Z1016,(R u36 Z2017 36),Z3420,Z1016⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1234 u96 96) u120 120),(R Z2485 u110 110),Z3913⟩,⟨(R u91 (R u79 Z555 79) 91),(R u32 Z1513 32),Z2776,(R Z4046 u120 120)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1878 37),(R u63 (R u57 Z3118 57) 63),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3475,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1065 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3501⟩,⟨Z175,(R u121 (R u91 Z1265 91) 121),Z2511,Z3921⟩,⟨Z576,(R u78 Z1536 78),Z2798,Z4085⟩,⟨Z896,(R u101 Z1889 101),Z3167,Z896⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1108 85),Z2268,Z3641⟩,⟨(R u78 Z293 78),(R (R Z1338 u74 74) u122 122),(R Z2592 u122 122),Z3983⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2862,(R Z4124 u107 107)⟩,⟨Z927,(R u101 Z1932 101),(R u63 Z3227 63),Z927⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1158 85),(R (R Z2355 u14 14) u42 42),Z3755⟩,⟨Z401,(R u91 Z1423 91),Z2646,Z4007⟩,⟨(R u79 Z771 79),(R u106 Z1755 106),(R u121 Z2936 121),Z4142⟩,⟨(R u91 Z979 91),(R u101 Z1985 101),Z3325,(R u91 Z979 91)⟩⟩,⟨⟨Z139,(R u32 Z1197 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3898⟩,⟨Z512,(R u85 Z1481 85),(R u101 (R u85 Z2745 85) 101),(R Z4030 u120 120)⟩,⟨(R u79 Z812 79),(R (R Z1812 u100 100) u107 107),Z3097,(R Z4162 u120 120)⟩,⟨Z1029,Z2026,Z3428,Z1029⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1076,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3517⟩,⟨Z184,(R u121 (R u91 Z1277 91) 121),Z2560,Z3927⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1546 78),Z2806,Z4089⟩,⟨Z900,(R u101 Z1895 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z900⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1112 85),(R u37 Z2281 37),Z3665⟩,⟨Z332,(R u91 Z1369 91),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3991⟩,⟨(R u78 (R Z718 u74 74) 78),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4128 u107 107)⟩,⟨Z934,(R u101 Z1941 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z934⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),Z2387,Z3810⟩,⟨Z405,(R u91 Z1430 91),Z2688,Z4012⟩,⟨(R u79 Z775 79),(R Z1761 u100 100),(R u121 Z2940 121),Z4146⟩,⟨Z985,(R u101 Z1995 101),Z3359,Z985⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1202 32),Z2467,Z3904⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1493 85),Z2765,Z4037⟩,⟨Z821,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z3101 u122 122),Z821⟩,⟨Z1036,Z2031,Z3446,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),Z2188,Z3525⟩,⟨Z247,Z1305,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3933⟩,⟨(R Z614 u74 74),(R u63 (R u32 Z1562 32) 63),(R u63 Z2814 63),Z4093⟩,⟨Z906,Z1905,Z3199,Z906⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1131 21),(R u101 Z2317 101),Z3690⟩,⟨(R u79 Z343 79),(R u91 Z1375 91),Z2625,Z3999⟩,⟨(R (R u78 (R Z723 u74 74) 78) u110 110),(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z4133⟩,⟨(R Z957 u27 27),(R u37 Z1960 37),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z116 65),Z1180,(R u63 Z2399 63),Z3820⟩,⟨(R u1 Z414 1),Z1440,(R (R Z2699 u100 100) u120 120),Z4020⟩,⟨(R u32 Z796 32),(R u36 Z1773 36),(R u121 Z2944 121),Z4151⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2009,Z3412,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1229 u96 96),(R Z2482 u110 110),Z3910⟩,⟨(R u91 (R u79 Z544 79) 91),(R u32 Z1504 32),Z2769,Z4043⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),(R u57 Z3111 57),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1040,(R (R Z2058 u100 100) u120 120),Z3471,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1104 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613⟩,⟨(R u78 Z288 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2586,Z3937⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1614 32),Z2829,Z4097⟩,⟨Z923,(R u37 Z1910 37),(R (R Z3209 u110 110) u122 122),Z923⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1144 21),(R Z2350 u42 42),Z3746⟩,⟨(R Z379 u136 136),(R u91 Z1391 91),Z2641,Z4003⟩,⟨(R u79 Z763 79),(R u36 Z1724 36),(R u57 Z2927 57),(R Z4137 u120 120)⟩,⟨(R u91 Z967 91),(R u37 Z1971 37),Z3319,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1191 32),(R (R Z2429 u107 107) u127 127),Z3854⟩,⟨Z462,(R u21 Z1458 21),(R u37 (R u21 Z2719 21) 37),Z4026⟩,⟨(R u79 (R u78 Z805 78) 79),Z1783,(R u121 (R u91 Z3040 91) 121),Z4156⟩,⟨Z1021,Z2019,Z3422,Z1021⟩⟩,⟨⟨(R u36 Z161 36),Z1235,Z2486,(R Z3914 u120 120)⟩,⟨Z565,(R u32 Z1515 32),Z2777,Z4047⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),(R u121 Z3137 121),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),Z3491,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1066 85),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3503⟩,⟨Z178,(R u121 Z1268 121),(R u121 Z2516 121),Z3922⟩,⟨(R (R Z586 u28 28) u140 140),(R u78 Z1543 78),Z2799,Z4086⟩,⟨Z897,(R u101 Z1891 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z897⟩⟩,⟨⟨Z35,(R u85 Z1109 85),(R (R Z2274 u100 100) u107 107),Z3649⟩,⟨(R (R Z322 u5 5) u15 15),(R (R Z1339 u74 74) u122 122),(R Z2593 u122 122),Z3984⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2863,(R Z4125 u107 107)⟩,⟨Z929,(R u101 Z1934 101),(R u63 Z3231 63),Z929⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),Z2382,Z3756⟩,⟨Z402,(R u91 Z1424 91),Z2675,Z4008⟩,⟨(R u79 Z772 79),(R u106 Z1756 106),(R u121 Z2937 121),Z4143⟩,⟨(R u91 Z980 91),(R u101 Z1986 101),Z3326,(R u91 Z980 91)⟩⟩,⟨⟨Z141,(R u32 Z1199 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3899⟩,⟨Z516,(R u85 Z1482 85),(R u101 (R u85 Z2746 85) 101),Z4031⟩,⟨(R u78 Z814 78),(R (R Z1813 u100 100) u107 107),Z3098,(R Z4163 u120 120)⟩,⟨Z1030,(R u36 Z2028 36),Z3430,Z1030⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1077 21),Z2181,Z3519⟩,⟨(R Z191 u100 100),Z1288,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3930 u107 107)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1548 u96 96),(R u63 Z2811 63),Z4090⟩,⟨Z901,(R u101 Z1896 101),Z3186,Z901⟩⟩,⟨⟨(R u1 Z43 1),Z1128,(R u37 Z2284 37),Z3666⟩,⟨Z333,(R u91 Z1370 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3992⟩,⟨(R (R u78 (R Z719 u74 74) 78) u110 110),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z4129 u107 107) u120 120)⟩,⟨Z936,(R Z1957 u110 110),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z936⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1169 85),(R u63 Z2388 63),Z3813⟩,⟨Z406,Z1434,(R (R Z2696 u100 100) u120 120),Z4013⟩,⟨(R u79 Z776 79),Z1765,(R u121 Z2941 121),Z4148⟩,⟨Z989,(R u101 Z1996 101),Z3378,Z989⟩⟩,⟨⟨(R u36 Z151 36),Z1205,Z2468,Z3905⟩,⟨(R u79 Z539 79),Z1496,Z2766,(R Z4040 u107 107)⟩,⟨Z830,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z3102 u122 122),Z830⟩,⟨Z1037,Z2035,Z3447,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1083 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3545⟩,⟨(R (R Z268 u5 5) u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2579,Z3934⟩,⟨(R Z615 u74 74),(R u91 (R u79 Z1591 79) 91),(R u63 Z2815 63),Z4094⟩,⟨Z920,(R u37 Z1906 37),(R (R Z3205 u110 110) u122 122),Z920⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1133 21),(R Z2325 u110 110),Z3694⟩,⟨(R u79 Z344 79),(R u91 Z1388 91),Z2627,Z4000⟩,⟨(R u79 Z757 79),(R u101 (R u65 Z1703 65) 101),(R u57 Z2924 57),Z4134⟩,⟨(R Z958 u27 27),(R u37 Z1961 37),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z958 u27 27)⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R Z2404 u15 15),Z3821⟩,⟨(R u1 Z420 1),(R Z1446 u96 96),Z2700,Z4021⟩,⟨(R u32 Z797 32),(R u36 Z1774 36),(R (R u121 Z2945 121) u122 122),Z4152⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2011,Z3415,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z158,(R (R Z1230 u96 96) u120 120),(R Z2483 u110 110),Z3911⟩,⟨(R u91 Z546 91),Z1507,Z2770,Z4044⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1874 37),(R u57 Z3112 57),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1044 21),(R (R Z2060 u100 100) u120 120),Z3472,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1105 85),(R u106 Z2261 106),Z3632⟩,⟨Z289,Z1325,(R Z2588 u122 122),Z3938⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1620 32),Z2851,Z4098⟩,⟨Z924,(R u37 Z1911 37),(R (R Z3210 u110 110) u122 122),Z924⟩⟩,⟨⟨(R u65 Z71 65),(R Z1154 u151 151),(R (R Z2351 u14 14) u42 42),Z3747⟩,⟨Z391,(R u91 Z1392 91),Z2642,Z4004⟩,⟨(R u79 Z764 79),(R u36 Z1725 36),(R u57 Z2928 57),Z4138⟩,⟨Z969,(R u37 Z1972 37),Z3321,Z969⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1193 32),Z2435,Z3866⟩,⟨Z473,(R Z1470 u157 157),(R u37 (R u21 Z2720 21) 37),Z4027⟩,⟨(R u79 (R u78 Z807 78) 79),Z1785,Z3052,Z4157⟩,⟨Z1022,(R u36 Z2022 36),Z3424,Z1022⟩⟩,⟨⟨Z162,(R u57 Z1242 57),(R Z2487 u110 110),Z3915⟩,⟨Z566,Z1518,Z2778,Z4048⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1882 37),(R u121 Z3138 121),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1061 85),(R u121 (R u106 Z2096 106) 121),Z3495,(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1068 85),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3505⟩,⟨Z179,(R u121 Z1271 121),Z2541,Z3923⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1544,(R Z2802 u120 120),Z4087⟩,⟨Z898,(R u101 Z1892 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z898⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1110 85),Z2276,Z3661⟩,⟨(R (R Z324 u5 5) u15 15),(R (R Z1340 u74 74) u122 122),Z2594,Z3989⟩,⟨(R u78 Z700 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2869,(R Z4126 u107 107)⟩,⟨Z930,(R u101 Z1937 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z930⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),Z2383,Z3773⟩,⟨Z403,(R u91 Z1428 91),Z2677,(R Z4009 u120 120)⟩,⟨(R u79 Z773 79),Z1757,(R u121 Z2938 121),(R Z4144 u120 120)⟩,⟨Z981,(R u101 Z1987 101),Z3327,Z981⟩⟩,⟨⟨(R u36 Z148 36),(R u32 Z1200 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3900⟩,⟨Z521,(R u85 Z1488 85),Z2753,Z4032⟩,⟨(R u78 Z816 78),(R u36 Z1825 36),(R Z3099 u122 122),Z4165⟩,⟨Z1033,(R u36 Z2029 36),Z3443,Z1033⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1078 21),Z2183,Z3521⟩,⟨(R Z192 u100 100),Z1293,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3931⟩,⟨(R Z612 u74 74),Z1553,Z2812,Z4091⟩,⟨Z903,(R u101 Z1901 101),Z3188,Z903⟩⟩,⟨⟨(R u1 Z44 1),Z1129,(R u37 Z2291 37),Z3668⟩,⟨(R u79 Z334 79),(R u91 Z1372 91),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3997 u107 107)⟩,⟨(R (R u78 (R Z720 u74 74) 78) u110 110),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4130 u107 107)⟩,⟨Z943,Z1958,Z3302,Z943⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1170 85),(R u63 Z2390 63),Z3816⟩,⟨(R u1 Z408 1),Z1435,(R Z2697 u100 100),Z4014⟩,⟨Z777,(R u36 Z1770 36),(R u121 Z2942 121),Z4149⟩,⟨Z990,(R u101 Z1997 101),Z3385,Z990⟩⟩,⟨⟨Z155,Z1214,Z2469,(R Z3908 u107 107)⟩,⟨(R u91 Z541 91),Z1500,Z2767,Z4041⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3105,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1038,Z2046,Z3469,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1085 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3557⟩,⟨(R u78 Z284 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2580,Z3935⟩,⟨Z616,(R u91 (R u79 Z1596 79) 91),(R u63 Z2823 63),(R Z4095 u120 120)⟩,⟨Z921,(R u37 Z1907 37),(R Z3206 u122 122),Z921⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1140 21),Z2332,Z3742⟩,⟨(R u79 Z346 79),(R u91 Z1389 91),Z2630,Z4001⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1704 65) 101),(R u57 Z2925 57),Z4135⟩,⟨(R Z960 u27 27),(R u37 Z1969 37),Z3317,(R Z960 u27 27)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),(R u79 Z2412 79),Z3823⟩,⟨(R Z429 u137 137),(R u21 Z1449 21),(R u37 (R u21 Z2710 21) 37),(R Z4024 u107 107)⟩,⟨(R (R Z799 u14 14) u15 15),(R u36 Z1775 36),(R u121 Z3027 121),(R Z4154 u120 120)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2016 36),Z3418,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1233 u96 96) u120 120),(R Z2484 u110 110),Z3912⟩,⟨(R u91 (R u79 Z550 79) 91),(R u32 Z1511 32),Z2771,Z4045⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1876 37),(R u63 (R u57 Z3117 57) 63),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1046 21),Z2064,Z3473,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1106 85),(R u106 Z2262 106),Z3635⟩,⟨(R u78 Z290 78),(R Z1336 u122 122),(R Z2589 u122 122),Z3981⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2853 u120 120) u127 127),Z4099⟩,⟨Z925,(R u37 Z1913 37),(R u63 Z3225 63),Z925⟩⟩,⟨⟨(R Z87 u74 74),(R u85 Z1156 85),(R (R Z2352 u14 14) u42 42),Z3749⟩,⟨Z392,(R u91 Z1393 91),Z2644,Z4005⟩,⟨(R u79 Z765 79),(R u36 Z1728 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4139⟩,⟨(R u91 Z970 91),(R u37 Z1974 37),Z3322,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z129 65),Z1195,Z2437,Z3868⟩,⟨(R (R Z481 u14 14) u42 42),(R u85 Z1475 85),(R u101 (R u85 Z2736 85) 101),Z4028⟩,⟨(R u79 Z808 79),Z1791,Z3088,Z4158⟩,⟨Z1025,(R u36 Z2023 36),Z3425,Z1025⟩⟩,⟨⟨Z172,(R u57 Z1245 57),Z2488,Z3916⟩,⟨Z567,(R u78 Z1532 78),Z2796,(R Z4083 u107 107)⟩,⟨Z883,(R u37 Z1885 37),(R Z3155 u127 127),Z883⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2100 106) 121),Z3496,(R u85 Z1062 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
