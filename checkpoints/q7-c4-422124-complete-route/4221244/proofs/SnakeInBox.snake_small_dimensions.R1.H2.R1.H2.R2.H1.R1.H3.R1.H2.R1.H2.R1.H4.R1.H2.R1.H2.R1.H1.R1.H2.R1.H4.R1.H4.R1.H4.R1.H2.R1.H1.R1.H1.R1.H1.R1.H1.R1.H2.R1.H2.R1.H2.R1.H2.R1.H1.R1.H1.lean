import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2080943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342715) (lf 57349) (lf 57349)) (lf 1035923583082487942) (lf 40136939708425) (lf 1071983720075411622)) (node (node (lf 92919001325703) (lf 98967321215016) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 7449731143) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 13422649416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846776247694688404) (lf 531472590289027094) (lf 68727732019293)) (node (lf 237593) (lf 12953575611) (lf 6510338127) (lf 3195179))) (node (node (node (lf 4630585349) (lf 131951059927056) (lf 4630585349) (lf 4630585349)) (lf 128104984289445) (lf 128107668971721) (lf 7047258153)) (node (node (lf 86321394720901) (lf 13087703092) (lf 86321394720901) (lf 86321394720901)) (lf 26941055115281) (lf 53331750395977) (lf 62129856946225)) (node (node (lf 5838659591) (lf 15772336214) (lf 5838659591) (lf 5838659591)) (lf 8254890043) (lf 119311441666201) (lf 1827007)) (node (lf 4362280977) (lf 1614019) (lf 53332622934096) (lf 3326271))) (node (node (node (lf 1543577607) (lf 15771828248) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 1794253) (lf 1080992019110461640)) (node (node (lf 114910844559501) (lf 123158187999296) (lf 114910844559501) (lf 114910844559501)) (lf 132503030833321) (lf 114912724066449) (lf 811091)) (node (node (lf 84122707067016) (lf 131956831289446) (lf 84122707067016) (lf 84122707067016)) (lf 68723839311925) (lf 14698569883) (lf 3195139)) (node (lf 88253503491431971867082756) (lf 125907840311429) (lf 59930162274341) (lf 3293515))) (node (node (node (lf 22541666164743) (lf 15771861020) (lf 22541666164743) (lf 22541666164743)) (lf 12685025453) (lf 6241755149) (lf 68727060930637)) (node (node (lf 14161207443) (lf 15302418532) (lf 14161207443) (lf 14161207443)) (lf 1482931) (lf 14698569875) (lf 16980549813)) (node (lf 6241624093) (lf 106115557138589) (lf 68725718556701) (lf 3326229)) (node (lf 1026919682631049348) (lf 98531217821735768159698950) (lf 61029808365639) (lf 3342691)))) (node (node (node (node (lf 286727) (lf 92368640737296) (lf 286727) (lf 286727)) (lf 26940786647049) (lf 468414498119122952) (lf 57731273498697)) (node (node (lf 92918464454789) (lf 109962437656616) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 16040730831) (lf 13503521126143666995278)) (node (node (lf 86321931657349) (lf 14362001492) (lf 86321931657349) (lf 86321931657349)) (lf 9002857884217955877012) (lf 119311441649815) (lf 68727664902236)) (node (lf 204817) (lf 1564859) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 9463472261) (lf 92369177608216) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 112710479093893) (lf 123157382692916) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446953) (lf 53331750363153) (lf 4169459615997977296944)) (node (node (lf 118207768879239) (lf 126458870415456) (lf 118207768879239) (lf 118207768879239)) (lf 12819341499) (lf 119311374549144) (lf 2072817)) (node (lf 10625756967207180632080) (lf 1613893) (lf 15101272273) (lf 3227973))) (node (node (node (lf 4764917767) (lf 92369446043676) (lf 4764917767) (lf 4764917767)) (lf 1925295) (lf 1925327) (lf 1925227)) (node (node (lf 936845489248256136) (lf 15772155968) (lf 936845489248256136) (lf 936845489248256136)) (lf 132504104607913) (lf 132505178546321) (lf 2056437)) (node (node (lf 118757524684936) (lf 16912449643) (lf 118757524684936) (lf 118757524684936)) (lf 68723570810925) (lf 53332555817045) (lf 3293443)) (node (lf 95119098552453) (lf 1630279) (lf 486445941139210276) (lf 3244369))) (node (node (node (lf 40133852209157) (lf 12080021539) (lf 40133852209157) (lf 40133852209157)) (lf 15906218149) (lf 14027432077) (lf 110016824881924623630630988)) (node (node (lf 15944596496403) (lf 1925187) (lf 15944596496403) (lf 15944596496403)) (lf 1466515) (lf 46734814781461) (lf 7986798679)) (node (lf 990895282651873428) (lf 139100905971885) (lf 139103053766813) (lf 3195173)) (node (lf 56627600613383) (lf 118210990497927) (lf 4353927054535982596134) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 468400752277372936) (lf 128106595147973) (lf 62129454243881)) (node (node (lf 110512261111941) (lf 125355600674856) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 13893165199) (lf 132507192058063)) (node (node (lf 810731505810817156) (lf 876628) (lf 810731505810817156) (lf 810731505810817156)) (lf 12752142502) (lf 122609976533143) (lf 68726725247036)) (node (lf 794641) (lf 35738289143856) (lf 15101321423) (lf 3277107))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (lf 385069) (lf 745549) (lf 128108608659625)) (node (node (lf 113811198713999) (lf 15772057652) (lf 113811198713999) (lf 113811198713999)) (lf 91882494649641645491191824) (lf 101553901283135817486237712) (lf 16175145137)) (node (node (lf 963853893275631750) (lf 138553498501216) (lf 963853893275631750) (lf 963853893275631750)) (lf 1548349) (lf 6241869851) (lf 1974465)) (node (lf 811043) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3211591))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 1679437) (lf 1007723)) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320616) (lf 1728595) (lf 2056419)) (node (lf 120409073885339) (lf 95509714830349899919622172) (lf 68725718605853) (lf 3211529)) (node (lf 125905424130181) (lf 56630687899719) (lf 134705543946405) (lf 3244381))) (node (node (node (lf 40134926016521) (lf 688163) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 15906611405) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 16107724912) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834773) (lf 46734747664404) (lf 8255135803)) (node (lf 221207) (lf 9298023808194401697948) (lf 1135030266232520908) (lf 3326245)) (node (lf 96218610196615) (lf 127007486173319) (lf 131407277777095) (lf 3285391)))) (node (node (node (node (lf 106662426886276) (lf 123154966773776) (lf 106662426886276) (lf 106662426886276)) (lf 97318121824393) (lf 128106595147913) (lf 7584161893)) (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688745) (lf 1712209) (lf 131407143362735)) (node (node (lf 1677910023) (lf 123159664394326) (lf 1677910023) (lf 1677910023)) (lf 104465551376534) (lf 999917878962077846) (lf 9335178535360133824700)) (node (lf 6509797401) (lf 565315) (lf 1843297) (lf 3244349))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 876635) (lf 132506789388489)) (node (node (lf 3288473609) (lf 13087801408) (lf 3288473609) (lf 3288473609)) (lf 106114751783057) (lf 114912858284177) (lf 974899)) (node (node (lf 1677910025) (lf 131956697071716) (lf 1677910025) (lf 1677910025)) (lf 68723570860085) (lf 14967087323) (lf 16175079617)) (node (lf 29139809902597) (lf 97926681079912863791333380) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 6241755205) (lf 2056427)) (node (node (lf 3025491222364862709779) (lf 14362894422) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959857203) (lf 6107619411) (lf 1859763)) (node (lf 1286173) (lf 103916399665309) (lf 68725987057741) (lf 3178773)) (node (lf 125906229436549) (lf 56630151012359) (lf 9003056068993060733092) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 15435874339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 5436465223) (lf 139104127590573)) (node (node (lf 46731190509573) (lf 117661166649416) (lf 46731190509573) (lf 46731190509573)) (lf 32988906012692) (lf 52232641372183) (lf 2056411)) (node (lf 778263) (lf 4362592315) (lf 53332690034775) (lf 3260711)) (node (lf 127004935774343) (lf 8486466154191170060422) (lf 1071984270166999238) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 1384489) (lf 44535120453641) (lf 1908841)) (node (node (lf 110511187370119) (lf 105564391079976) (lf 110511187370119) (lf 110511187370119)) (lf 11879702671) (lf 7449862223) (lf 62129856897103)) (node (node (lf 86321931657363) (lf 15772221512) (lf 86321931657363) (lf 86321931657363)) (lf 1098981675319574692) (lf 531476438915268630) (lf 68727732019261)) (node (lf 237585) (lf 12953575599) (lf 6376087639) (lf 3244331))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 128104984289417) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 95117487743109) (lf 109963242962996) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 62127843418185) (lf 62129722499121)) (node (node (lf 10268893331) (lf 131955757547606) (lf 10268893331) (lf 10268893331)) (lf 4228341811) (lf 123709622395033) (lf 16846282943)) (node (lf 6509764625) (lf 1630403) (lf 15101321433) (lf 3350935))) (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 1925325) (lf 1080992019110461608)) (node (node (lf 792713258540826760) (lf 125357211287616) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751766673) (lf 123709085556881) (lf 811059)) (node (node (lf 972861642219094152) (lf 138553901154406) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723839311917) (lf 16846119067) (lf 3227907)) (node (lf 88255274378863047984037892) (lf 918844288368394372) (lf 486445941139456068) (lf 3342667))) (node (node (node (lf 40133852209159) (lf 131951865233436) (lf 40133852209159) (lf 40133852209159)) (lf 15906250925) (lf 14027432133) (lf 68727060930605)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 981902380672499858) (lf 16443547829)) (node (lf 103914386186381) (lf 139101174472885) (lf 105181121531399715726917660) (lf 3244321)) (node (lf 1368103) (lf 118211393167559) (lf 56631493189671) (lf 3178861)))) (node (node (node (node (lf 9518817198302440767492) (lf 98965710602256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128485) (lf 468418346611163144) (lf 57731273498665)) (node (node (lf 110510650499205) (lf 11274977320) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 14027448463) (lf 13503521126143666798638)) (node (node (lf 99516339658901) (lf 15033172052) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675319459988) (lf 122609976631495) (lf 68727664902204)) (node (lf 532505) (lf 1564847) (lf 15101321435) (lf 3178801))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (lf 1044928033423917192) (lf 8560262142083443769480) (lf 7047028777)) (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (lf 62125695639569) (lf 62127843385361) (lf 508967238012370992)) (node (node (lf 14429659287) (lf 15033262176) (lf 14429659287) (lf 14429659287)) (lf 12685107355) (lf 123159866572952) (lf 2072801)) (node (lf 303139) (lf 46734412161093) (lf 1013431976714764496) (lf 3260741))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 1794243) (lf 893035)) (node (node (lf 936845489248239752) (lf 131954281152576) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030800529) (lf 132506252353681) (lf 2007267)) (node (node (lf 118757524668552) (lf 16913358972) (lf 118757524668552) (lf 118757524668552)) (lf 68723570810909) (lf 68725987057755) (lf 3326211)) (node (lf 125905692598437) (lf 47834058006599) (lf 130307497681061) (lf 3293521))) (node (node (node (lf 40134925950981) (lf 12885426211) (lf 40134925950981) (lf 40134925950981)) (lf 15906349229) (lf 14832738501) (lf 110016382146554406048989228)) (node (node (lf 46730922074131) (lf 1597547) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 51132995510293) (lf 2056315)) (node (lf 990895282651873420) (lf 139100905971869) (lf 123709890863261) (lf 3227941)) (node (lf 10846892702916925472774) (lf 127007083520135) (lf 4353900032388126785574) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 109960827043856) (lf 1204359) (lf 1204359)) (lf 468400752277356552) (lf 110514274869385) (lf 7047274569)) (node (node (lf 92919001391241) (lf 126455112319016) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 16040845519) (lf 132507192058031)) (node (node (lf 1237015) (lf 1925204) (lf 1237015) (lf 1237015)) (lf 12752142486) (lf 999917878962176198) (lf 139105067180221)) (node (lf 794689) (lf 12953559217) (lf 14967070935) (lf 3309875))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 876621) (lf 132506789404873)) (node (node (lf 113261375774854) (lf 131953475846196) (lf 113261375774854) (lf 113261375774854)) (lf 106114751783081) (lf 101553901350691461298487312) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (lf 35738222026805) (lf 6376087635) (lf 1843393)) (node (lf 1351717) (lf 55531042086981) (lf 15504023779) (lf 3227975))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 5436448837) (lf 1941739)) (node (node (lf 3422724115) (lf 688195) (lf 3422724115) (lf 3422724115)) (lf 8855234388183685070992) (lf 5839167571) (lf 2056403)) (node (lf 119857237680274) (lf 95509714816837451367415836) (lf 53332555767885) (lf 3227913)) (node (lf 99517413499013) (lf 47833655336967) (lf 9003074085041039229124) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 14362001443) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 15906480269) (lf 132507057823949)) (node (node (lf 46731190542357) (lf 16912449603) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 414377900465750036) (lf 13946297033705294348346)) (node (lf 778267) (lf 9298023808194401632412) (lf 1135030266232520860) (lf 3162407)) (node (lf 127005338443943) (lf 127008023044231) (lf 131407277777063) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 126453501706256) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 114912455598217) (lf 62129454227529)) (node (node (lf 7379382255801213173892) (lf 138549740404776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416622097) (lf 53331750412361) (lf 16040714415)) (node (node (lf 5838675991) (lf 125358687682646) (lf 5838675991) (lf 5838675991)) (lf 1531963) (lf 999917328870719638) (lf 2056383)) (node (lf 4362313745) (lf 581699) (lf 53332690051153) (lf 3277117))) (node (node (node (lf 13221798021) (lf 125354526933016) (lf 13221798021) (lf 13221798021)) (lf 876591) (lf 12175328519692063703106) (lf 132506789388457)) (node (node (lf 5435957257) (lf 109964048269376) (lf 5435957257) (lf 5435957257)) (lf 132503030849681) (lf 123709085573265) (lf 1007715)) (node (node (lf 1677893641) (lf 138553766936676) (lf 1677893641) (lf 1677893641)) (lf 68723570860061) (lf 14832853147) (lf 138554573062336)) (node (lf 55528894308389) (lf 125907840344261) (lf 55531981545509) (lf 3195211))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 7315497029) (lf 1941613)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 5839151123) (lf 1728691)) (node (lf 33537051025429) (lf 139100906021045) (lf 68725987057693) (lf 3227925)) (node (lf 810742502202318980) (lf 56630687883271) (lf 9003074083391570215076) (lf 3162467))) (node (node (node (lf 84122371432583) (lf 1925155) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 6376005711) (lf 130307497500845)) (node (node (lf 46732801187861) (lf 123158724870216) (lf 46732801187861) (lf 46732801187861)) (lf 29140413874196) (lf 531476438915366982) (lf 2056379)) (node (lf 516111) (lf 4362592303) (lf 6510338139) (lf 3309863)) (node (lf 11745419399) (lf 8486466157489704943750) (lf 1071984270166999206) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 85771570872336) (lf 286725) (lf 286725)) (lf 26940786663461) (lf 44535120437257) (lf 62129454243941)) (node (node (lf 110512261111943) (lf 11274838056) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 4058707078566841466894) (lf 62129856897071)) (node (node (lf 99516071190675) (lf 131954818023496) (lf 99516071190675) (lf 99516071190675)) (lf 1098981675319574676) (lf 122610110881991) (lf 68727731888189)) (node (lf 532509) (lf 1581247) (lf 6376054863) (lf 3260715))) (node (node (node (lf 4630683653) (lf 85772107743256) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 7969930299079227113608) (lf 7584161865)) (node (node (lf 95118293082253) (lf 12080283700) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 62128917192781) (lf 508967238281003088)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 3959840795) (lf 123159866687688) (lf 16040845503)) (node (lf 6510092313) (lf 1728707) (lf 15101305049) (lf 3178821))) (node (node (node (lf 4764803079) (lf 138548666662936) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 1695939) (lf 1080992019110232232)) (node (node (lf 936828446616682632) (lf 126456722931776) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030833297) (lf 132506252353737) (lf 679987)) (node (node (lf 118757524684948) (lf 16107044971) (lf 118757524684948) (lf 118757524684948)) (lf 68723839311901) (lf 9224371956933029675162) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 1026930679425286276) (lf 486445941139456036) (lf 3178833))) (node (node (node (lf 40134925950983) (lf 138548935098396) (lf 40134925950983) (lf 40134925950983)) (lf 12684992677) (lf 14832771277) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 51132995625029) (lf 974951)) (node (lf 846763051944411276) (lf 106115557073053) (lf 105181121517887267174711324) (lf 3326241)) (node (lf 25841275035655) (lf 127007486189767) (lf 61029808136231) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 105562780467216) (lf 1106053) (lf 1106053)) (lf 468400752277372964) (lf 468418346611146760) (lf 7584161895)) (node (node (lf 92919001325701) (lf 117659019165736) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 14966972615) (lf 13503516619794991923246)) (node (node (lf 99516071190661) (lf 15301640276) (lf 99516071190661) (lf 99516071190661)) (lf 12013854871) (lf 122609976631447) (lf 68727664771132)) (node (lf 794649) (lf 1581121) (lf 123710025162959) (lf 3244337))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957384) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 918828891648401540) (lf 126455917625396) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446929) (lf 62128917192721) (lf 508966138500743216)) (node (node (lf 14429642899) (lf 15772418144) (lf 14429642899) (lf 14429642899)) (lf 16845873339) (lf 6376104027) (lf 2072769)) (node (lf 319523) (lf 55530505183301) (lf 1859683) (lf 3293509))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (lf 128655344124076) (lf 1925339) (lf 909419)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 8855446076609906966728) (lf 2007251)) (node (node (lf 1946378259) (lf 138554572243056) (lf 1946378259) (lf 1946378259)) (lf 68723570745373) (lf 68725718605909) (lf 3350935)) (node (lf 99517145063557) (lf 56630151028807) (lf 128108474179749) (lf 3178845))) (node (node (node (lf 22541666230281) (lf 1597475) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 15906480325) (lf 110016824881924623630434348)) (node (node (lf 46731190509587) (lf 1925315) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 50583239802948) (lf 8389615707)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 139103322218653) (lf 3260709)) (node (lf 10847144907794593103878) (lf 127008023109831) (lf 4353927054535982366758) (lf 3162479)))) (node (node (node (node (lf 1597575) (lf 9664364560) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 119311039013063) (lf 7047274537)) (node (node (lf 110511187435657) (lf 11275165736) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 14966972559) (lf 16040911055)) (node (node (lf 1677910035) (lf 16107044948) (lf 1677910035) (lf 1677910035)) (lf 11946737814) (lf 999917878962176150) (lf 16980549821)) (node (lf 1946361873) (lf 106115624304816) (lf 14967038159) (lf 3178813))) (node (node (node (lf 13221601413) (lf 10201235480) (lf 13221601413) (lf 13221601413)) (lf 876589) (lf 745551) (lf 132506789404841)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 123709085573321) (lf 1007735)) (node (node (lf 1677910037) (lf 15301697636) (lf 1677910037) (lf 1677910037)) (lf 68723839311931) (lf 8255168603) (lf 16980517057)) (node (lf 29140078370853) (lf 55531042021381) (lf 1876069) (lf 3260743))) (node (node (node (lf 13355835527) (lf 10469670940) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 6241787981) (lf 1958123)) (node (node (lf 5570207763) (lf 1597524) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320592) (lf 6107603027) (lf 2056371)) (node (lf 119859250954395) (lf 106115557187765) (lf 68725987057749) (lf 3326217)) (node (lf 125906229502117) (lf 56629748359175) (lf 9003074085041039229092) (lf 3342685))) (node (node (node (lf 79790579942186610048679940) (lf 15033172003) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 46730922074117) (lf 16913031292) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 50583239688212) (lf 2072827)) (node (lf 188431) (lf 9298023808193998979228) (lf 1135030266232406172) (lf 3211559)) (node (lf 11342766215) (lf 7896134315035445444742) (lf 128108608413863) (lf 3342703)))) (node (node (node (node (lf 1409359877) (lf 9664552976) (lf 1409359877) (lf 1409359877)) (lf 128104447402121) (lf 128107668906181) (lf 62129454227497)) (node (node (lf 7379454317793297612932) (lf 105565196386356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62126769446959) (lf 62127843434569) (lf 8855513644349823500462)) (node (node (lf 47830433718279) (lf 126458199326806) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 123709622509769) (lf 1958111)) (node (lf 6509797393) (lf 680003) (lf 6510338141) (lf 3326269))) (node (node (node (lf 7231862348606289805445) (lf 126454038577176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876603) (lf 1695949) (lf 128108474212521)) (node (node (lf 5436219409) (lf 12885590080) (lf 5436219409) (lf 5436219409)) (lf 106114751766697) (lf 123709085556937) (lf 1007699)) (node (node (lf 13745371906056) (lf 15435915366) (lf 13745371906056) (lf 13745371906056)) (lf 35738221977645) (lf 14967070931) (lf 3162371)) (node (lf 55528088969221) (lf 112713432342661) (lf 59930430971973) (lf 3244363))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 3984766962290204639244) (lf 5167947789) (lf 68727060930661)) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 14698602707) (lf 1126034062429536434)) (node (lf 4093878293) (lf 139100906021021) (lf 68725718556749) (lf 3277077)) (node (lf 1026915284316102788) (lf 98530627489893313900199942) (lf 9003074085041038983332) (lf 3228003))) (node (node (node (lf 92918464454791) (lf 16107044899) (lf 92918464454791) (lf 92918464454791)) (lf 4058562945784431820814) (lf 7449747535) (lf 8855504637150434525356)) (node (node (lf 46732801122309) (lf 125357748158536) (lf 46732801122309) (lf 46732801122309)) (lf 270245118056103956) (lf 423386199232135190) (lf 16846119099)) (node (lf 778255) (lf 1432179870104240174) (lf 53332690001999) (lf 3326247)) (node (lf 15503581351) (lf 1646665) (lf 1044962122311188646) (lf 3277179))))) (node (node (node (node (node (lf 155655) (lf 9663963152) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 468418346611163204) (lf 7047274597)) (node (node (lf 84122371432581) (lf 13087604776) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 14027448519) (lf 62129856700463)) (node (node (lf 99516339626131) (lf 138551887888456) (lf 99516339626131) (lf 99516339626131)) (lf 1098977826827436180) (lf 122610110881943) (lf 68726792364093)) (node (lf 794653) (lf 12953575599) (lf 12913153249393756520526) (lf 3309867))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 8560226109437932765320) (lf 7584161833)) (node (node (lf 112710479126669) (lf 117659824472116) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 62128917192777) (lf 508967238281003056)) (node (node (lf 10268893319) (lf 125359358771296) (lf 10268893319) (lf 10268893319)) (lf 4501284810151336230938) (lf 123159866687640) (lf 137454927200446)) (node (lf 6510092305) (lf 1859779) (lf 15101305041) (lf 3195205))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 1794255) (lf 1080992018976014504)) (node (node (lf 936845489248256140) (lf 12885778496) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751733905) (lf 123709085524113) (lf 549504032302579762)) (node (node (lf 972861642219094152) (lf 16108052592) (lf 972861642219094152) (lf 972861642219094152)) (lf 33538661785629) (lf 1810525) (lf 3260675)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 468429893160960036) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 11274616867) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 15906513101) (lf 68726792429613)) (node (node (lf 1220629) (lf 876611) (lf 1220629) (lf 1220629)) (lf 1532083) (lf 51132995624981) (lf 974935)) (node (lf 990878240020267148) (lf 103915996946589) (lf 123709890977949) (lf 3178789)) (node (lf 56628003282983) (lf 127008023060679) (lf 4353927054535982596166) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 468396903785332744) (lf 119310502125765) (lf 62129454243913)) (node (node (lf 110511187370117) (lf 123156577386536) (lf 110511187370117) (lf 110511187370117)) (lf 16040583343) (lf 16040714439) (lf 16175194343)) (node (node (lf 99516339626117) (lf 15435874388) (lf 99516339626117) (lf 99516339626117)) (lf 12819161239) (lf 118211661586583) (lf 563017030879117372)) (node (lf 532497) (lf 4362575921) (lf 15101321431) (lf 3162419))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 1044931881915941000) (lf 647245) (lf 128108608659657)) (node (node (lf 3154255887) (lf 12080472116) (lf 3154255887) (lf 3154255887)) (lf 91880723694654925561987088) (lf 101553310987325458780586000) (lf 16175177937)) (node (node (lf 14429642887) (lf 131956428636256) (lf 14429642887) (lf 14429642887)) (lf 9224227824150620029082) (lf 8255152219) (lf 1974497)) (node (lf 417827) (lf 55531042054213) (lf 6913040483) (lf 3342661))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 1053962173398220994) (lf 876643)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 8855446076609906966672) (lf 2007219)) (node (lf 102814874558611) (lf 95507501207548606221221916) (lf 51133398294557) (lf 3178761)) (node (lf 125906229469349) (lf 43435608825863) (lf 130307497435301) (lf 3195229))) (node (node (node (lf 40133852274697) (lf 13422362659) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 13758931085) (lf 110016824868412175078228012)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 50583239802900) (lf 8389615675)) (node (lf 990895282651824268) (lf 9298023808194401697964) (lf 139103053652125) (lf 3309861)) (node (lf 11745435815) (lf 118211393151111) (lf 4353927053985891008550) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 119310502125705) (lf 57731273269289)) (node (node (lf 110512261177481) (lf 15771959336) (lf 110512261177481) (lf 110512261177481)) (lf 26941189333009) (lf 16040714383) (lf 16040911023)) (node (node (lf 47830433718291) (lf 16912449620) (lf 47830433718291) (lf 47830433718291)) (lf 12752044182) (lf 972895731106496662) (lf 16980484285)) (node (lf 4362313753) (lf 1597507) (lf 1008928926708973774) (lf 3195197))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 385059) (lf 876623) (lf 128108608430249)) (node (node (lf 1140957193) (lf 12885450816) (lf 1140957193) (lf 1140957193)) (lf 132503030849705) (lf 132505178595529) (lf 974931)) (node (node (lf 13745439023113) (lf 15772450916) (lf 13745439023113) (lf 13745439023113)) (lf 33539064504349) (lf 4501428942933745877018) (lf 16980385985)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 59930162520133) (lf 3342663))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 7315529805) (lf 1925347)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 5704933395) (lf 1859795)) (node (lf 119859250946194) (lf 106115557187741) (lf 53332555767837) (lf 3244301)) (node (lf 125905692565637) (lf 56630687948871) (lf 8707908163813707907236) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 15301640227) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 1695823) (lf 139104127590605)) (node (node (lf 46732801155093) (lf 13422461000) (lf 46732801155093) (lf 46732801155093)) (lf 32988906012708) (lf 1761367) (lf 16980599003)) (node (lf 516119) (lf 1564735) (lf 1826911) (lf 3227943)) (node (lf 15503532199) (lf 8486430125394151096454) (lf 131407143297191) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 15771762704) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 119310502109321) (lf 7047258185)) (node (node (lf 9887797121271134789636) (lf 12080144436) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416605737) (lf 62128917192783) (lf 1974385)) (node (node (lf 5838659603) (lf 14362173526) (lf 5838659603) (lf 5838659603)) (lf 4094124083) (lf 123709622509721) (lf 1958079)) (node (lf 6510092317) (lf 811075) (lf 6510338129) (lf 3277119))) (node (node (node (lf 1105927) (lf 10201423896) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 1679555) (lf 132506789159081)) (node (node (lf 2951695233922430500872) (lf 117660629778496) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 97318390276241) (lf 132505178579145) (lf 1007667)) (node (node (lf 119307280507029) (lf 15772467302) (lf 119307280507029) (lf 119307280507029)) (lf 35738221977629) (lf 14967070875) (lf 3187075)) (node (lf 55528894275589) (lf 125907571875973) (lf 57731139018789) (lf 3260747))) (node (node (node (lf 22541129293831) (lf 10469859356) (lf 22541129293831) (lf 22541129293831)) (lf 11879686309) (lf 7315628109) (lf 62129722662989)) (node (node (lf 10403111059) (lf 15301640259) (lf 10403111059) (lf 10403111059)) (lf 11289668610479358230546) (lf 14430134419) (lf 16980549861)) (node (lf 6241361941) (lf 106115557138605) (lf 51132995575837) (lf 3293461)) (node (lf 1026919682362613892) (lf 98531217785703672605851654) (lf 1892455) (lf 3309923))) (node (node (node (lf 110510650499207) (lf 16912449571) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 83417800140907063963435012) (lf 126457259802696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 32988905898004) (lf 531476438915366934) (lf 2072701)) (node (lf 778303) (lf 12953575611) (lf 6510338135) (lf 3162411)) (node (lf 15503515783) (lf 44535120453701) (lf 1071984270166769830) (lf 3309947))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea379c6510de5 0x15f427d494f87a2 0x14342cb495187ae 0x143636d853d0632) (w 0xc0618086cf0615 0x74e08781d306ce 0xc02185c2e10625 0x13fa29ec10f039a)) (q (w 0x99c0b2495389a6 0x1af4276495584ca 0xe1c12649578e12 0x18dc21343818702) (w 0x140c35b84fc870f 0x140e23780ac89fb 0xbe235bc57f09f9 0xd84182495981ee))) (q (q (w 0x25761e884fc92b7 0x175e2eb86cb0bb9 0x17ea2eec2190729 0xcac0ab495f8db2) (w 0x13fa4b0c16702de 0x13ba4b1c6b90d8a 0x3c417c496589a6 0x1de63f8877892cf)) (q (w 0x23da4b4c7fb0f75 0x1aaa4b5c90b0a46 0x148448c496d8c1a 0x148c47c496f91f6) (w 0x171a4b7c96f0a3e 0x19c42e949718d82 0x25d60fb85fc92e7 0x22ec462897787ce)))) (q (q (q (w 0x17f24bcc8bf1106 0x25dc414497b87ce 0x25f641e88371066 0x22ec4bc86371189) (w 0x18dc4be49799106 0x25f641e88331052 0x23024bfc3e70a2d 0x9324c0c8bb0a46)) (q (w 0x260e0e381cf126e 0x26162c783e90a31 0x5024c3c607124d 0xaf412649898216) (w 0x1e1c3ec87c09317 0xc524c6c23f0876 0xfa400c498f83ea 0x264e0e383009323))) (q (q (w 0x1e2611f874d0f11 0xc4a4cac1f5062d 0x1b0c2e3499785d2 0x10a4231842a9333) (w 0x267612f824c9337 0x20ea4cfc4d309e1 0xc124d0c8430c32 0xe2412649a386d6)) (q (w 0x26461d18990934b 0xc524d3c2c9045d 0x1b1427849a98db6 0x1e1e3c3823e9357) (w 0x26b631b81f90459 0x8ba4d7c2c1045d 0x268a4d8c2bd038e 0x8b24d1c2e10dc2))))) (q (q (q (q (w 0x1c424d9c63f0592 0x2540a149b58cba 0x26e605080c2936f 0xe524ddc0950291) (w 0x52a4dec28704fe 0x1bf436e49bf8212 0x270e36282f89383 0x25a621d89690fdd)) (q (w 0x1d0a4e2c1b30419 0x2c3c189c78fee 0x1764134867e9393 0xda412649cb8ba6) (w 0x273e18289cd86b6 0x10ec00589c70f79 0x27463fb87bc938f 0x174a4e9c6bb0b89))) (q (q (w 0xcc418249d58cee 0xd741b6824c93af 0x1d2e3a6874a86bb 0x1b723a6c2e501c9) (w 0x1b042e149d98df2 0x1b724eec4ed13b7 0x137437e89df85ce 0x278e08389a293c3)) (q (w 0x18744f2c1bb0419 0x27a6173824c93cf 0x13c24f5c10f1345 0x1bdc36e49ed8d82) (w 0x155c07d84ee93df 0x27ce0d982fa93e3 0x27d60dd86230b8d 0x27de46183af1175)))) (q (q (q (w 0x1c2a4fcc6fb0499 0xebc27649fb8cc6 0x27fe079884a93fb 0x1d0e3a287430015) (w 0x1d1617d86c509dd 0x2412500c6230811 0x2702501c8fd0cba 0x1cc50049c189ba)) (q (w 0x228c1d788aa9403 0x281e1a0870c940b 0xc4a504c45b0e11 0xf12505c1fd13d2) (w 0x39c27a4a0d8076 0x28461708302941f 0x932509c2e11161 0x197444c41f383e6))) (q (q (w 0x129c314840a942b 0x27264e4823e942f 0xbe250cc1d51421 0xd0407b8a1b8d7e) (w 0x220c4408a1d940e 0x281c1a08a1a943f 0x288625384069437 0x1c223c1c783047d)) (q (w 0x170a511c4ef0d7a 0x1ef421d4a258d76 0x289e1aa824c8f7b 0x28a61b383590499) (w 0x1c32515c8c9109a 0x28be2768a2d8d7a 0x101a518c5770e4d 0x279a519c3af0c36)))))) (q (q (q (q (q (w 0x26ac17d4a358552 0x28e6016809c946f 0xbea51dc2650609 0x3dc4ff4a3d81ee) (w 0x129c256881293ff 0x2906050816e947f 0x13c2521c6790ba9 0x154c2764a458752)) (q (w 0x1cfc39e800a948f 0x1cfe32c89f88e7b 0x27e60d581af1479 0x230a524c3a909d9) (w 0x292e0d981bb0bb2 0x273a526c2e7065d 0x29406349cf85c2 0x294635f870c949f))) (q (q (w 0x7dc4414a5385f2 0x32405384cc94ab 0x21c0624a578186 0x296e26989f094b3) (w 0x13b252ec0e709dd 0x19743844a5f93ee 0x198c1a4870a94c3 0x299614480c294c7)) (q (w 0x1c9a195c32b06dd 0x52a533c6fb0712 0x44c2804a698132 0x289e1af8a2694d7) (w 0x138a536c26506e5 0x90c1ba4a6f81c2 0x1b0c2e2437186e2 0xa24059437585f6)))) (q (q (q (w 0x1cc314821094e3 0x23b453786dc94e7 0x29be32c844d0cae 0x13ba53ac6c10bcd) (w 0x13143214a778ac2 0x29ee2d985fc94f3 0x29f6007800d0261 0xdca53fc6970499)) (q (w 0xdc0878a110652 0x13742c485129503 0x4b426f85169507 0xd5c1b2824c950b) (w 0x2a1e1d485da86af 0x13c2544c4ab1015 0x1fec3d34a8b93ee 0x16402d83148f4f))) (q (q (w 0x2a3e0d98300951b 0x17ea548c6c10bd5 0xa1c1004a938b66 0x1b6c4d48313152b) (w 0xc4c5468a94952f 0x2a560958517062a 0x4340a5802d060d 0x9fc09382009533)) (q (w 0x26fa54dc3110626 0x19743854a9d811e 0x1a041e48600953f 0x145c2fa83149543) (w 0x52401581449547 0xc141948a6c954b 0x42c1804a6d860e 0x2aa6255840c954f))))) (q (q (q (q (w 0x44c1894aab80e2 0x2abe0fe8310955b 0xc42558c3a90849 0xb41804ab3870a) (w 0x17dc3934ab58056 0x2ae60738a8e956f 0x2aee315861511fd 0x52255ec56112c9)) (q (w 0xb845594abf8a3e 0x2b0e1e885009583 0x17f2140c2811339 0x1b9c4a9499d80a2) (w 0x2b1e2d98600958b 0x1762564c6010c89 0x1b641814acb805e 0x1b641834acd8d96))) (q (q (w 0x1d2c0054acf8d96 0x2b462c785188e97 0x1032569c2630bb5 0x12ac3564ad580e2) (w 0x189c310893895af 0x2b6e0ff831495b3 0xc1a4d2c38b1349 0xc4256ec6e303b2)) (q (w 0xa1c18a4adf8516 0x17a2570c2e10616 0xfac2154ae38b5e 0x28ee51d830695cb) (w 0x2a3a573c58f0a29 0x1a043934a8f8662 0xaa4153882095d3 0xcb619686dc95d7)))) (q (q (q (w 0x17aa576c9a50615 0x1ba41e88aef8b5e 0x2bce1c2830a95e3 0x2bd602780530185) (w 0x17e257bc0fb14ed 0x98c2ea4af98b66 0x203415588ca95f7 0x10ec4e887a895fb)) (q (w 0x197433089d18772 0x18ac313890495ff 0x241c1d7893a9603 0xcc13381dc9607) (w 0x140e01a8502960b 0xfea538c05314e1 0x195434e43fb8746 0xfde1d183f68d3b))) (q (q (w 0x138a1fac3a307e9 0xe841e344e3874a 0xf0e1d083c2878f 0xfe21e2c3a10789) (w 0x194c33e43f98746 0x19fe329867e8cfb 0x256a506c3a11419 0x192c334495b8216)) (q (w 0x19be325866e8cd3 0x19aa336c64b0cd9 0x6b40f5466b8c96 0x7b60d681ec83d7) (w 0xee216fc1af05bd 0xe6c1ee43b98732 0xf861cd83e087bb 0x7021efc39b07bd))))))) (q (q (q (q (q (q (w 0x193434541c18356 0xede1cc83b68d17 0x1a22346c64d0d19 0x193c2d846898c9a) (w 0x70e0d581c28b63 0x26120e2c1ab0389 0x2144d649858a3a 0x290e36f8a42935b)) (q (w 0x253a578c60915e1 0x1ba44a8494f8dd2 0x273e37089ce92a3 0x2b0a57fc64b15fd) (w 0x1d240054ac38dd2 0x1d063a0800a8e93 0x8fa005c7470015 0x1e0411f47478efe))) (q (q (w 0x8fe3c2823e8eff 0xb7a3c0c79105bd 0x1e3c16f47858f26 0x1e3e3dc843a85bf) (w 0x10ea3c8c7bb0875 0x1f0421d47938f7e 0x10ee3e1843a8f73 0x16c23ddc7dd0b61)) (q (w 0x1f7c2d847bf8fc2 0x16c63ed85b08f83 0x1bca3e1c7fd0de5 0x1ffc37947db9002) (w 0x1dce3fc87728de7 0x1d1a3eec7f90fd9 0x1fe416f47478ff2 0x1e3e3fc878e85bf)))) (q (q (q (w 0x1da22d8c7f90b61 0x1fec3cb47698ff6 0x1f3e3fd87ce8f2f 0x1d023efc7fb0fc9) (w 0x1fec3bf47418ff6 0x1e463fd87908eff 0x1d6a3a9c7f70ea5 0x1fdc3b5475b8fee)) (q (w 0x1dde3fb87768ed7 0x1eca3d4c7f70f51 0x1fdc3dd47b38fee 0x1db63f8876c8f77) (w 0x1ed23d5c7f10f55 0x1fc400547b58fe2 0x8fe3f8823e8017 0x1d7a3c9c7f10f25))) (q (q (w 0x1f643d6475f8fb2 0x1f2e3ec87ca8f5b 0x1ee23a4c7d90e91 0x1e8c3d047b98fb2) (w 0x1dc63d187708f43 0x1d523bec7a30ef9 0x1e8c3b047558f46 0x1e763d1879c8ec3)) (q (w 0x623b2c7a30ec9 0x111400c47a391da 0xe961d28018888b 0x621d0c3a10031) (w 0x23ac00c47d990da 0xe5e1cb80188fc3 0x621d1c3a30031 0x10fc00c43a7874e))))) (q (q (q (q (w 0x112e2258018887f 0x623f2c8870031 0x234400c47ed91c2 0x1fde46a80188fe3) (w 0x623fcc8b90031 0x23c400c47fb91ea 0x1ffe46c80188ffb 0x62400c8e50031)) (q (w 0x237400c48319062 0x221e450801890db 0x62408c8110031 0x5c227401990a2) (w 0x46008844e802f 0x1efa00ac015089d 0x6c43e0444f8362 0x16c60d885b08f7f))) (q (q (w 0xc5a3ddc1b10f75 0x18a455547c19416 0x22861cc8afe90a3 0x1fe21bac1bb06e9) (w 0x176a45cc1270246 0x1722468c7110cb6 0x266417b48d58376 0xd0443248d98376)) (q (w 0x188447e48dd867e 0xb644e448e18c56 0xbe40dc88e585b6 0xefc21648eb85fe) (w 0xe82476c639098a 0x52478c1270246 0x78247ac58b0b22 0x18dc4d6822b04be)))) (q (q (q (w 0x269418941e183f2 0x26b609383129333 0x282e156865d15ad 0x2aae262863f0855) (w 0x2bfe45183d11159 0x2c1e2c285830f71 0x49c47883a30851 0x7341834b098246)) (q (w 0x2c363708b0b85c2 0x2c3e30c862511f9 0x2c4649d86191299 0x2c4e30386191281) (w 0x2c564d481f50749 0x2c5e451861f1155 0x8ac18883890501 0x1a3c31a895f045a))) (q (q (w 0x18d44af4b1983ee 0x48c3f24b1b8d1e 0x48c4434b1d824e 0x189456b4b1f824e) (w 0x2c860fb85fa95af 0x18ec2d98b238d1e 0x2c9e0dd82f6964b 0xc0a594ca9f0d7e)) (q (w 0x1e941db4b2b806e 0xc04582816e965b 0x171435d8708965f 0x135c26a89c69663) (w 0x2cd6253840c9667 0xc0459bc1b30b8d 0x13d427680e70d82 0x2cee4d582f89673)))))) (q (q (q (q (q (w 0x27260f381e91391 0x2cf60d981e30419 0x2cfe16182b90499 0x2d0624f84a50875) (w 0x1a9a5a1c1070fed 0x8325a2c64b0c9a 0xe9a5a3c1ad0356 0x3cc2774b49807e)) (q (w 0x1ee43f4866e9697 0x2d3e07384f0969b 0x1aaa5a8c54909d9 0x1b942f34b538d02) (w 0x5400b87f896ab 0xebc2064b578022 0x22c0654b5980e6 0x196c3524b5b8142))) (q (q (w 0x2d7e0898af296bb 0x1a925b0c4e50d8d 0x21da5b1c64b0c9a 0x2d960d581b10b8a) (w 0x23cc5b3c65d0b85 0x2da61cc839f11be 0x192c328870b1291 0x2db63ca834e96d7)) (q (w 0xe525b7c3210e8e 0x15545984b71870a 0x21dc43f8b738cba 0xe143934b758356) (w 0x1c243288b6e96ef 0x19443844b6f8e22 0x2dee377870c96f3 0xe642764b7d8676)))) (q (q (q (w 0xb841844b7f873a 0xac43a3878a9703 0x2e0e01285c88f17 0x12c45c2c78f0f89) (w 0x2e1e12a866c8963 0x17125c4c2e10609 0x192c5bc4b8b8c9e 0x2e362d786c696f3)) (q (w 0x2e3e0d681ab041d 0x27725c8c2530e21 0x2dea5c9c6650766 0x28943844b95866a) (w 0x2b8a5cbc66508a6 0x17125ccc27504e6 0xecc5994b9b8b5e 0x2e765bf84ef09ea))) (q (q (w 0x21925cfc4830bcd 0x2e225d0c36306c2 0xeda5d1c6e106c6 0x115c5c343b788a6) (w 0x2e9e2d785c2974b 0x2e0a5d4c073041d 0xd8c5084b83837a 0x78c1074bab8dc2)) (q (w 0x116422f85c8975b 0x3ac0748564975f 0x1ef43c987430fa6 0x159639688ca81d3) (w 0x1cc44664bb18e52 0xc025d8cbb1129a 0x117c2e14bb39742 0x2ede1f385f8976b))))) (q (q (q (q (w 0x109a5dcc68f0c66 0x1b945774bbb8992 0x1f8c3b981ec95df 0x2ef6039840a8ee7) (w 0x1c2a5c5c64b1715 0x1b1a5dfc66704a6 0x1c2a2dcc7010b72 0xec1d04bc1944a)) (q (w 0x199c4e98bbe9787 0x5c00a87ec977f 0x9545c84bc58022 0x1c9c347873a9723) (w 0x2f263728ae2978f 0x2d5a5e5c68f0bfd 0x115c4ee4b579192 0x193c2e14bcd88a6))) (q (q (w 0x78c18c4bcf8c96 0x2f4e00b83a297a3 0x2f56229845712ad 0x2f5e3dc87e90cd5) (w 0x2f66393830f0a35 0x1e1a5edc6ed0e19 0x1ffa5eec295053e 0x248400b8011002a)) (q (w 0x146c36b85f897bf 0x2f8631983e70d1e 0xc3c5f1c6d10e4d 0x1a3c5e58be10bf2) (w 0x4bc28b4be587ce 0x56c29b4be787d2 0x2fa626a84ec82b7 0xf725f2c63317c9)))) (q (q (q (w 0x4bc10043dd8f6e 0x2fb60f2821097d7 0x2d425f7c0151785 0x19743564b5189aa) (w 0x2fce247872697e3 0x17f25fac6d5060d 0x28ba5fbc51b0dae 0x27725fccb390662)) (q (w 0x2f4a5fdc5550cba 0x31a5e9c3e307d2 0x543fe42bb8576 0x1c225fec947002e) (w 0xf9c28c4bff8dda 0x266c1e384289803 0x10ac01784229807 0x301e1e38422980b))) (q (q (w 0xc1254bc50f152d 0x13042124b2b9656 0x14621dec08b077a 0x302e1f48c09825e) (w 0x1092606c4df0749 0x29c0b743c7878e 0x30461728308981f 0x222a609c7b707c1)) (q (w 0x3cc53b4c158aaa 0x30665bf88d2982f 0x19ac1dc87ad0fd1 0x13bc12d80251837) (w 0x19941d98956983b 0x11f423c85e68ccb 0x1f404487f8983f 0x308e1c583109843)))))))) (q (q (q (q (q (q (q (w 0xe6c1cc8407119d 0x32401480c6984b 0x30a634786b2984f 0x2152615c1ef0621) (w 0x2f2a616c5550ab6 0x30be31f83e703ee 0x17e2618c5930a25 0x2c8a619c68f0c66)) (q (w 0x3d427a4b238c6a 0x1a042f44c35876a 0x1c3437586bb0e4e 0xd043854c378dca) (w 0x123428883f49873 0x37c0ab4c3b80b2 0x15d42208572987b 0x15d604187e48ae7))) (q (q (w 0x30fe047810d0295 0x8025fcc3af17f1 0x19745e04c41809e 0x31161d784089887) (w 0x51a4cec04f1339 0x310a623c315009e 0x4ac28a4c498682 0x1b9c2bf84fe9897)) (q (w 0x224430c8898989b 0xa2c2fb8200989f 0x21c0a54c5180b6 0x4ac4d4851698a7) (w 0xb8451d8aec98ab 0x316604387e498af 0x316e34183cd0bcd 0x224a62ec57f1589)))) (q (q (q (w 0x77262fc8890c26 0x52a0eec03b0b9a 0xee22e6c145009a 0x2b12630c73d0f4a) (w 0x39c4b24c638226 0x319e05280ca98cb 0x1682634c3850625 0xd941ca4c6b8afe)) (q (w 0x2a46548894e98db 0x31be33a81d50ba9 0x226a638c6251131 0x4243f24c15982a) (w 0x187c5fc4c738206 0x126c3b0843a98eb 0x424043814098ef 0x2b7e1478ade98f3))) (q (q (w 0x254a63dc1070fc9 0x78c5784c7d8dd2 0x15c1004c7f8622 0x320e07b84ee9903) (w 0x1ef2642c5af16cd 0x6cc5984c878ed6 0x322e0378aa89913 0x2862646c27f0401)) (q (w 0x43c56e4c8f86ce 0x324e15686aa9923 0x13d264ac9db09e1 0x18142e24c97875e) (w 0x43c63d4c998b5e 0x14b429984ee98f7 0x237c30c8b688a67 0x155439c88da96d3))))) (q (q (q (q (w 0x23cc1cc839d09da 0x327607b84f09937 0x326a64fc399073a 0x2ca239ac8ef0e6a) (w 0x2344df4c9b8682 0x328e2aa8b7e9943 0x2dfa652c55709e9 0x32744694ca78ac2)) (q (w 0x327644f8399073a 0xe641cd86251441 0xe6430c85c29953 0x17e2655c65d073e) (w 0x171a1f2c69507ca 0x2a44b04cad8c42 0xe741cd8500995f 0x32ce10a85fa9963))) (q (q (w 0x32d600b8011072d 0x32de07d833f05f1 0xe6c65cc62b0811 0x6ec6564cbb8732) (w 0x1802656c39f0732 0x73c1804cbd8d2a 0x33060398cba997f 0x234a661caef11c5)) (q (w 0x233a662c0e709e2 0x301a663c8e312fe 0xa40a14c07980a 0x179a014c10902de) (w 0x16428a4cc98d02 0xe6c5104ccb8a26 0xfbc28c4a218732 0x333e02b8516999b)))) (q (q (q (w 0xe745a7cb4f0285 0x328c4794cd18732 0x32763708c9c99a7 0xfac2d981f90bf9) (w 0x335e25e85aa99ab 0x267a66cc361197d 0x4a44c24cdb81ce 0xb9426f80e4930b)) (q (w 0x32d2072c125020a 0x333265ac8e9002a 0x9b433f4ccd8252 0x337e2d985d899bb) (w 0x33861cc839b0811 0x338e2c4858d1969 0x27ea672c6f50e31 0x9ac33f49fb8686))) (q (q (w 0x33a626e8cca99cf 0xbda675c2a90d55 0x137c4bf4ced8682 0x33c6085814499df) (w 0x33161cc839d1989 0x1112679c1b30bad 0x2341cb4cf58106 0x7e41154cf78102)) (q (w 0x33ee2aa84ec99f3 0x10a267ecca9119d 0x2f4c65a8a8519ea 0x164c28a4cf591d2) (w 0x4ac67a8cff89ba 0x2a540e5899899eb 0xba426f812b11d2 0xfa41f385d7072e)))))) (q (q (q (q (q (w 0x33d4216842908ce 0x34060f1821099eb 0xba426f897f1529 0x33d404c8083072e) (w 0x137428a4cf58256 0x12f465a8ce31a07 0x213c65288d299c7 0x236c0a380e70212)) (q (w 0x10b4214848719c6 0x4ac1cc8cf5011e 0xc5c1738280994b 0x7dc115822d062a) (w 0x184c31588e3110a 0x33444694ce391d2 0xba418a4cd18256 0x22140fb8cf719eb))) (q (q (w 0x3416309862b11c6 0x334402e812b19c2 0x13ea652cca5119e 0x341e2808cd182f2) (w 0x1b9c684c39d0736 0x10b2652cca511ae 0x15fc27d4d0b898a 0x343e1ce839b1a1b)) (q (w 0x344e46b8d118dce 0x8aa68ac1790a01 0x20c0a44d1783ee 0x311e0938c469a33) (w 0xe74670805d169d 0x329430188d30732 0x106462a4b4f8256 0x17ac07381e3028e)))) (q (q (q (w 0xe641ce839b09e2 0x1b940958603073e 0x233c469862f11c6 0x5125a7cca5169e) (w 0x13c428080e70226 0xe641ce839b11a6 0x2d3e5a788d70dce 0x4ac46b86e70a01)) (q (w 0xe741cd8ca58226 0x34761bb83909a37 0x235c658c6e71961 0x348629188ce9a3f) (w 0x4ac46b839d0a01 0x1f02691c1130736 0x23ba692c8e9134a 0x1ca44794d279952))) (q (q (w 0x234c65488ef1946 0x147c46d8521119e 0x34a65a786e711ae 0x34ae27880e70281) (w 0x234c65d8d2d80ba 0x18c43178885119e 0x342265dc399073a 0x236c28f88d71a52)) (q (w 0x34be2bf8d09969e 0x23cc47786df12e5 0x234c4678ca31952 0x13ea4b9cb4f0a42) (w 0xe6c4b988d71a5e 0x34a465d85b3073a 0x338a4b9cd091a36 0x341c46b4cbb9a0a))))) (q (q (q (q (w 0x338e1ce839b0a3e 0x2884479872911dd 0x338c46d4a219946 0x288646986131442) (w 0x148446d8d0f11ad 0x2d3c51088cf0a46 0x25ce4b988e31a52 0x78c5a7c1f71985)) (q (w 0x338e65688849987 0x331a682c385062d 0x338a663c61f0c0e 0x33844678ce38132) (w 0x51c4d1805d113e 0x155c07388f3109e 0x331c60c84f11946 0x234c0958399073a))) (q (q (w 0x1c641ae884e998f 0x151c2ab88f30cb6 0x23a460c8ca30b86 0x3426469839f0732) (w 0x188447181f71109 0xc4c1438d090c0e 0x1b4c36686db1352 0x213a663c12b198e)) (q (w 0x39c479889f1346 0x13c46518cad0aae 0x234c1cc839d1832 0x30645a788849833) (w 0x2d3e0f1861f0736 0xc541748cf71a55 0xe7460c8b4f110a 0x148446788d30732)))) (q (q (q (w 0x344446b812b198e 0x10b25a7c97311be 0x233c44284c50132 0x186430f862111de) (w 0x2d3c46d897311be 0x25cc67188de9833 0x33de68d814899c7 0x2d3c46d8ce31a15)) (q (w 0x338402e8cf69a13 0x23bc68488cf1a17 0x30644b988df1956 0x338468d8d2c9957) (w 0x148c46988cf0c3e 0x2d3c46d8399073a 0x342a684c97311be 0x32ae6848cab0c06))) (q (q (w 0x338e6848ce319ed 0x32ae6718cab119d 0x236c655872b11e5 0x180c60c4cab969e) (w 0x338e20488ce9833 0x306267bc1f70629 0x25cc46f861f1a42 0x2b825a7cb4f11b6)) (q (w 0x329c4278a291a36 0xc1c46986e111e6 0x33142e381b30602 0x237c1cf839911d2) (w 0x32ac44f82e112e6 0xe40a34973969e 0x4ac0a24b4f805e 0x329e26f8ae69833))))))) (q (q (q (q (q (q (w 0x32ae027805118a9 0x32ea661c39b1985 0x34b46704cbb8c06 0x32ec4698399073a) (w 0x349a684c8cf1977 0x1c62685c8cf0d1e 0x13b44798d0f8a8e 0x99465a86f91946)) (q (w 0xe641ce8d250d2a 0xeec2e785d111a6 0x51a2e8c9731a16 0xf9c20988d719b6) (w 0x234c4b98399081e 0x118c35988ee996b 0x32d446783c31952 0x17442fc8d2504be))) (q (q (w 0x25cc2e788f10b66 0x267c07381448b9f 0x7fc1cb8a8511ae 0x233c65a85230bfa) (w 0x174646983991976 0x173c46d897311e2 0x290c69245cf8b66 0x23c42d985d0996b)) (q (w 0x16cc65a45d192e6 0x25cc47888d319a6 0x173e2e888db0b9e 0x25cc2e783bf1a11) (w 0x173e1ce839b194a 0x174617086e3060d 0x504510841f119d 0x39c3728973028a)))) (q (q (q (w 0xe641ce8d2309e2 0x238c478c6e511a6 0x73c08283069443 0x173c5104ca58dc6) (w 0x288604c81488b9f 0x348c65d4cb58a46 0x23c4471862f119e 0x4ac65d4d098b9e)) (q (w 0x342465dc6e711ae 0x23c4471862f119e 0x2b4446d45cf8b9e 0x233c29083e7198e) (w 0x235c471812b1976 0x173c46f86e70dca 0x237c2908cc691e3 0x51265dcd130b9e))) (q (q (w 0x32ec46d8523198a 0x44c68f4cbb9a36 0xf1401c8b4f1832 0x2d3e4b985cf1976) (w 0xe741cd8a6b0281 0xf1401c802f11e2 0x235c4b985cf1976 0x203a478cb4f0a3e)) (q (w 0x89425488ef0596 0x187c6618c251952 0x28346568885119e 0x32ec1e2802f11be) (w 0x23c446d89730b9e 0xc1c3708cd2901f 0x236c407889f05c2 0xf14506803911e2))))) (q (q (q (q (w 0x234c4b985cf1976 0x173e13381da878b 0x1f2e25987cb0ef5 0xe6c46b811b0a01) (w 0x203e1e2882f073a 0x236a478c1cf0ba1 0x3304467851d034a 0x227c40788f1110a)) (q (w 0x20bc27880e7193e 0xe744698399078a 0x32741b5830892e7 0x283617083c5105e) (w 0x236c28e813b19c5 0x6cc50688f31946 0x25cc46f86070b8e 0x227c407839f0736))) (q (q (w 0x3cc42780e7193e 0x20bc1ce839909e2 0x33824b9c8d3078a 0x236c28e88cf0276) (w 0x6cc50688f31946 0x227c407839f0b8e 0x3cc42780e7193e 0x20bc1ce839909e2)) (q (w 0x334a506c8d3078a 0x233c28e88db1346 0x227c4078a0d0c3e 0x3cc42780e7193e) (w 0x20bc1ce839909e2 0xcba506c8d3078a 0x273c4794b4f829e 0x236c2fe8ca303fa)))) (q (q (q (w 0x233c28e862f07ce 0x16cc47888851982 0x25cc4718a0d11be 0x327c44f84f101ce) (w 0xe74474880f11a6 0x203e1e2882f0732 0x25ce1e28cc1105d 0xc14427c361109d)) (q (w 0xf1441780e701e6 0x227c37184f105c2 0xe641ce88d3193e 0x203c45b83c5105e) (w 0x2da459b8baa939f 0x327c39a889f0c32 0xf14417839f0732 0x22dc4e788d311be))) (q (q (w 0x1cb44794735901e 0x147446988db1946 0x1b9c46b8973119e 0x18dc67e480f8e6a) (w 0x1424399897511b6 0x7dc18883170db2 0x1cc4477880f110a 0x238c37388d7070a)) (q (w 0x8aa39ac7350dca 0x22da407c6370122 0xf1441787350316 0x4400b87f68e6b) (w 0x1fda46fc913002a 0x3032471c105021a 0x23be28c851507e6 0x273e2b580a702cd)))))) (q (q (q (q (q (w 0x28360e782e30605 0x1402159c2b31315 0x14b421d498b89a6 0xec0ed4b3788be) (w 0x30361b5884c96d3 0x102a612c5b312e9 0x183c62d41398272 0x3bc07e874a98b7)) (q (w 0x32a62aa8a2e993b 0x4400a80171061 0x18944a04cad9082 0x445fe4cbb8c26) (w 0x239417c4bfd928e 0x30c626e8c3091cb 0x13fa660c10d1475 0x330e26986e70236))) (q (q (w 0x5040a280950a49 0x4ac28f8518998b 0x334e33d85da998f 0x18c46124ce18782) (w 0x338e12c8710984b 0x33f614884970d39 0x338e1a48ce305ed 0x33b2684c47907bd)) (q (w 0x1bca685c1ab035e 0x118c3594d118f72 0xc1406d87d89a27 0x347e0868adc9a37) (w 0xb8409381230fb2 0x348e13082249a43 0x175a692c3831855 0xf442f54d278752)))) (q (q (q (w 0x34a60d881ad0dd2 0x2ea2695c12b0a2d 0xc425d4c1ab035a 0xc1c51d8217134a) (w 0x21d2696c2e110f6 0xaa443e872f031a 0x1d3a697c603168e 0x120403b868b0fba)) (q (w 0x17a42f587dd854e 0x21e43728b47041e 0x140d6869f0c66 0x8dc0d881ab0012) (w 0x2d1a698c3fd0c06 0x34c443e8d338552 0x331a697c6031a5e 0x19745b24d318b1e))) (q (q (w 0x18f431f887710fa 0x34be3018d2f10ce 0x43469ac1f50fb1 0x34844788ca5062a) (w 0xebc2e34d3785c2 0x6ac69b88771a73 0x34bc43786030362 0x6ac69c4d3b90e2)) (q (w 0x62c4134d3d8362 0x28ba69dcd3b1a7f 0x211c2008561068a 0x21e464786e50bd6) (w 0x1b8c690862d15da 0x34f4154887710fa 0x2ea44138b47041e 0x34bc4378d3b10ce))))) (q (q (q (q (w 0x6c40d5887b035a 0xc0a697c8710c06 0x21ec0f78217144e 0xb84697886b1566) (w 0x35061988b709a77 0x21d42aa8d438e22 0x2d1c2f486a10e66 0x21e410086e504fe)) (q (w 0x21bc31c862f10fa 0x209c69d88671752 0x6c40d686e31a42 0x2acc02b88710c06) (w 0x34bc4358af305c2 0x346e5958d1a9a77 0x31746a2c73310e9 0x2bcc089812b10e6))) (q (q (w 0x21d45ba887c9a8f 0x1bfc30187330e62 0x34ec697886b10e2 0x2eac10b8ab29a5f) (w 0x85e1708d2f10fe 0x85e10b81a510d5 0x34ee0fa81270629 0x34b4082810d0fb2)) (q (w 0x34bc43f86e105c2 0x190a10bc217104e 0x2bb418a81d503fe 0xc0c08287d9024e) (w 0xb8443d8b2b060a 0x34bc43f87290dc2 0xc440fe86429a5b 0x273457689a51a42)))) (q (q (q (w 0x209c3948d2d06d2 0x34bc43f82e110f6 0x21fa10bc18d042e 0x21d46978d2d8e56) (w 0x4345864217842e 0x49c09187d8961b 0x2b142bb8c369a5f 0x181c51488470ac2)) (q (w 0xcc443c830f03de 0xc0468b822b10fe 0x7340468b0d10e2 0x4ac6978873021a) (w 0x85c43d81ad0226 0x21ba586cd3710ee 0x9845fc822f0132 0x21fc42383730ac2))) (q (q (w 0x1b845138a290652 0x21ec183830110e2 0x181c1858ae1042e 0x2c3418a81f710f2) (w 0xdce69b887705c2 0x21ec1b981c715d9 0x4343ec4373961a 0xc540fa8373020a)) (q (w 0x21aa1b9c2e1161a 0x2c36423819715e6 0x2fe61b98827020e 0x2fe43ec810f1619) (w 0x209c170831503ea 0xac1154b0d86e6 0x71c4d24bf9839a 0x2fe43ec804d0456))))))))) (q (q (q (q (q (q (q (q (w 0x36c10b887b061e 0x21dc32e8b309a6f 0x21f42b086e30c1a 0x289c164887f1656) (w 0x8bc0cb886b1756 0x43c0158871108e 0x7dc3ec8879039a 0x34dc188805703de)) (q (w 0x6ac43d8b0d01b6 0xdcc413821705c2 0xdce1b98d3e961b 0xc2c18880df1a69) (w 0x71c126837f065e 0xc1418086c9039a 0x2c34170887b144e 0x21ac692837310d6))) (q (q (w 0x21c21b9c2e106e6 0x44c0958873158a 0x15fc6a24b0d95c2 0x2b840958873161a) (w 0x17ac15487dc961b 0x2d1c1078d290bd2 0x140d68b0d10d6 0x8dc0d881ab0012)) (q (w 0xc440fe88790dce 0x348443b86210716 0x2b84413812b10e6 0x16170837310ce) (w 0x1b9c393857709fd 0x8de26286b28013 0x2e6c32d865d10fa 0xc440fe827f10f2)))) (q (q (q (w 0x21ac5d1838310fe 0x2b7c10b81ab0316 0x63443a88770c42 0x4bc09687d915ba) (w 0x219c1708ae110e6 0x21ba3eec00506e6 0x21dc31087dd1752 0x4bc09687d915ba)) (q (w 0x1457082e110e6 0x2ea23eec37310ce 0x7f45494b0d8c56 0x21f426480c89527) (w 0x2c34437886b0552 0x201c02e8b470526 0x6ac0d6820f00da 0x2c361b98867000a))) (q (q (w 0x211c399819910e9 0xb841828b0d06c2 0x22002c289000a 0x14364887109a6) (w 0x44c1708adf050e 0xb8461187dd15c2 0x21e45498876800b 0x2b7c00286150c42)) (q (w 0xdcc433821705c2 0x1f760fe8c22800b 0x211c0ca80c3100d 0xc4087802b104e) (w 0x9fc0fd87d9021a 0xb841c583110512 0x160028ae101b6 0x1324215872f0a4d))))) (q (q (q (q (w 0x1741e4887d100e 0x83c2f582a9054e 0x6c40d581ad168e 0x21ca018c6e709ee) (w 0x2ee20cac6e71772 0x188443b88478b66 0x18ac437861510f2 0x21c2586c62710fa)) (q (w 0x6bc37586c709a6 0x189c43e81950362 0x21bc31088770b66 0x219c30a88790c56) (w 0x15fc43a4c2386e6 0x1b7426884fb0e5e 0x1a3c2fc83c91846 0x185443c85b3032a))) (q (q (w 0x189c43e862b10de 0x21dc3718b0d10e6 0x85c1b988670c42 0x132c064419585c2) (w 0x1cbc0c98874961b 0x21c2611c2a910fa 0x2d1c611886b1a8e 0x308e1b98867032a)) (q (w 0x1b8c43e8b7510e1 0x21d468d87310e5a 0xb84559873300ae 0x1443d8a27032a) (w 0x21e42648c2896eb 0x21ac154803110fa 0xa4c10b8b751853 0x201c5d4886f168e)))) (q (q (q (w 0x83c611882700da 0x219c0ca81ab035a 0x85c6144d2186e6 0x2ea44378b470526) (w 0x308c413806d100e 0x6540d581ad041e 0x3484579837310ce 0x2dd65ba8af29853)) (q (w 0x1344690c73f0db9 0x13ec2bb8a669a6b 0x1a3c2fc83c91a6a 0x1b8c33a85b3049a) (w 0xc443e887916ca 0x196c5ba886b0552 0xb8443d86e71852 0x21bc5a38005042e))) (q (q (w 0x65461188271752 0xc42018c37310ce 0x211c1858b7597d6 0xb8443d8675134a) (w 0x209c5d4886f000a 0x21cc1b988671846 0x65432d8b650062 0xc2c09787d897d7)) (q (w 0x93436e837f09be 0x284459582690b96 0x21f4154886b144e 0x1bac5b286e317d6) (w 0x2d1c00282e110f6 0x21cc1b98867032a 0x346a5f5c65b0062 0x9341bf830b025e)))))) (q (q (q (q (q (w 0xb8450882691853 0x346e002887b144e 0x2f4a69ac6e316c9 0x23b421585ab0b12) (w 0x21c42aa88750a3a 0x19cc43f87090a8e 0x21f42648b650ce2 0x34d468d886b0552)) (q (w 0x85c43d865b17d6 0x2ea4437805d168e 0x308c413806d100e 0x6540d581ad041e) (w 0xc4439837310ce 0x21e437285e891db 0x13243598681108e 0x6b443582a910fa))) (q (q (w 0x30a25b2c2930362 0x2d945138a1103aa 0x85c170887b0dc6 0x654002837310ce) (w 0x131c28e842c800b 0x6342e388750752 0x21cc476800510ee 0x1b443788070062)) (q (w 0x17461188271752 0x6ac0d68b47041e 0xdcc43382170362 0x32ac0a44005832a) (w 0x6563138d328063 0x4400a80170fb1 0xdce0ea8a42842f 0x89a476c5b3176d)))) (q (q (q (w 0x11b41e14b65838e 0x1c9c369851a9753 0x6bc26986c697d7 0x15544b241b18362) (w 0x30a6335870a9847 0x2832249c4930029 0x1682506c6e306aa 0x123c1fa4cab87fe)) (q (w 0x2040a04d1b8bf6 0xba43ec4d33824e 0x34cc0a08315011a 0x44c35b4d3583ee) (w 0x13dc1e483f91a6a 0x34a21fccd3307fa 0x18ac10746b78c26 0x50469a805d10ce))) (q (q (w 0x1a92694c1ab035a 0x346c4ba4d358d02 0x1468588689a6f 0x7e41f585fc9a17) (w 0x351623385d29a7f 0x7dc6a3c2e70621 0x183443388790566 0x201a6a4c87b0c4e)) (q (w 0x1ab443384ad058e 0x21d443e8d49168e 0xe5439987310526 0xcc40d88703070a) (w 0x6bc68582f710d6 0x21c400288690356 0x2d1e0898c5c8363 0x21a26a4c3c91849))))) (q (q (q (q (w 0x29224fcc00513f2 0x187c69e4a498a8e 0x29a62918a689a7b 0x21da696c1b11a59) (w 0x34f41fc8879184a 0x2d1c0a043f98d6e 0xfe443780990d6f 0x50404c852487f3)) (q (w 0xfe443a4b47828a 0x34bc20f814487f3 0x19c42d9808f0ba6 0x21bc43e88790dbe) (w 0x18ac313861510ee 0x17410786030c42 0x219c35b81ab035a 0x21d40d8887f07f2))) (q (q (w 0x6c63d883de835b 0x34b44fc81ad104d 0x6ac0d782fa835b 0x39c1fcc00510d2) (w 0x50a0d6c1ad083f 0x6b443846718132 0xea421441ad8dce 0x85e43d82168d6f)) (q (w 0x10a24bbc5b312ed 0x33ba696c3bf011e 0x13742494cef824a 0x26744bf85191336) (w 0x34b467787d90252 0x21ec2d983e70bf2 0x21ca249c1ad10e6 0x21ba3ecc1ad0256)))) (q (q (q (w 0x188431588770926 0xee01d83c28927 0xfe61fc80f710e1 0x209c43bc00510d2) (w 0x3c607882fa90f7 0x209a4bfc52112fd 0x17420643f987f2 0x34be04981409a5b)) (q (w 0x65443381a7100e 0xbec073872d10d6 0x21a40d581af10fa 0x21d441387d9000a) (w 0x21dc413851f0e52 0x31020cac1ad10e6 0x50418b827f0bba 0xcc41c28b711a52))) (q (q (w 0x6bc17d80e705ee 0x21ac0d5800510d2 0x209c3ec887f1a16 0xfe20cac877032a) (w 0x21cc0ca886f0a42 0x6560028869035a 0xfe6046841f028d 0x137c0ca812b162a)) (q (w 0x209a20fc1ad10e6 0x107e438841f13f2 0xba40fa83f9087d 0x16541898317042e) (w 0x4ac28a87210b26 0x21cc20f8877104e 0x2d6a0d6c195035a 0x124c43c4217898e))))))) (q (q (q (q (q (q (w 0x219c0ca86030c2a 0x1f640a143f9835a 0x39c5c7805d032a 0x6bc0d6886705f6) (w 0x21ec0d5800510d2 0x141fc887a800b 0x6561e2882e800b 0x1eea0d5c39f0f7d)) (q (w 0xe7c22741ad873e 0xf161cf85b0835f 0x2e921fcc47319b9 0x327c0ca441f8d46) (w 0x124e2908cee889f 0x2f222d8c60715dd 0x1b8c64745dd8c0e 0x1efe3258b368f77))) (q (q (w 0x282a3ecc63112ed 0x181c5cd48078c36 0x19962ae8664904f 0x2d620f0c00d03c1) (w 0x192c5a6482f8c46 0x21a630c8b6690cf 0x2efa435c6e71315 0xb94652486f84a2)) (q (w 0x78604281e090e3 0x2f32439c55d1725 0x11545cb487588aa 0x21e62ae8bd490ef) (w 0x21ee21480391805 0x21f62a485530875 0x21fe2d781bb0b8d 0x317a4bbc01717dd)))) (q (q (q (w 0x181c43f498b9576 0x6fe0df82fa93f3 0x1402505c00518c1 0xf44577c4db022e) (w 0xf442f34b158dd2 0x2d3649b8bc4966f 0x13ba5acc6f50db9 0x1b0c17d4b8f8d82)) (q (w 0x2040fa822a9727 0x45c1eb89c6972f 0x271e0028c7d09f6 0xeb45d2c65f0b85) (w 0x137428d43ad8d82 0x10ec2a684ec977f 0x157450484ec978b 0x2f3613c868c9793))) (q (q (w 0x1439e875901fd 0x2fbe12881c497ab 0x512620c10d18a5 0x2412629c125020a) (w 0x2c3e58789390c3e 0x2b5a62fc6970bfd 0x48c4364c618cba 0x274e4e98a9e991f)) (q (w 0x61c64fc1911009 0x29fe32a8a7e994b 0x12a44824cdd8c02 0x5c40844a9895a) (w 0x33be40f80150022 0x13bc27a83b11665 0x342e00287070cc2 0x146a694c56d0e31))))) (q (q (q (q (w 0x9e43554d3d8b1e 0x7dc5594d4b84e6 0x353e07b83749a9b 0x354602b805b0a31) (w 0x354e02680510a31 0xf1a6aac3e71505 0x13fa1e3c00d00fe 0xf7a6abc11b0b06)) (q (w 0xb644ac4d598f6e 0x130c25d801092b3 0x23ae00288ea9ab7 0x1cf24e4c0051391) (w 0x14005473d800a 0x1d0600287408017 0x1d2a599c0051665 0x143a1474b800a))) (q (q (w 0x1d2600287488e87 0x1e223c3c0050f0d 0x143c14789800a 0x1d1e00287468f07) (w 0x8fa3bfc0050efd 0x145ce423f800a 0x2dbe0028b6e973b 0x2f724c6c0051319)) (q (w 0x143c54bdd800a 0x3a600280e88f17 0x3272472c00511c9 0x14e42cb4005800a) (w 0x2040fa822c8a73 0x23b631788ec993b 0x13fa6aec3d50bd5 0x129c47c4d5f8242)))) (q (q (q (w 0x358e4af83149ac3 0x16cc0fb86310bf5 0x1d3e39e874e9acb 0x359e0e187490edd) (w 0x7aa6b4c0930291 0x1aaa6b5c7830eee 0x14bc6884d6d894e 0x1b1a688c6c7173a)) (q (w 0x5443647c38f86 0x35be49680170022 0x11e46b8c74b0875 0x13d417a8a2c9ae7) (w 0x16446564d758aaa 0x137c09685149aef 0x155438c88449af3 0xb41134d7b8a8e))) (q (q (w 0x9ac0b74d7d845a 0x4ac1894d7f84da 0x8c6b34d818db6 0x30a6b3c2f705f2) (w 0x360e0438b3f0146 0x6ba6c2c1d70bad 0x361e1e883d3000a 0x17f26c4c1190e85)) (q (w 0x26da6c5c1f907e6 0x33c5ea4d8d8a42 0x15f42bc87bc9b1f 0x26640f789e89b23) (w 0x3ec52949e9862e 0x19ec6c24d938ac2 0xf0418a89990bea 0x365e4d287269b2b)))))) (q (q (q (q (q (w 0x18026ccc3ab1ae1 0xb2444b4d9b83ee 0x18643108d9d928e 0x37c05681649b3f) (w 0x52c0a287a3012a 0x21044308a9d0b9a 0x91407380f701f6 0x34042fd4da18886)) (q (w 0x174c01d85d49b47 0xee32b86530886 0x367631586251b39 0x175a6d2c55509dd) (w 0x17ec2fc8215081e 0x103e32b86530caa 0xedc13c87470f49 0x1ab4353802109d6))) (q (q (w 0x279c10983750b92 0x2ca41a483391662 0x1722594c1bb0cba 0x18b42fd4da78cba) (w 0x36ae0dd82129b53 0x195c32a82211965 0x17ec02d85f89967 0x36be32b86551b5b)) (q (w 0x19540ff8a8d0c01 0x1ecc1ef4db18cae 0x2af44304db38f7a 0x36de09583149b6b) (w 0x39c0858db51225 0x52406d814a9b6b 0x48c09387a29b73 0x2a1e0d98a869b77)))) (q (q (q (w 0x4f26deca850f45 0x78c1884dbf81ee 0x15546ba84ec9b83 0x13bc17a870c9aeb) (w 0x35d44e884d50dda 0x168425384a5093e 0x35bc2aa87270aee 0x195432c8733094b)) (q (w 0x192422684490886 0x6e44a5894711d2 0x37044588913041a 0xa4c36786e30dbe) (w 0x225c4a38611070a 0x1e8a6bac9370e62 0x370e6dc81490252 0x17ac3a5868307b9))) (q (q (w 0x13c436084d70bd2 0x2f7c6e18cad00c2 0x11342248443133e 0x1b94308805d11d2) (w 0x368418088b087bb 0xefc48983dd01ce 0x177c32283fd083a 0x176c1d48947112e)) (q (w 0x8440d9801f0baa 0x184432b8653041a 0x36f21eec897128e 0x36844cf8bdf025e) (w 0x104420e83bf1226 0x77450888b10c8a 0x11342248443048a 0xb846e041dd8752))))) (q (q (q (q (w 0x9140ee85d516d2 0xc5c2ef86570ca6 0x2b040ed41dd83c6 0x12ba560c1e3048a) (w 0x2cc0624dbd970a 0x1124124814b0842 0xb5c07888609b87 0x32b461e8dc102ca)) (q (w 0x76401988b11b86 0x92c560800d006e 0xc5c22684490886 0x174c2ed864503c6) (w 0x194c02e820703ba 0x3c644b85df0cae 0x32b20eec5df0c89 0x244c6dd8da1027a))) (q (q (w 0x22c40ee841d077e 0x6cc2ea85db1422 0xc5c08980f10426 0xa4c6ba83dd03c6) (w 0x194c22684490886 0x91416983850cae 0x1cc44a386110492 0x3c61c98897126e)) (q (w 0x165a0eec6631319 0x1124399872709ee 0x196432a8385089a 0x2bcc1708b7487bb) (w 0x6ec45883dd17be 0x19742ef82491932 0x1cc44a3872d1296 0xe1422684430892)))) (q (q (q (w 0xc4a078c89701e2 0xf0a1eec3111902 0x6446b7441d8072 0x11342248cef0e66) (w 0x3c607882c70886 0xc42560c3d1080d 0x84c0f181bb1426 0xb1c40f4a138422)) (q (w 0x2ef4205889700de 0x1b41084b759b3a 0x18dc31982d2987b 0x32063a58d5885a7) (w 0x33bc48184ab16e9 0x112422182c70c6e 0x3566078893f089a 0x1cc1098a870811))) (q (q (w 0x195c32989030c8e 0x244a543c8970c06 0xf9c4908d7590d6 0x1b3c0898d59150e) (w 0x180418883170792 0x251c32b86550526 0x113465683850d62 0x3c449f84430892)) (q (w 0x21842b08b9c950f 0x1ab4353810f08fa 0x36c489865d0f46 0xc04185894b01ce) (w 0x279c4588a110dc2 0x6cc481862f169a 0x8345398061003e 0x86c0ff88970422)))))))) (q (q (q (q (q (q (q (w 0x19241498a8703c6 0x24fc35889470726 0x32b4301838501e2 0x2a1e2218449089a) (w 0x19242a685551b79 0x1a9c23e8a2311d2 0x252c32e86650d5a 0x17e25cec6e11226)) (q (w 0x251c2558b750792 0x195416382c919de 0x3c449f8a870cae 0x110c224844d195a) (w 0x225c0398da296eb 0x19541498d9d16ea 0x11242268cad0cae 0x2a1c078893f0886))) (q (q (w 0x195c54385fa96eb 0x3566078893f0caa 0x1b3c51e81b30ba9 0xc2c18988b105ae) (w 0x194c489886b0226 0x17e41e48bb71242 0x2e726d0c6570caa 0x2844180894701ce)) (q (w 0x6ec40f88b1059a 0x284c106806d0366 0x78c6d08b4d1b3e 0xe4c14988971ab2) (w 0x2a1c5ba8903070a 0x113465680f1127e 0x2c821c9c4430892 0xe4c509c6550cae)))) (q (q (q (w 0xe4e078893f150e 0x2a1e3298cb30bad 0xea427880e70295 0x244c04c840f150e) (w 0x103e078893f0726 0xa4c6ce80711b45 0xb2444b82cd19de 0x113432b80f1127e)) (q (w 0xb3632a84430892 0x2a1e2ea8b690ba5 0x2c8632b8653048a 0x24fc32a86570bf5) (w 0x48c1894b6981e2 0x1b3c1df8daf0f46 0x6ec49b85d50bae 0x2da40f1820d0366))) (q (q (w 0x225c1c286530526 0x3c449f83930592 0x2da616689030cae 0x17e41e48aad10d5) (w 0x24dc4898b210d9e 0x2edc4908b691b3e 0xe1416482cd1206 0x195c078893f05da)) (q (w 0x134c49042cd8caa 0x225c4898bb7081e 0x367c3138903126e 0x195c078893f1b3a) (w 0x134c489440f8caa 0x2c860898d74955b 0x2da60788a13127d 0x44c095886b1241))))) (q (q (q (q (w 0x17e448983c90626 0x6cc49b85d50d9e 0x194c0f1820d13ce 0x17ec32a8657112e) (w 0xb344a3840f16d2 0xe1432b86550526 0xb361c980f1127e 0x16d459483fd0c8d)) (q (w 0x28c427e440f8c06 0x4ac1e489211463 0x196418b86010226 0x24fc1c286570caa) (w 0x244a594c39301e2 0x103c10681b9094a 0x1cc4399894b128e 0x110c32a86590e5a))) (q (q (w 0x23a4324844d0892 0x502207c8970c06 0x36ec4cb44a58212 0x78c20749978f46) (w 0xe141668b290526 0x1974396894a881f 0x18dc48184ab0d5a 0xa4c30182c719de)) (q (w 0x18c45a682c9128e 0x110c22682cd081e 0xb36078893f0892 0x36ec68f86b10c8d) (w 0xb8418881f70616 0xe141c982cd1162 0x244a207c0f1127e 0x52c2918d6f18ba)))) (q (q (q (w 0x91420782d3012a 0x113422484430492 0x43409589210226 0x3c449f830b1b76) (w 0xb344588393070a 0x17e41e48a3085a7 0x44c095892105a6 0x195c32a86590616)) (q (w 0xe4c078893f070a 0x1e8a078c2cd1162 0xb42166c105021a 0x92412286330c6e) (w 0x4ac0a442d381e2 0x103e39782d08727 0x28c60788249048a 0x2ca617086e1060d))) (q (q (w 0x2da607881931191 0x2dd63738aad09f5 0x28c45cecb691259 0x42408183a29463) (w 0x62c4644bb78286 0xf245194c5d81e2 0x24dc4c185d49967 0x195c329824b0492)) (q (w 0x252c69488609307 0x1452677c341067e 0x62c4204d599352 0x23246cec12b1aeb) (w 0xcc46774d9f81e2 0x3dc1d78b3b19df 0x147c45889131082 0x33dc6ac86cf05c2)))))) (q (q (q (q (q (w 0x232432986591b3e 0x24dc0fb8b9d01e2 0xb4c48186551aca 0xe426cfca311426) (w 0xb841bb88b119de 0x1646d883170d9e 0x18041698d9f07ea 0x19645ce81f71426)) (q (w 0x195c32984490caa 0x28c407888c90526 0xf242bb8b7499df 0x2dd61f9892119de) (w 0x210469481a51259 0xcfc0a4894b10c2 0x22c41c883310682 0xc5c36782e106ee))) (q (q (w 0x7dc50982231546 0x2dd41fa85050a16 0x194c22486591876 0x28c407888c90526) (w 0x19546cd450b99de 0x91466e4aa38cae 0x17e25bac6570496 0x195c32a8b750436)) (q (w 0xb4c5094b759462 0xb4e5188b750a16 0x134c2e98a490e31 0xd044a589130dbe) (w 0x195c32986590662 0x28c616b83108a17 0xfea524c1b305ee 0x148c215814300b2)))) (q (q (q (w 0x28406080930786 0x24b4420816f0a06 0x3dc073854710c2 0x267c5178d931952) (w 0xea4489894b06de 0x29242ea85d70dbe 0x13dc285839106ee 0x1124221824b048a)) (q (w 0xbb414986570ca6 0x2dd607888c905a6 0x140c060858f0b55 0x24b4420816f0a3e) (w 0x3dc2a380e710c2 0x28bc59d8d931952 0xea4489894b06de 0x29242ea85d70dbe))) (q (q (w 0x92c122839106ee 0x232414986570ca6 0x1e8a060c2ed01e2 0x14840a38129024a) (w 0x13d407380f71082 0x87c0e883a90a8e 0x17542e987190076 0xd044a589130dbe)) (q (w 0x2dd449080c10662 0x232432b86530cb2 0x1cac49640c181e2 0x23241a0894b16d2) (w 0x163c393421f81e2 0x24b41b7c6550cb2 0x87c1c883770326 0x87e07888c90526))))) (q (q (q (q (w 0x2a7c35e817709fd 0x251c2bb894b0682 0xddc39787270e56 0x24fc37286550cb2) (w 0x140e07888c905a6 0xe441a0872b1295 0x3c446482930a06 0x24dc10f8921173a)) (q (w 0x47c3a540c18182 0x246af821f8876 0x1bb4013845908fa 0x1c4435686a70d7a) (w 0x19744348a9f1932 0x1cbc39589471296 0x196439385770b2e 0x192422684490caa))) (q (q (w 0x16bc490829311d2 0xb4c49f86e50c0e 0x3c446482931a3a 0x292617083108a07) (w 0x260e49b86e31305 0xc5429e8dbb1ae9 0x1b844a5834510c2 0x22c407888c90d9e)) (q (w 0x29bc18a4b758662 0x260c2818b7505c2 0x1712281c0c11162 0xc52537c25704b6) (w 0x22c428182e11b3a 0x30607888c90182 0xddc281c12b062d 0x3c446482930722)))) (q (q (q (w 0x33be367831096eb 0x1eda68ec0950855 0x148468e4d5f8e96 0x366e1d7887e9a3b) (w 0x2a426cec1b90425 0x1cbc5ce4a9187a2 0x92412280c105a2 0x1d3c03b40c181e2)) (q (w 0x7043b587828e9f 0x1bb42a68708973b 0x1e9c3c883b71b3f 0x114c60f84af0f8e) (w 0x17142e186ad004e 0x16bc14988e90c92 0x24dc32e82d3127e 0x1b9430183fd0c7a))) (q (q (w 0x252c05a82d3127e 0x176c01c88f0816b 0xf0c32b86530dc6 0x194c22186e30bb6) (w 0x2c840a043b78cae 0x39c51882f88c93 0x2dd449083d10c92 0xe441bb8c5d1082)) (q (w 0x19041db88b10682 0x88c11080b51206 0x251c16a82d11296 0x92412286b10e56) (w 0x24fc07888c90526 0x2da449680c105a6 0x3060398212816b 0x802110c9c90419))))))) (q (q (q (q (q (q (w 0x333a10cc04f0432 0x8542ea422380b6 0x2d432b86530436 0xb3c1e38200876f) (w 0x16d42d883c91556 0x24fc0788443048a 0xb4c05a821903c6 0x175a167c4c50492)) (q (w 0x240a10ac21b042a 0x147c291892107a2 0x914101840e878f 0x1c9a207c0f10492) (w 0xddc0a586498b46 0x142c278839101ce 0xa4c32a865909a6 0x92410c80f11192))) (q (q (w 0xea410d891305a6 0x2d42078897042a 0xddc1b742158ca6 0x8541a089210722) (w 0xedc45886df1296 0x103c44b821b1306 0x2d407888c90526 0x86c2154215926e)) (q (w 0xb3c16a82d1098e 0x92410c80f1048a 0xb4c49f85b10792 0x248210dc0b503c6) (w 0x86c48183d11a62 0x8542d883c9078e 0xb4c49f80b503c6 0x24b407888c91aea)))) (q (q (q (w 0x856342898c816b 0x3c446481930169 0x3c62aa8a1c816b 0x86e32e81bb1931) (w 0x9260d9865d1931 0xf44307813909f9 0x3dc59d4139894e 0x15602a83f6859f)) (q (w 0x320a169c55518e9 0xb6417b42d58aaa 0x3dc1d78b3a86df 0x103e3b781c0876f) (w 0x142e1d7854d17d1 0x2f72358c7470fc5 0x2e1425947a78e92 0x260e2f2821091d3))) (q (q (w 0x28c608b80eb0279 0x2c860de83b50b8d 0x2da60f483db0b61 0x197e32f88750d59) (w 0x16aa5bac0730819 0xaa41c84b85898e 0x2322667c37718bb 0x35d64968d750e66)) (q (w 0x3686376852d0e11 0x4d6562813512c9 0x21066ba818d1081 0x35d608b811d0e95) (w 0x368e37783390e15 0x21a26d7c5c105ed 0xe426d8c5af075e 0x9543524dbd854a))))) (q (q (q (q (w 0xea44cf4dc18d56 0x371616c83269b87 0x1e2551caa3127d 0x371e21d87550312) (w 0x1a926e4c4550d59 0x19645bb4dcb8cba 0x23c449b4b778caa 0x78c0fa85b1059a)) (q (w 0x134c5e442cd9082 0x36d66da88409b9b 0x5245528d530f45 0x104c2eb47a39082) (w 0xf1c55144138832 0x251a1e3c8410792 0x84420cc2a90e5e 0x2a8e44b81e300ba))) (q (q (w 0xf1c67b82cd127d 0x210418a81411546 0xc3c66e42cd85c2 0x2b0c00483f5127e) (w 0x36d41668113024e 0x1964122872b1296 0x195c224824b0caa 0x134c291890309ee)) (q (w 0xea122c8411226 0x19146d889370dc6 0x251c4898903127e 0x91612288c88077) (w 0x21040a38aa30629 0x21a404786b68497 0x251c01d86430b5e 0xc3c300872f127e)))) (q (q (q (w 0x196443580090792 0x44c55686570caa 0x92c6dd8d1f126e 0x2324395894b1b6a) (w 0xee489884105c2 0x78c49f8af11205 0x51c18a8cf70132 0x2340a5424b9082)) (q (w 0x23c449b824b1b76 0x36d442082e10076 0x24b4122872b1296 0x1c9a01dc92d0e66) (w 0x1cbc2d18947199e 0x21aa122c6550cb2 0x91444b83c719a2 0xd0448984d30dce))) (q (q (w 0x22c4464872b1296 0x24b4399892d0076 0xddc0bb8008848b 0x134c32a86590722) (w 0x261a084191226 0x36ec6b4818f103d 0x2182125c8411942 0x2444b824b030a)) (q (w 0x22c4464872b1296 0x1ccc496803b048a 0x35e43d14009925a 0x163c420851f0256) (w 0x2649680091242 0xee4a382371205 0x194c32a86270c56 0x24301892d016a)))))) (q (q (q (q (q (w 0x1834309803a846f 0x24b405a86530caa 0x225a01dc0090c06 0xec49f82371426) (w 0x17a2004c0090c06 0x64c004403b8d76 0x165c5bb42379192 0x16642268449046e)) (q (w 0x17a2122c00909ee 0x2f42125c27704f6 0xb3617b820d05ae 0x145a1e3c1e91ab9) (w 0xf0a208c5210822 0x21042218141005e 0x24dc2ed85d50822 0xbdc07381b30376))) (q (q (w 0x210432b865305f2 0xb5c36782451242 0x360418583131162 0x91449088410256) (w 0x61c4304411912e 0x2405a839506c2 0x24c0c8881e8833 0x2442084438282)) (q (w 0xf242d8444981ce 0x148431e8517126e 0x106411b444d9082 0x10641c282368833) (w 0x8dc1c284108833 0x168e16b8c688823 0x24dc2ab8c971205 0x176c4308913089a)))) (q (q (q (w 0x23401c8109045e 0x7dc3678997127e 0xc4c6c081e303ea 0x2d432b8653062e) (w 0x110c1c288410012 0x2422482fd0366 0x91449085a31082 0x8dc20884191162)) (q (w 0x91449088410256 0xebc5c989f48013 0xec427a42458376 0x10463718b8885fb) (w 0x2419880b516e1 0x14845104009846e 0x8de1d78970816b 0x106665b86c513e1))) (q (q (w 0x1aaa221c0fd0e85 0x6dc3c344498902 0x47409e444d8f72 0x12c108465380c2) (w 0x195e1ef80450cab 0x1aaa32cc4790891 0x319a35bc48308f6 0x20e40c78803098e)) (q (w 0x207e0248d8e8f47 0x134c3738ac509f6 0x33c4354841832a 0x1d843d980ff0cae) (w 0x21860ca843b0f7a 0x7444bc1bd0425 0x1ec408f87409163 0x13ec32c80490cae))))) (q (q (q (w 0x13c41da8399158a 0x12ba32cc6e709a6 0x158c32e86ad031e 0x1adc3c787c50f9a) (w 0xaa45a286590a66 0x13c427784590732 0x9c109465989a6 0x195c68484489193)) (q (w 0x13ec024874b0f6e 0x112626986e7158a 0x842481c15d0721 0xf6c28049138276) (w 0x1ab2490cd750e96 0xe42496c8790cc2 0xc8e3c28323063e 0x13b2192c3250a6d))) (q (w 0x1b1a49bc3b3176a 0x1e06328823d0f02 0x2b8c2d884810d15 0x1fd45c38827040a) (w 0x49fcb990fd6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,235),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,66498889919007499012456581),(24,972895727280898183),(29,4538430527368699109414),(42,1035941177416278159),(90,968384432145899670),(96,3837251556495415607321),(114,968373436022988947),(116,168797668150216573936684183442075429158916),(120,4612122914324849532953),(154,423388948346871833),(156,34155954870293305093595161),(173,302085782737004513073710735381),(202,548888),(213,222108194734179),(214,218259904036963),(215,224307217989731),(216,14462706763836066160646),(223,454892702778163205),(224,10773132750418941878276),(225,10773348923201055662084),(226,10773348927599370608644),(233,99517413433477),(238,20771479616327491572077834781940203566),(240,8523422693281852891271),(245,1324083581899038726),(246,1324114368627269638),(249,8634116660276118233255),(266,18777597050402363529304283675741339692),(267,8301940153461960220805),(268,1035925232752582793),(269,4612194981816908029993),(271,2150158273491163044391430826016772),(272,144297005627674727207321776929832091926532),(273,972895731106242695),(283,3837377677628765970468),(287,1806001728584532012),(290,3726625148993387438100),(292,743162665577013349),(293,4353900032388126728239),(320,1053947328648847525),(345,1053948428160475305),(349,8892267488467496321164),(358,470462553483873065505227350052),(359,382843355748802585),(361,6678284360168126455881),(362,4612122914325990383641),(367,1751932144374407186),(382,414377899861377029),(384,103366241058964),(389,12752167062),(401,14905261974123822055442),(402,36875705900513246224801843),(405,9298023808193998979227),(406,9003029036947452944562),(427,1053948428361777309),(430,1139539361270186141),(439,32989308690468),(440,1135012671898681500),(441,9335097462319832539309),(442,3984965149811403989012),(448,128655814025388),(451,69823140833611887920095368),(457,118761685459080),(459,80273342496835),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(470,4169432590550513066057),(475,3726625148993857298457),(476,11953940561512800755716),(478,7969916788280344584325),(481,112163609419908),(482,213861857525859),(483,35667149065323534828773383),(494,1035932379846656168),(495,12027736546106405347334),(496,12027736550504854511622),(498,1044962122311262409),(506,963883583378350214),(507,1035941177416278150),(508,138554573168781),(509,1035945575865442438),(519,14905203422929881440260),(520,125906699329684),(521,8707894637619850805385),(524,436895897461628957),(526,112163609419925),(527,1639378441399312433),(541,15053020595190753755202),(543,112709740839044),(545,119989023840511190087385094),(546,113809252466820),(548,1260133678131183026085248648736104383881822212),(549,120406322233476),(550,17614319690372888063741565640026431525),(551,5704802357),(585,1040449724912705683),(594,707149264204136581),(596,1080973868241920017),(600,2271892346101135253292025345753104),(625,119861130453138),(638,51682885550102),(641,118210252030105),(645,563005484866117705),(646,8265145763751085457574),(665,52232909922324),(668,1008928926910300366),(670,846776247090651269),(690,139104327958592),(697,138553499295900),(698,60754721230774898969837608),(721,12953239603),(728,56631627399206),(732,309520677154868823049275588645),(742,118757524668551),(743,810740302977540228),(744,125906229428372),(747,1062977070777794724),(750,60480052568102),(804,1126030763827601598),(809,391835709247488007),(810,3837242549296160636935),(811,807168341448865030987638505513),(812,1260133678131325025235999860118101137473896468),(815,4169432590550647283760),(818,68726255427661),(820,13429788193594314358860),(821,13429734148748914294828),(822,13429788193594314162220),(823,13429788191944442740780),(824,7969898756286629200020),(830,1080994217999302828),(831,1135039063399170220),(836,1648379043718676558),(837,1648379043718479918),(838,1648378493358686254),(846,1080995317645164718),(856,1643872141999194156),(859,508963938873499696),(889,1819522427433730106),(922,1777731),(926,1751936540138848260),(927,16845750444),(928,1769950938648330244),(929,1787965337157812228),(930,414377898519330836),(931,1751958533056086060),(932,1823994134176776196),(933,1842008532686258180),(934,7748447747163028619411),(935,178283313818643190094904737796),(937,3252489),(938,3350793),(941,3252501),(943,3318037),(944,3350805),(946,3350817),(948,3219749),(949,3252517),(950,3285285),(952,3350821),(953,1643869942170574854),(955,3252519),(956,3285287),(958,3350823),(959,1769972931565568044),(960,120896935875003354626555922),(961,1783483730447679532),(962,1819486138784964626),(963,1819512527466643500),(964,1842030525603495980),(965,277330607695589446404865884176),(967,14352044320389790793794),(968,14499618272979467206722),(969,14794766178158820032578),(971,3219773),(974,3350845),(976,3350847),(977,4077200137519648869663935199453208),(979,2150098845719447346883892655210500),(980,3252549),(981,3285317),(982,3318085),(985,3252551),(986,3285319),(988,14942340130748496445506),(989,125906229502109),(990,14610298737421724516418),(991,15053034108739421585474),(992,1053969319149797526),(993,990389512482585277066178412594),(997,89162411699641512257749008),(999,3219805),(1004,1040457422434017449),(1005,1837536825943212090),(1006,15503605935),(1007,3219821),(1008,80273342496875),(1010,756685010740740136),(1014,1026900988382969956),(1016,900800198816596040),(1019,80273342496852),(1020,864771401797632064),(1021,1134987379439861884),(1022,1080944183911415920),(1023,963850593599782998),(1024,1035908187637710950),(1027,4612194980715517452305),(1031,8523301078498788278405),(1032,657604719426961424),(1039,175807434773135138068101242884),(1043,59380540940324),(1047,3726625152843020312601),(1048,684627416702812184),(1056,232759024658408804971605827588),(1059,1085494519158989001),(1063,869298644078583836),(1064,508946894631018513),(1072,5323619866086588922375011934777354126706420135790491281301508),(1075,307042076661112988414421516332),(1076,563012082607079492),(1077,47834460635158),(1078,1008886589873487968),(1079,563007134804353069),(1080,1031423831812808851),(1081,563007134804648013),(1082,468429892288651341),(1083,563007134804615245),(1084,68725181653069),(1085,70126110225834137407889544),(1086,123314344747336099095494722),(1087,3837386693623106936873),(1091,810728206269186100),(1099,3837377657284981751813),(1104,309519165997544756919897989124),(1112,3837377657284981858309),(1116,864775251229179968),(1124,3837233542096905895941),(1128,604183958513249628683049336892),(1130,3984965149812410720297),(1132,3837377668281373466665),(1134,1134992872366907445),(1135,119860593524820),(1136,125357748199465),(1137,815235655193903188),(1138,2150098844208105591415719610859524),(1140,2271892347914856037619194541916176),(1141,2150098844208105591415721020260358),(1142,1071983720276877513),(1143,8523395679932774531204),(1144,125906229469332),(1146,1053966022829768839),(1153,292768063861006357),(1161,3837138962656239230997),(1168,8295797712875854511016283685928964),(1174,4612194982365590298672),(1179,3837377684775725842509),(1183,67793143096009265356912377650185904169),(1191,463922444504809545),(1192,463924093772251215),(1193,531476438915391510),(1194,779213455781740692),(1195,563009333223923780),(1196,382838957635182617),(1197,9002880402216092672153),(1198,463922444504735766),(1199,1071984270166614182),(1200,8117549263472565567628),(1201,51682885394454),(1202,50583374045204),(1203,270245118056046617),(1204,13540387581146570522690),(1205,977365238222061640),(1206,508967237945262128),(1207,977365238222078024),(1209,4899495977),(1210,1044962122311188649),(1211,8634058124478226407589),(1212,68311392817365298662866984),(1213,8560329705974398525606),(1214,68309917077839401898541080),(1215,8523364151435908554902),(1216,8006751703237483102272),(1217,33551528880983088688341000),(1218,1013428127148482695),(1219,1026943867390058592),(1220,815237854485725320),(1221,126457260343401),(1222,262470492037476332793191841836),(1223,97867877499015),(1224,968384434159108228),(1225,846776247359185044),(1226,104464947265671),(1228,128654807236758),(1229,8560262140434176327816),(1230,1044962122310688903),(1231,47834460618772),(1232,1080989265095893016),(1233,139100368904340),(1234,15705039020),(1235,8892375584755768656008),(1236,14161330326),(1237,46733808001044),(1238,104465551270023),(1239,8892375573760652378248),(1240,8560158544446727987336),(1241,8892235973167320187016),(1242,563012082607030332),(1243,7969898747490334834833),(1244,6493961058811382923397),(1245,972888030699503761),(1246,106115489980583),(1247,972863841443577989),(1248,9003029041897000100018),(1249,45633759518740),(1250,743151116342337574),(1251,10779756655022886570788088330953265099869750607876),(1252,2150190453584585897409895756611588),(1253,5111771407403575510474127448834244),(1254,1139539361270243502),(1255,8301958157414907936913),(1256,2150183033198643116711202311913476),(1257,37783101313563761207377956),(1258,76473561146694288360972484),(1259,1098977826827305021),(1260,1099002568590901426),(1261,486445941139333188),(1262,3984965149814021595204),(1263,1126034062429536443),(1264,1099002568590942395),(1265,139100368904339),(1266,3837377660034230853670),(1267,4169419053361002782758),(1268,1053946777953443990),(1269,139100368904325),(1270,54431530385428),(1271,9335151503865624019122),(1272,436895898602479645),(1273,90713266470932),(1275,8412616123095850721344),(1276,463926291520200745),(1277,563017031214440493),(1278,454914145604223049),(1279,810733700538114069),(1280,3726571104149598183449),(1281,8855464086055177527368),(1282,8412616116498780954676),(1283,563017029805154357),(1284,563017029805252677),(1285,247610980104290664207699984388),(1286,1031430430090764457),(1287,81919790981188),(1288,134153036538020),(1290,8855193828844775448616),(1291,4169401049959085973512),(1292,1099004215777730733),(1293,563000535318700052),(1294,4612100396326712680473),(1295,475423382946137693177195593753),(1296,972888031773270166),(1297,563009333223923732),(1298,554002134774620228),(1299,1053948428361834670),(1300,1053946228801650845),(1301,7084401004151520624668),(1302,68725651431484),(1303,563000536661000252),(1304,391859898503290888),(1305,4169419070955336572998),(1306,4169419059958408093734),(1307,382843355278901268),(1308,7379454324941129851014),(1309,1098977826827509908),(1310,382835108740366361),(1311,900799097895395409),(1312,8117414155483744444549),(1313,9335097462319832473764),(1314,108307600261140),(1315,436895898602676292),(1316,12752167078),(1317,4949482415780776796520441406890021),(1318,1126004373065261210),(1319,7674638263315883761806),(1320,68725651243059),(1321,563000534983155732),(1322,1040437078246555688),(1323,4868332964281059952613237246247048),(1324,7674534665130284777605),(1325,436896998315434013),(1326,81919790981202),(1327,68916151280405058473836608),(1328,563017031214735452),(1329,563017031214342189),(1330,6494042135699504857224),(1331,15973728443),(1332,1013420428419604628),(1333,680108420758126662),(1334,623995531359238162279860240532),(1335,468429893160902701),(1336,13825794191),(1337,4169292949822187552793),(1338,4353927054535982473286),(1339,562996688168656916),(1340,70428415521770479946375336),(1341,1044962122512515238),(1342,117657945956485),(1343,131407143190700),(1344,623995531359238162279457529989),(1345,1013430327178879174),(1346,118761685827731),(1347,604186074354943536044875022504),(1348,6641476447009623318580),(1349,68916151280401209981665300),(1350,13356122247),(1351,99515734925349),(1352,35667149065321336745304102),(1353,1071984270167023791),(1354,69521204589670400624230553),(1355,8486470663838111170694),(1356,9002983985007522160773),(1357,8486358055704008655001),(1358,972888030967963781),(1359,563017031214735420),(1360,1040455769877504071),(1362,118757524684933),(1363,846776246755106969),(1364,4169432575156343152648),(1365,72846082639502610793832584),(1367,127006345150639),(1368,7969930299079226622021),(1369,12953469094),(1370,103366240837765),(1371,9224412490427845296295),(1372,103366240018453),(1373,126457259827241),(1374,562997787881611284),(1375,1013428123927232648),(1376,3837386685927331012676),(1377,463918595878494230),(1378,51682885672982),(1379,1071983720276738214),(1380,594283158540450264216363139238),(1381,73753035317191151377784965),(1382,124807187701924),(1383,124806717800596),(1384,1013428677844189334),(1385,73752924623199418436657316),(1386,3837283095438514528273),(1387,508966136420106257),(1388,131956697014313),(1389,127005539614855),(1390,1031423832416747653),(1391,16040476847),(1392,12148138134),(1393,4353927054535982620710),(1394,70126220906302428157116551),(1395,1013428677844287638),(1396,137453853196399),(1397,1080943079768596521),(1398,128655008563350),(1399,531472589483352083),(1400,463926292795432998),(1401,12953493654),(1402,792725353370058887),(1403,562996688168853533),(1404,1071984270167023814),(1405,73753035317191152250495140),(1406,8855301925678172479529),(1407,8486403092793753395252),(1408,131954817966121),(1409,9298185943824139460677),(1410,125355601207437),(1411,14942340133497879494722),(1412,70125667436395982534803588),(1413,1098977826223325317),(1414,8892344050210917433480),(1415,131956697792617),(1416,1135039062794535017),(1417,131956831232101),(1418,463918595274121235),(1419,1026930678283706420),(1420,1085496168560271496),(1421,1085494515803168934),(1422,756688860172288040),(1423,810732055700734004),(1424,3837377684775725506565),(1425,132506655146153),(1426,132506655170729),(1427,454896551270432809),(1428,139100368961684),(1429,1098981675319574661),(1430,14315051745353585434628),(1431,68916889132202542184505492),(1432,4612172464368527310884),(1433,262468981064678267941168398340),(1434,4169432588350818648072),(1435,35667370430758769427931209),(1436,56826191711672146827321412),(1437,382843355748802580),(1438,752191854459879465),(1439,1053948428160475281),(1440,123314603042287727034376258),(1441,6678428501746964791380),(1442,62129588469808),(1443,8265105208261137842324),(1444,124804368728071),(1445,414377900465430553),(1446,1026940575633997924),(1447,75564874335441879278264467),(1448,53332421550148),(1449,1076422440328495152),(1450,495453140528414790),(1451,981897982156210240),(1452,1139544861311647922),(1453,7674750854955835465861),(1454,1067415241476603984),(1455,12953493527),(1456,36876591371251481760538674),(1457,62129588469840),(1458,8560104498502420471974),(1459,4612194982366664212548),(1460,463926292795170823),(1461,16912310332),(1462,117268165960611931365933084),(1463,309517654212963832241597022236),(1464,12953551024),(1465,37783101295547713162223652),(1466,3837283095438514528281),(1468,8389484636),(1469,68725651243067),(1470,68725651234845),(1471,6174711875),(1472,1098981675319459988),(1473,3984965149810598518789),(1474,8302034753247350694033),(1475,13429788193594314162225),(1476,134153036538004),(1477,58830852235300),(1478,4501537035372787810354),(1479,54432000286740),(1480,68725651152941),(1482,68725651284027),(1483,1044928033289609351),(1484,4353900032388327940143),(1485,486445941273698340),(1486,262460819671553603842240454660),(1487,35667149065323536305479750),(1488,869298644079050780),(1489,139101174407316),(1490,4169432590551519699012),(1491,486445941273698372),(1492,130305551278212),(1493,139101174407332),(1494,752158315127275528),(1495,468429892825489444),(1496,8322416704),(1497,7121258454154327588892),(1499,65289336770480576039813254),(1500,1085494518957662409),(1501,72846340826363998915141768),(1502,3837283095438648746009),(1503,999919528229519510),(1504,4612172464368527114300),(1505,108312969494662),(1506,8275532635339373413657462557933634),(1507,76171551048213166906933438),(1508,563017029335531597),(1509,1085495069048881318),(1510,1648378493358686247),(1511,58830852235332),(1513,70730204196258027646017668),(1514,163423802254450952530827460612),(1515,2271899778577775274351287710793772),(1516,75566645376010738036424871),(1517,68725651497020),(1518,14905446628855839596585),(1519,981902380337037398),(1520,8892371097102147199126),(1521,130857119236286),(1522,1085494518689226953),(1523,972895731106521223),(1524,50583642480708),(1525,8781650096413811916950),(1526,3837138965954975301639),(1527,10773348927599706152964),(1528,4612194982366664065072),(1529,1126021966526472382),(1530,1130537659036631188),(1531,70126220933327874010955926),(1532,8560104494653659848837),(1533,37783101295547713162223684),(1534,1080983771162443888),(1535,68726725247067),(1536,8523395679932774949014),(1537,70126110225834137407783044),(1538,8560262142083443769477),(1539,70126110225837986101665990),(1540,999917878962077831),(1541,999917878962102407),(1542,9334917296341484306460),(1543,8117490733720443977873),(1544,9002857884217016221843),(1545,15053002578593220976646),(1546,1134999471584419880),(1547,562996688168656921),(1548,118761685459092),(1549,277331515718200808123054522372),(1550,18611402971251436539972530031500501053),(1551,4353900032388126875727),(1552,7084310912915574169664),(1553,563003285574426644),(1554,127008962560169),(1555,936845489248256133),(1556,901258132033129809412350246956),(1557,104465551450281),(1558,85770296369245),(1559,1085494518219350185),(1560,120411020517574),(1561,1085494518957547718),(1562,454914145603756037),(1563,549702806031294986360667471910),(1564,563017030878896181),(1565,122608969900183),(1566,3837138962656239230993),(1567,972888032578576517),(1568,972877035583185029),(1569,4612194982366663966780),(1570,3837377677628094857224),(1571,972875386315767943),(1572,37783101295547711215902773),(1573,999917878962176153),(1574,53332153090070),(1575,1080989266169634856),(1576,131404995559591),(1577,972895729159970963),(1578,972895730300928153),(1579,1099006964086784148),(1580,50780529785106249844572200),(1581,4353940564784773193801),(1582,508942496182009897),(1583,1044962120431952038),(1584,4612194980715517313041),(1585,83019436843093),(1586,81919790997589),(1588,12953469078),(1589,53332488675408),(1590,869299193499721885),(1591,73753367372096930460377261),(1592,1080956276592681000),(1593,6198813158030546354216),(1594,6678284360167790911561),(1595,685850821877394178768682688578),(1596,707149264204210309),(1597,6678478045741919027240),(1598,463922444504834070),(1599,7010564445374929100873),(1600,252563344724350999821138575364),(1601,414377900465627161),(1602,4612194982366798454852),(1603,10810269458237556883522),(1604,6087988553658181394524),(1605,4169432575156343218193),(1606,1035925232349929606),(1607,8264830478786988376160),(1608,1031423832416821381),(1609,4169459613797343305745),(1610,3984965149813551693844),(1611,454914145604149268),(1612,508966138433806372),(1613,4612194980714980483113),(1614,1044931881915850887),(1615,85771571437596),(1616,972870438781919365),(1617,68725986992195),(1618,10470162529),(1619,1013428677843796115),(1620,563003285440069692),(1621,3579091739247060246597),(1622,981897982155882520),(1623,66498963782544987180384389),(1624,5839020054),(1625,7342313103625336520777),(1626,1013420428419604630),(1628,328801260268757000),(1629,131956831232073),(1630,1040455772629680294),(1631,1031427680908943508),(1632,9002826357370961207429),(1633,51682885672985),(1634,8265105199464843477137),(1635,1013431976379072665),(1636,8818075149170713051206),(1637,999917878962176135),(1638,8191327264457945718919),(1641,73752924623204367514050724),(1642,8560329707622726180999),(1643,8302034753247350726857),(1644,8449478080004202143892),(1645,81919455436868),(1646,8523413684433733386406),(1647,9003056070092773687460),(1648,73752924623204365970473093),(1649,563000534513369133),(1650,1139544861982818492),(1651,1135039063399170237),(1652,999919528296767623),(1653,4169459613797343305769),(1654,562985691106394148),(1655,16443228326),(1656,972877035851686038),(1657,1062977070777794597),(1658,11141300371),(1659,127005539770518),(1660,8560329674634894049415),(1661,563003285440184388),(1662,131957436235919),(1663,120411020517526),(1664,752158315597078536),(1665,999919528296767638),(1666,12953370774),(1667,64877025181766),(1668,12027736547755672788998),(1669,170159961016954809447304334504568998232070),(1670,531478088182808646),(1671,9335178535360133562461),(1672,760206096035976525931016492671287838931701166679175249924),(1673,72846562344937562689806512),(1674,531476988671180870),(1675,1044962118485704840),(1676,972888030699503751),(1677,574474002033391393989526339718),(1678,70125630574459423940616337),(1679,1031423832416788613),(1680,9003029036946714640556),(1681,6973648475517619568776),(1682,106114818891945),(1683,1062977070777532485),(1684,76473782561670216627486877),(1685,972895731106496665),(1686,617050328923709508),(1687,761192459732680849),(1688,123709488152729),(1689,92919001415815),(1690,1076422440597127248),(1691,574474002033391393987513073798),(1692,3837377684775725768740),(1693,97867877523591),(1694,1013428127752831126),(1695,8560329705973458739335),(1696,12953452605),(1697,869291493495242844),(1698,73753035317191154398240964),(1699,12752216230),(1700,127008962322503),(1701,508963937866604583),(1702,127006546477225),(1703,32644834507272614469509145),(1704,999917878961823879),(1706,8523409192380991725769),(1707,531474789647925273),(1708,999917878961815702),(1709,8634089656273022886021),(1710,35667149065323534828748807),(1711,1472713363241877508),(1712,7896107245602079424593),(1713,1071984270166507670),(1714,130857387729065),(1715,2028404386586195586886435954900998),(1717,32038674249289998237229062),(1718,4169459613798484222000),(1719,1008926177124515936),(1720,262470492037476332790507159556),(1721,2150158271677700505475193753354244),(1722,15089828501747556081668),(1723,8302039255746660728856),(1724,122060287959187),(1725,5071206586985648889196275609280536),(1726,1044931881915957381),(1727,1067474069576982676),(1728,118211661512857),(1729,579414275919322376788329480325),(1730,8707908163811694452869),(1731,2028486098790218399601680219283477),(1732,14647012045846229434372),(1733,8560329705974398263431),(1734,7933005259342915731601),(1735,163423802254450953630540414980),(1736,119687567288493311217205314),(1737,562996686692458525),(1738,579425762301172846583568580741),(1739,1126030764431622316),(1740,17614096571487847391846150224063021060),(1741,31435871794169839217975337),(1742,3837161484502867968005),(1743,68726725238869),(1744,68726725271643),(1745,68726724976693),(1746,563003285440184340),(1747,4612194982366663966756),(1748,8892402627248280846502),(1749,3837377660034230853640),(1750,1071984270166999175),(1751,4021845109568224796722),(1752,4612194981816908292169),(1753,2150187984958800258232302042628102),(1755,118209446723737),(1756,118757524660360),(1758,508942496182009901),(1759,382835107062530056),(1760,508967238012370989),(1761,108307734503444),(1762,4501284810151336255514),(1763,144294678971646626545942575688952542445572),(1764,4169450606598961078320),(1765,4612194985665400447056),(1766,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251e3d783b91789 0x1ef44e383d7173d 0x134c00587430f02 0x1e4c3e985629297) (w 0x14cc3ea856292e3 0xe6428084fb1aea 0x134c27784f108b2 0x271e21a8562932f)) (q (w 0x1d2c28080610ca9 0x193c3c046559aea 0x284e2a68bda93eb 0x21d45e7852d01d1) (w 0x20bc1d789fd07a6 0x3a623f80f509a6 0x1edc21d850b07bd 0x21d45e7874b1547))) (q (q (w 0x320441783af01d2 0x3a607580f508fe 0x3032417c643084d 0xc943c24aad86c6) (w 0x2bcc42643258d7e 0x84c13981ec96ef 0x15ac5ab4b93841e 0x1cbc3214b9f8ace)) (q (w 0x203446084c7084e 0x134c27883a91516 0x20be39c882e976b 0x4c45e2c0571565) (w 0x5cc06c82d715e6 0x2f4606684d309ee 0x2ed2417c4c7105d 0x1b41e4859d17a2)))) (q (q (q (w 0x45c518850100ba 0x1b9c27785331296 0x62c2da82ed0266 0x2c845b485df1986) (w 0x2ed626985af126e 0x2ed40758d571295 0x16bc5b48b21126e 0x24de17684d30dce)) (q (w 0x265c3e6847f0f1d 0x13c422c85330ac6 0x13ba5dac4d309de 0x4f25e8c4d30b3a) (w 0x30366ba874b00c2 0x1ec4280800707bd 0x10ec3c88d75181a 0x231c65bc58518cf))) (q (q (w 0x13c422c85330dce 0x2eaa667c4d309de 0x333c65b8b8b0366 0x13bc22c85330dce) (w 0x134c27883b5075e 0x1f840ff8ab299a3 0xd84180810f020e 0x6cc1708abd10be)) (q (w 0x32dc5c58949127a 0xebc1da8cd1199e 0x13bc278853308b2 0x83a65bc4d30dce) (w 0x1842808ccf8096 0x4dc5c94061823a 0x3a43a085010eea 0x3ac07a84d300c2))))) (q (q (q (q (w 0x1b845568b8081d3 0xc7c16f8b6c99a3 0x17042dd870f0d8e 0xb7e296853509da) (w 0xa6432e868d0d49 0x624257872f1196 0x1f143f7850107a6 0x1e446ba86550e96)) (q (w 0x231c07a843b0f1e 0x3a40db82df10e6 0xbb465b80f301d6 0x161446086e709a6) (w 0x39c66888cd0afe 0x32dc07481b301e6 0x1b9c66189370316 0xd84399885899a3))) (q (q (w 0x39c0d98d538602 0x1b9c65b80f301d2 0x1c24377834e9ad3 0x10ec2e0879d0e22) (w 0x15542be84ed16f2 0x2ecc43982df1ad2 0x3a40d981b719a2 0x32dc07380f301d6)) (q (w 0x134c3738cc3126e 0xc02074c18b05da 0x39c07981b3109e 0xe7c45b84f10b8e) (w 0x62c26980e90732 0x140423f8dc681d3 0xfc4a581171462 0x1b9c1b08b2f18f6)))) (q (q (q (w 0x62c44185b505da 0x13bc22c85470a66 0x134c27883b5075e 0x3a44428cc3112a) (w 0x6c428042df8b5e 0x31ec08d8791007e 0xd8416f8b2f0b0a 0x1cdc44d8abd1092)) (q (w 0x11641d78bd1111e 0x13bc27885330a8e 0x22142da84d30dce 0x62c0748883112a) (w 0x285459841b19986 0x6cc59785470e72 0xb7e2da83610602 0x2dcc1cfc7311131))) (q (q (w 0xc040d982df111e 0x2e8c424889b06c2 0x220c0d880e701e6 0x223a074c0e90316) (w 0x1f342b141b18afe 0x714119878485bf 0x1ce63778c288b8f 0x15343c7898d0fc6)) (q (w 0x24de377870a909f 0x714108823103d9 0x2e4a4a5cb9317de 0x11ec21d4a158efa) (w 0x2c50589f5177a 0x13e408b83991aea 0x1e3c42782de9463 0x2ece352894485bf)))))) (q (q (q (q (q (w 0x1f2421384af0c72 0x24ac40e87a9098e 0x192c32689351202 0x1b42ce89d10772) (w 0x11fc02e807300ce 0x46c280813d0792 0x14cc1d4839908b2 0x134c37384ef09e2)) (q (w 0x1ce23e4ccc301d2 0x2fbc0304739866a 0x19563b886550e96 0x1db400581c500c1) (w 0x1b1a614c23513ea 0x1cac466431f863e 0x1b1a668c8c1196f 0x62c66846f38de6))) (q (q (w 0x1954614843b0aba 0xbb407a80eb1962 0x14b42bf86e709a6 0x46c661850108fe) (w 0x1b9c26980e90f92 0x1dd43b7894a9ad3 0x84a6dac7410e92 0x1bbc1a7825704a6)) (q (w 0x195a6ddcbc90e22 0x1db41ed806117de 0x1edc3ca879b0e7a 0x116c6dd40618caa) (w 0x1ab26ddc4d309da 0x1bbc1a788cb04a6 0x109c5e487110c72 0x174036880d098e)))) (q (q (q (w 0x22ec0308cd11b76 0x10ec1d5845308b6 0xf2446188c71182 0xbb465886550a02) (w 0x1b9c6ab84ed0752 0x35a42bf818b09a6 0x3ac07a80f301d2 0x46c280847f0f92)) (q (w 0x18666184d30dce 0x35a649387371275 0x35a2614c2ed1851 0x15746b4cba10822) (w 0x32c432a8c290876 0x134c3738d5705da 0x36ee2d5892a9853 0x3d407980e71851))) (q (q (w 0x1ccc4934c2981d6 0x83c5f782109b8f 0xa645c88b6e9b9f 0x1cc44314b6f8d5a) (w 0x374e1b08b889ba3 0x371c3718b6f1ba2 0x116c1c682ed1ad2 0x19543d783b908a6)) (q (w 0x13b437382ed1962 0x1ccc4954b6f89a6 0x13b45b783ab0876 0x3cc0738d571852) (w 0x32c432a850108fe 0x134c17680f501d6 0x46c030857f0dce 0x1860748cc30f92))))) (q (q (q (q (w 0x195601084011415 0x11fc010840113a1 0x14cc3e4c501027a 0x13bc278845912a6) (w 0x30a608d8b6f89a6 0x3a444a88850dce 0x62c4414d5780c2 0x21226e8c0611ad3)) (q (w 0x355c07380f31ba6 0x374407488910dc6 0x1c1c17f406180c2 0x355e6a781bb01d3) (w 0x1e6e1a8823f0f35 0x2ed221cc4390ac5 0x6ec17f864b02c2 0x13c41cc86e71a9e))) (q (q (w 0x22720b0c4d309de 0x5860b08dd18316 0x194c4578a310f91 0x231c21d47c98732) (w 0x265c5de847b032e 0x45c27c8d751416 0x11641cc85330ca6 0x265e26984ef09e2)) (q (w 0x194432782db0d8d 0x140409e8b6f0caa 0x5843e489971463 0xe6429986530dce) (w 0x134c27784f108b2 0x13bc6ab8dd082c3 0x184661816109a6 0x11ec6dd843a82c3)))) (q (q (q (w 0xff45de85290932 0x45c27c8d751416 0x194c2bb813309ee 0x194c3e48a310732) (w 0x11641cc85470a66 0x1f2626984ef09e2 0x265e45487371169 0x10ec33682990d6d)) (q (w 0x30343a487870fd6 0xbfc16d82d914de 0x6ec32585b7147a 0x14cc32989971a9e) (w 0x13bc27884590732 0x194e37387c909a6 0x319c40585df105d 0xf2423f805d00da))) (q (q (w 0x281408d8501027a 0x194c6ab88af1152 0x1f242da83af02c2 0x14cc1d4839908b2) (w 0x134c37384ef09e2 0x1e12036ccc300c2 0x1ccc44e41618e92 0x37423e4c18b0ca7)) (q (w 0x1ccc036806101ee 0x18403680f71152 0x1dd42f38b9280db 0x9cc4c6877f0906) (w 0x4f2417c20f0426 0x1b407a806702f2 0x15fc66140679986 0x1b66b4806780ce))))))) (q (q (q (q (q (q (w 0x19c518c733111d 0x8c41a8406d80da 0x1b45e88cc2981b 0x19c030888101ee) (w 0x2c1460887f880c3 0xa40a1816f0106 0x260408586e1155a 0xa645d884d119a)) (q (w 0x20e4036c72b1089 0xc8c154893e955b 0x1b1c06b87490e96 0xd4c1c843238b5e) (w 0x7b411c823104ee 0x2e4c03b82a7041a 0x1e5c3be87550b76 0x35c3d887b70d8e))) (q (q (w 0x6541918c8107be 0x116437384fb0092 0x16d42a381130052 0x1cac45a4029955a) (w 0xa41a9c8a90647 0x10d4297854f0a9a 0xed4562806109a6 0x65410f4029875e)) (q (w 0x210a5e8c0490f2f 0xebc32c8c118e5e 0xf5c41c84d309e2 0x1cac4228abd17a2) (w 0x2b14030882d1072 0xed437384fb08b2 0x134c27784f10052 0x13bc22c87968cb3)))) (q (q (q (w 0x134c27883b50092 0x2f460048aec8f2f 0x319e31984c50845 0x6142b14d4f8a46) (w 0x1cf46bac7cd1aaf 0x1840ca8cb7023e 0x1b9c27d804908b2 0xa41da8ac509a6)) (q (w 0x36ee26984ef09e2 0x28ec0ff810510d9 0xb845e883151982 0x24c43708cc19252) (w 0x1843cb83d71b76 0x1b9c27d8ac50226 0x134c27784f10052 0x33ac45947978cb2))) (q (q (w 0x12041eb88ad18ce 0x148c10f83c908f2 0x22a46ddca05113a 0xea403081950f2e) (w 0x1b9c27d804908b2 0xa41da85b5158a 0x196426984ef09e2 0x1241eb821e8f2f)) (q (w 0x2604678884c9bab 0x37661b38b2e9baf 0x376e4298bd10216 0x148c3978cf110c5) (w 0x11e42408ceb1bb6 0x6546ea8dd71b66 0x11642a3811300c2 0xebc1da85b50092))))) (q (q (q (q (w 0x2b1426986e709f6 0xea403081951b76 0x1b9c27d804908b2 0xed42da8ac509a6) (w 0x1b2c6604cf18052 0x24bc319868f0bf2 0x24a423c84811b96 0x22a447d8dd51b66)) (q (w 0x19643cb8abd19e2 0x44c03081950052 0x1241e484ef08b2 0xed456286e709f6) (w 0xa626984f1075e 0x1fea32cc72d1089 0x5140a481050106 0x1cdc5818523187e))) (q (q (w 0x330639689308f2f 0x16d456281130f2e 0x265e0308659132e 0x2cba678caf31055) (w 0x2ddc6ddc10b06c2 0x1ccc4544dcb871a 0x33c46e5cdcb1bab 0x1840148997157a)) (q (w 0x13bc2a38ac50226 0xa626984f10b6a 0x1b1c06b800b0f01 0xed401486510c9e) (w 0x1242788061032a 0x2b1426986e709f6 0x1d9c3bb894a8053 0x282a3c0c78f0f7a)))) (q (q (q (w 0x375e0ca8997823e 0x1df44a54ddb8092 0x10041e887809bbb 0x1240ca8ddb0796) (w 0x84c1548c109bb7 0x15346ed8021004e 0x1b9c27d8ac5155a 0x134c27784f108b2)) (q (w 0x2bcc4164ddb9072 0x2b14089882b1bb6 0x268e08589a29bb7 0xf140d787671bb9) (w 0x12422c8dd69bbb 0x1b1c29787809baf 0x1e066da80d71bba 0x37761e5840107a2))) (q (q (w 0x11640ca84d31bae 0xb5c18a4dd78092 0x378629786c71bbf 0x6546bac78f1ae9) (w 0x178c50a81ae9bc7 0x1f3c6ab41af841e 0x378c1eb8b930eea 0x44c26981af1bc2)) (q (w 0x1f3e10781e30092 0x24a4497862f1795 0x334250ac92711f6 0x375c01080270f9e) (w 0x1b9c27d8459158a 0x42c62b47cf89a6 0x22744618b770dc6 0x11644cb4c578012)))))) (q (q (q (q (q (w 0xcd416f49978092 0x24da16fc54d131a 0x1ce43bf4d57866a 0xf5c5c987750fbe) (w 0x9cc14f82a905be 0x840138213041e 0x37744cb473988b2 0x134c3738c570e72)) (q (w 0x1ce602484590226 0x1dfe1d883cb1ae1 0x6543e78abd0e71 0x1b9c27d84ef09e2) (w 0xa46ed8ac509a6 0xaac257473980c2 0x1d9c08f873c8f9f 0x844107802717de))) (q (q (w 0x19523efc049032a 0x34140f187df023e 0x12422c8113032a 0x2b1426986e709f6) (w 0x42c1b084108fbf 0x37541c68b771b8e 0x371e3178a7a932f 0x13c403087df0e71)) (q (w 0x1ce601484d309de 0x275a3efc2a91689 0x1cbc4a24dd78216 0x1cdc4a44ddb8fbe) (w 0x231c4ad885f14ee 0x1b1c37182d71bb6 0x20fc49588af126a 0xa439c86510c9e)))) (q (q (q (w 0xa626986e700c2 0x108c6d985df0c85 0xaa4356849908f2 0x1ca46bd88430cb6) (w 0x20cc370836b0dea 0x149c4228825105a 0x1840ca84f71056 0x1b9c27d80490792)) (q (w 0x15242cc8ac509a6 0x1ce62da85570aaa 0x377646689a31099 0x37861eb81e71319) (w 0x1b1a6f1c1931bb9 0x15546f14de58642 0x64c44e4de38aae 0xebc39c8de31bcf))) (q (q (w 0x1e0239cc4590752 0x253c1d883cb0802 0x1e06024845909a6 0x10946d9805d1305) (w 0x1ab4353849908f2 0x35ec421865b0552 0xdac41986f50e52 0x2114412882d0dc6)) (q (w 0x13dc415883b0a4e 0x1241e484590752 0x155c2aa85490b32 0x2b1426984fb0f02) (w 0x2272293c6e7032a 0x44c62b47819bba 0x24146e389409307 0x64c4c14d7b9272))))) (q (q (q (q (w 0x2b1403087390a4e 0x1cb443245278aae 0x1cb445a47399b76 0x2ddc170895a9307) (w 0x44c39c86e3071a 0x155c2aa8ac50a8e 0x18429386591306 0x268c42f45278aaa)) (q (w 0x149c41f88af1292 0x13c401485550aae 0xa603084d309de 0x20b2293cb5f1589) (w 0x1ce432c49839bba 0x7fc2fe47399306 0x241c0831296bf 0x153c2af8d7096ef))) (q (q (w 0x8c1094dc781f2 0x8c5d64ddd803a 0xb844208315003a 0x44c65b8561175b) (w 0xc526f1c8c1158a 0x304441c4de985c2 0xf2c474840c9bd7 0x2b140898bac91d3)) (q (w 0x193c3634bad82be 0x18cc5e54ded8ca2 0x37c60898de89bdf 0x2e8443284111b75) (w 0x11e424086a49743 0x37ce14b87829b77 0x37d60da833d05fd 0x37de0da825305fd)))) (q (q (q (w 0x84a6fcc2550425 0xebc6da441f883e 0x18e42114db5804a 0x19b26fdc523098a) (w 0x6ec1ba82ff04b6 0x10041e88b929bfb 0x260e4c1889c9bff 0x1e0c6f087771725)) (q (w 0x253c4e84e01841e 0x2e844224e0392a2 0x9e43544ba1916a 0x2be2354c2990422) (w 0xe42702c62d0d1e 0x1e0c5ee8e0786f6 0x14bc36382d905de 0x282c1e8877f0356))) (q (q (w 0x6e40dd87430e92 0x12422c819509a6 0x37fc3a782129c13 0x1d243ba8bdd031e) (w 0x382e02481950e82 0x382c010838f0425 0x382417d82ff05b2 0x1aa45d84e099bea)) (q (w 0x1b1c33782d90f06 0xffc0d5852f0a9a 0x282c3f583d10efe 0x1d2c3a187490caa) (w 0x134c0dc81bb036a 0x1122354c459032a 0xa642a7820d1bc2 0x1c1c336878306a2)))))))) (q (q (q (q (q (q (q (w 0x37fc505837514de 0x1d043f587990eea 0x13c422c874b0e86 0x1b9c27d804909de) (w 0x1b0c17f8ac509a6 0xd42706c2fb05b2 0x38043ca854f0a9a 0x84c6fb82730e8e)) (q (w 0xb647068021041e 0x382435482fb05fe 0x13bc2788459032a 0x134c37384fb0092) (w 0xf2c1dc46a9958a 0x1f343e9878f0f56 0x6aa3cac4590ac6 0x1eae1e583d10f72))) (q (q (w 0x27443d283d70789 0x1c1436387ab0772 0x1bca3cac4590f2a 0x1bce1e587ab0f72) (w 0x1aa6562811f0d51 0xb5c6348ddb118d 0x44c354892b1bda 0x134c3738029158a)) (q (w 0x63c3a746a980c2 0x1d245ee82110f9b 0xde41934ddb832a 0x361c0d585e31bb6) (w 0x134c29785310d8e 0x3f40ca80ef0e92 0x382617a82f30376 0x376e0ca89c91bb5)))) (q (q (q (w 0x1b1c199852f0fb5 0x10cc21c4e0d85ee 0x269600489a48873 0x383e15182990f05) (w 0x1ef2708c45f0cdd 0xc62709c55d0a9a 0xa846f94e15934a 0x37ce39988c68543)) (q (w 0x9746ed4e179256 0x1d2416c82f117ba 0x1ccc4614e19832a 0x377c17b4e1b924e) (w 0x8340f18ac50226 0x9cc3a7820e9bbf 0x6543a187830542 0xdbe19c836e9c3b))) (q (q (w 0x8e41908b8d03d9 0x387e3a78b92971b 0x38861bc837b0f05 0x36d61e884011b69) (w 0x22726f1cde31139 0xcec3874e239bd2 0x2604633433b8dde 0x20b446588bb118a)) (q (w 0x353c4564e259182 0xea445488b3140a 0xea47128cf115e6 0x1154104840c9a9f) (w 0x382471085630722 0x1f5407d81b505ea 0x389e2758195000a 0x8341c8837b03d9))))) (q (q (q (q (w 0x38a616c82f117ba 0x142698e271c1a 0x10e46c383d1032a 0x3ec0ca80050faa) (w 0x1a2c01d83269c1b 0x2f740b88c811c4f 0xe442178205052a 0xbd47048e210ac6)) (q (w 0x1d243a181b505e6 0x10e43fa80cf01fa 0x1240ca80050faa 0x10bc4e34e0981f6) (w 0x6543e68212938f 0x38841998dc48f9b 0x14c43e6829f17ba 0x6543a487430a5e))) (q (q (w 0xccc5ee82209c57 0x117c70c82f7067a 0x1d24715856308c2 0x6544e38c810872) (w 0x38247108c5c8443 0x383411081b505ea 0x1d0c07d86e70872 0x1dd400287d50e92)) (q (w 0x33c02480fd0e82 0x24dc5ee4439832a 0x2dac710866b0722 0x38a417b4e098dfe) (w 0xf5c6758e09036a 0x2dac21d84790902 0x1bfc1a08a130aba 0x1fac3a487430872)))) (q (q (q (w 0x3f43a08775000a 0x10e60ca80cf0092 0x1e0c2018d4b1469 0xcf419982210cda) (w 0x23645d78b930682 0x6ec5e788d510fe 0x1d0c07d84eb0872 0x1dd400287eb0faa)) (q (w 0x33c02480fd0e82 0x2f741c84221832a 0x1b1c3bf8e210de2 0x6d417982f51bda) (w 0x134c6c383ab1bfe 0x1d043ba87490e86 0x5c4713443981fa 0xe4411c82050552))) (q (q (w 0xbcc17a8e211bb6 0x6540678743036a 0x376e1998e0a946b 0x320451a8e1905ee) (w 0x10bc219845b08ba 0x33c07e84391416 0x1240ca80050fea 0xb645ee87cc8867)) (q (w 0x27f45c58ddb05ee 0x88427684330376 0x3f43a486e709a6 0x8860ca80cf0092) (w 0x1034219c0710351 0x1f54297856308aa 0x1f362198b928873 0x384c21c86c705e6)))))) (q (q (q (q (q (w 0x13ec1e583d11b0e 0x1d0c3b1800509a6 0x65407e87410eea 0x10e627580fb1c2e) (w 0x1d3c057817704f9 0x6a2057c1950422 0x376e0578a358542 0x6543a187630f06)) (q (w 0x38240bb83269c13 0x14c436385e30bc2 0x271c64085630a5e 0x376a298c1950092) (w 0x27243c186c70bc2 0x1243a187630fb6 0x5c41934ddb832a 0x6a40ba80be9c13))) (q (q (w 0x17a40bac207017f 0x1d0c3b18e090d76 0x5dc0ca80491902 0x382e11c86ad0d16) (w 0x17a434582ab0351 0x5dc704468b8472 0x382c102868b0d76 0x117c22a868b9bb6)) (q (w 0xbd4298843108c2 0x1d8c3fa81b505e6 0x1f544e38c810e86 0x14c606781950092) (w 0x6544e48e1d0419 0x1aac334825c9bb7 0x1d3c2f280bb016e 0x28d40ca8213041a)))) (q (q (q (w 0x1d8c16c82f11bb6 0x6546408e170e86 0x1d3c05c820c816f 0x2ee36381af0bc6) (w 0x32042b1852f016e 0x97205bc195138e 0xb641788ddb146a 0x385c0ca87430ec6)) (q (w 0x1b1c2f1820c84bb 0x19a61a887db04a6 0x19a405dc3210175 0x118422f825d05ee) (w 0x320429880b70862 0x1e643f587d5138e 0x65402480cf0e86 0x5d405740b79c2e))) (q (q (w 0x28d40ca87430ec6 0x27c36386ef0f06 0x1d8c3ab81b505e6 0x2be0ca80cf0e86) (w 0x78c50a872f1af5 0xf24150820d0892 0x2e4c3a78e170e86 0x13ec02487410eea)) (q (w 0x65456284d30dce 0xf5c0d580af06de 0x157470984790902 0x1d0c0028439016e) (w 0x65406780fd0e92 0x13ec1108e170092 0x3ec56284d30dce 0x1bc451a80be815f))))) (q (q (q (q (w 0x6d4179809f0d8e 0x361c1d58dff0efe 0x3ec269840107fe 0x1dd43a187630eae) (w 0x33c02480fd0e82 0x1c44345409f832a 0x1fd40da82f305ea 0x12464087430ec6)) (q (w 0x19a205bc0cf032a 0x1d0c3cc8ddb0692 0x97417b80bb032a 0x116c22e8c81016e) (w 0x282c217843108a6 0x1405784ed013e 0x654067804901fa 0x1b9c27d82211c2e))) (q (q (w 0x27e07d8ac509a6 0x6ec3b183d10f99 0x320438389c6815f 0x13ac46a887f11b2) (w 0x143ea80fd01f6 0x377c60681ec816f 0x2e4c3a782a1041a 0x385c05781bb0f32)) (q (w 0x1d0c3a087750442 0x12404f80fb01fa 0x1aa456280cf09f6 0x134c3738061032a) (w 0x96c12a8dde8177 0x2bc0dd88271bb6 0x1d043ba82211c2e 0x27c07d80fd0e86)))) (q (q (q (w 0x2b1406784fb0092 0x1b9c03081950d52 0x1c0c36340bf89a6 0xa842db8ddf05e2) (w 0x2e4c05d874f1662 0x2dc27681bb017e 0x1dd41108e17015e 0x3ec07e87430e82)) (q (w 0x33c27d8049013e 0x1840ca86a9158a 0x1d3a05bc4d30dce 0x2e344f2820f0172) (w 0x2bc05b82d905ee 0x1dd4110809f0376 0x3ec07e87430e82 0x1aa40678061032a))) (q (q (w 0x134c37384fb0092 0x11543e5409f958a 0x10345c982a70552 0x210400e80231bba) (w 0x13b45d688af1b8e 0x134c1e583d11b6a 0x61442040af832a 0x2e629189b6816f)) (q (w 0x22a441588a31016 0x377427682a7175a 0x18405780b7004a 0x1aa4067811301ce) (w 0x134c37384fb0092 0x13b2057c09f158a 0x134c1e58db51b8e 0x2ee35282b0816f))))))) (q (q (q (q (q (q (w 0x1d3a05fc15f1081 0x178c0bac2110306 0x1c4464087db0d8e 0x96421784310f0a) (w 0x714505823304ae 0x6543a4876f0e96 0x27240ba42218092 0x5d60ca84351902)) (q (w 0x11e41eb86ad1a9d 0x1bc436342558792 0x10ec192817504bb 0x16ec1d985c104aa) (w 0x44c11085b5036e 0x2c4fa87490e96 0x5d626981950092 0x388c57981411055))) (q (q (w 0x84c106805d03c6 0x1e0a0bac11302ea 0x10ec5cc832504ba 0x1d243a1874b1902) (w 0x353a110c00b13ea 0x11e424083d70d4a 0x16ec1d985c10442 0x134c1288bef0b6a)) (q (w 0x6543a4876f0792 0x1f6c0d786c684ab 0x38741508b910e9e 0x1d243a1874b0f0a) (w 0x6be0ca800b13ea 0xac46e785e50d49 0x1dbc3a1878d0e9e 0x8e40c181950e92)))) (q (q (q (w 0x116c64081af0466 0x282c217843108a6 0x24fc6a741af832a 0x1d2c70e8e0f10de) (w 0xecc2da81950e86 0x2e4c155874e84bb 0x1d043ba8d4f0563 0x16bc1104325832a)) (q (w 0x974119832507ae 0x9540d785b50766 0x2dc05f84ed02ea 0x654420800b13ea) (w 0xf24067811301ce 0x134c37384fb0092 0x1df40f640b7958a 0x2fe1e583d10876))) (q (q (w 0x33c44cb85b51b95 0x9427685471bc6 0x1aa403080b701f2 0x27c56284d30226) (w 0x1164505409f815e 0x1f6a057c4ef09e2 0x1c4205bc52f0642 0x1bb40ad417588b6)) (q (w 0x56e2b084d31426 0x6be6f685a3118d 0x886463872d1291 0xbe212accab09d9) (w 0x1dfc16d86f31bca 0x1427884d30f56 0x134c2a4855310fa 0x64c0d782550796))))) (q (q (q (q (w 0x13ec0248113032a 0x6be2698ac50dce 0x13ec0d7855504a9 0x36720d7c4d30dce) (w 0x6aa12aca0b0caa 0xc846f686c71c06 0x1eb40da879d06a2 0xee417c82fb0f5e)) (q (w 0xc6212ec00305b6 0x9cc70088c7070a 0x83c16b82d903c6 0x9540dc8df705f6) (w 0x64c12e8a0b0caa 0x27c4089819509d6 0x134c37384fb0092 0x154c2a481af158a))) (q (q (w 0xbcc11c87c284ab 0x1d3c108821303da 0x1d043ba800b0322 0x25440d58195019e) (w 0x13ec02480cf0e92 0x387a005c1950dce 0x1d0c16c82f30542 0x7b60ca87410eea)) (q (w 0x8e470881910175 0x7b436387db0466 0x6ac3a1878d0fd6 0x2c0ca80cf0e92) (w 0x21f44a884790902 0x3f400281930442 0x6542a4825509e2 0x134c37384fb0092)))) (q (q (q (w 0x1682005c1af158a 0x33c07e8a0b08a6 0x65400584ef09da 0x134c37384fb0092) (w 0x18404f81af158a 0x11e422989468017 0x2de42d080fd000a 0x2c2aa84ef09da)) (q (w 0x2b1427d8049035e 0x1840ca84d30dce 0x1ca4459400b813e 0xaa40f18df1116a) (w 0x740118213041e 0x15540308ac51082 0x2c014809f0aae 0x260c3968ba08177))) (q (q (w 0xa40738061035f 0x15542a380bb0016 0x210205dc09f0aae 0x13b401281ed830e) (w 0x27c030825589a6 0x2e05d800b0052 0x13b427d8025103d 0x65426986e7158a)) (q (w 0x34246a58dfc8177 0x38743db87eb13ca 0x1d2c3a48ddb0f0e 0xebc12d82db05b2) (w 0xbfc2a98555076a 0x13bc278837505f6 0x9760dd8b8b032a 0x96c33682b10d55)))))) (q (q (q (q (q (w 0x236423c84810796 0x13ac43e88d510fe 0x1dd400287eb0aa6 0x3f407781950e82) (w 0x13ec562804904ba 0x6ec5c584d30dce 0x84c49f8b9284b7 0xa840c8874e8543)) (q (w 0x1243a087750376 0x3bc0ca8005032a 0x2b14024825d01fa 0xecc4fe86e709f6) (w 0x18404f825b09da 0x209a150c00b09a6 0x12b4684874f083e 0x96c4fe82a10b42))) (q (q (w 0x1edc07780fd0376 0x2c12e80050fd6 0x1240308195013e 0x2b1426986e709f6) (w 0x10ec19c8a1284b7 0x199c23c8d091bb6 0x199459889fd0b42 0x3bc3db825b0aaa)) (q (w 0x12412e80fd000a 0x6ec5628b8b09f6 0x1840ca84d30dce 0x2e1a12dc00b013e) (w 0x97613980490ee6 0x16bc12e82a9035d 0x22c45908b83041e 0x155c420801d0046)))) (q (q (q (w 0x27c03085470aa6 0x96c01480e70016 0x134c37384fb158a 0x13b41da81ec835f) (w 0x2c04f8061035e 0x6be269825b0052 0x16841da815b1ae5 0x19945bc84ed0176)) (q (w 0x13ec02481af0aaa 0x134c3738ac5019e 0x2c04f8061032a 0x24ba005c25b0052) (w 0x2532014c72b0e52 0x15fc01489310e5e 0x56e20583b8813f 0x1dfa0d7c57f0051))) (q (q (w 0x14040f6c3ab07a6 0x3bc269858302f2 0x1404090800484b7 0x134c1d581ed0876) (w 0x27c005425d81de 0x14040228cce813f 0x10ec00282a18242 0xac626985850b06)) (q (w 0x1ccc46543218766 0x5fc1c84325925e 0x166c4b8833f06a3 0x37d422c88670d5a) (w 0x1f7c27784f10a66 0x1ab220fc2a90d6e 0x1126229843988b6 0x3f435b825b13a2))))) (q (q (q (q (w 0x117c6e4445d8b06 0x1174276846192e2 0x3ec35b84d30b06 0x14c601985ce8a5f) (w 0x14b423045538bb6 0x65429744618d6e 0x10e421d459b8552 0x116c43344399682)) (q (w 0xa840da859f0d5a 0x1adc3ef8439000a 0x1b9c269841f0552 0x1674276459f8af2) (w 0x107c2cd84d30b3e 0x65426986e70fbe 0x27e04f800b00c2 0x24c220fc1210a01))) (q (q (w 0x1676466859b8e66 0x167e396872b1181 0x17410845a38b3a 0x2c2bf85a28b9f) (w 0x194205409f813e 0x6d41a382fe8bcb 0x19a616d874a868f 0xdd417d83b50f7e)) (q (w 0x16140dd84ef09e2 0xc82336c19509a6 0xa840ca866d1716 0xc8637384d30376) (w 0x2ebc2968d910ac5 0x1d0c3ea832109da 0x3ec07e80ef000a 0x6ec5c582a10cda)))) (q (q (q (w 0x65426986e7013e 0x19aa04fc00b00c2 0xa543f1843b0d6e 0x37d4475873d0e96) (w 0xbe416d82ff0372 0x1945ee8bec8643 0x1a2e4e887b9131a 0x8443f182950e8d)) (q (w 0x33ac02080470cd6 0x11fc23d84830a02 0xb6438583210d16 0xbe45b581b90d7e) (w 0x1b9c1a08df505fe 0x161421d43218dfe 0xb6c3a58e170d17 0x81c13e46a9832a))) (q (q (w 0x161410f427d8412 0x37b417c87950a02 0x155457b86e70d52 0x14cc277855d0642) (w 0x87e269819509e2 0x84414c82970965 0x1943e381e50816 0x27443c8898d07a6)) (q (w 0xb6470b85850967 0x1b9c15081b5032a 0xee43d681aa8d53 0x104023840b0bda) (w 0x1b1c280847b0906 0xce438287950966 0x6d43548ded05f2 0x2bdc373821f0542))))))))) (q (q (q (q (q (q (q (q (w 0x13bc2ae83210aaa 0x134c0ca84f10a66 0x385c700882e843f 0x1b0c16c834904e6) (w 0xbec17f820f0426 0x87c00081b90042 0x14cc2aa855d0642 0x65437384ef09e2)) (q (w 0x116c158421f89a6 0x1afc275870f0c96 0xc860ca82f305e2 0x12ce2ae81950561) (w 0xbc419084ed16d6 0x134c37f86e705e6 0x65412d4321843e 0x36a2354c4d31bda))) (q (q (w 0x1c4235bc5b30d1e 0xf7c68a46f185ea 0xbdc19c83491bb6 0x10bc22d86e70de2) (w 0x1ebc3db86a90772 0x3bc07e8195000a 0x1b9c26983211bda 0x2742217c21f09d6)) (q (w 0x1c42354c0fd04b6 0x1b1c3778e0f0cd6 0x1eb43d483c50fd2 0x8442f683b90f4a) (w 0x140402080470816 0x1aa423f847b0906 0x13ac6f680fd032a 0x134c15082f5036a)))) (q (q (q (w 0xa8417a8a1302ea 0x134c19084eb085e 0x2c04f821f0dce 0x1434543c580c2) (w 0x194204442f832a 0xaa4427468b87a6 0x1bce1a8855d052a 0x1b1c33581ad0fcd)) (q (w 0x6542c286f28e9f 0x1d5e37384d31bda 0x1bbc4c682970351 0xf6c10881ad0d8e) (w 0x48428080450096 0x37b40ca843b0eca 0x134c6f681951c26 0x157429685550dce))) (q (q (w 0xbd421787570b0a 0x14b42ae84b3036a 0xc846f683c509da 0x2c03086e7043e) (w 0x6b6269809f15ee 0x2e2c15082b10cd9 0x1b9c0d681bb10e6 0x2c030819509a6)) (q (w 0x1614709409f813e 0x2b0c200894a835b 0x1d2c06b821f8a02 0x22e418a40d78772) (w 0x22ca14bcab3105a 0x61414b42b19bf6 0x6543c987d30ac6 0x842bf820f03c6))))) (q (q (q (q (w 0x1e9406b801b004e 0x1e3c21d876f0ef6 0xb5c0ca86e70f72 0x13bc27884590a66) (w 0x171a190c58509a6 0x11ec2f243c58ede 0x1eb43dc83b908fe 0x1c00082a1078a)) (q (w 0x13c429984590642 0x65426986e709de 0x23045d588a88643 0x49c43643c59262) (w 0x12ce39688c08803 0x18419045c79262 0x882190c09f0016 0x252439489450fbe))) (q (q (w 0x362190c3210443 0x35d20a6c14d023e 0x1840ca858508b2 0x14cc37383211bda) (w 0x134c27784f10016 0x107e1e9841e8bcb 0x1dba336c00113a2 0x373c1dc87578f5a)) (q (w 0x140402080470816 0x1d8e000847f08f6 0x1946e780470a01 0x1ee44e8876f07a6) (w 0x22d23b1c0010ec6 0x78c14b859f05c2 0x6c0138021041e 0x25c40ca814d0e96)))) (q (q (q (w 0x11643b185e50876 0x37b4278853309de 0x654005809f0642 0x161437384d300c2) (w 0x536005857f0016 0x2fbc28083db0cad 0x371c150868b0242 0x1dbc3d880ed01f2)) (q (w 0x134c3dc879112e2 0x157c230429789d6 0xa43ef82a9052e 0x1b9c0ca852d0b0a) (w 0xc8609387fa852f 0x2b7451d8aed0246 0x211449d86e305c2 0x22a22f2c009116a))) (q (q (w 0x1d8c6b847738e56 0x87a3bac5830b0a 0x2744067876f0ef6 0x943ba8b070ec6) (w 0x179210fc5830b0a 0x87a3bfc0e70052 0x1dfc3ef82a90892 0xa5c27681950dce)) (q (w 0x167c26980e70bca 0xa8214bc0e70bca 0x34c0b085d10366 0x65411e8ded126a) (w 0x1b442e9444981ce 0x1e160768dc68eff 0x27c0058061052d 0x1cb444e414d829a)))))) (q (q (q (q (q (w 0x2c2bf814c852f 0x1e4e35b8944829b 0x24f23ccc62d0ba5 0x1ab23c9c9350f26) (w 0x16cc3cc47a58552 0xe0600483808f33 0x1f02126c0090499 0x241ae47ab8012)) (q (w 0x1efe0048a2886bb 0x289a3e0c0091395 0x241ab47c38012 0xa06004828086af) (w 0x26623e5c0091399 0x2458c47cd8012 0x4600480108fa7 0x523eac009167d))) (q (q (w 0x2400b40158012 0x1f6e00488f4802f 0xaca3f3c00917a5 0x246ad42b38012) (w 0x1fd600489768fd3 0x360a40fc0091b2d 0x240f9482f8012 0x210600489e883e7)) (q (w 0x532004c0091b29 0x2522427c2030dfe 0x1db40e2486f96f2 0x1cc4459487f8eba) (w 0x80c2bf800a9163 0x1006091840091ab 0x373a224c449115d 0x11e28080470082)))) (q (q (q (w 0x11a0aec15d0e21 0x1d743c7876d08fe 0x407f84490eb2 0x22e2023c195000e) (w 0x21341708c571922 0xa64356475d905a 0x22a247ac6a50d1a 0x1b8c4eb493f8e5e)) (q (w 0x24d4387894785ae 0x192c32888af1bda 0x15844ad885e8e1f 0x3fa4bbc2d70dc6) (w 0x27443b08ac3019e 0x1d8601281950876 0x8323aec75d1185 0x22e418949978526))) (q (q (w 0xb843718d1f14da 0x24ba4ccc82d1186 0x271e39989b78e62 0x1dac3a181c50541) (w 0x134c4968b911c1e 0x19c0ca809f0dce 0x271c4cc492d8406 0x266449f88b29333)) (q (w 0x87c22d833b125a 0x19c0ca809f0dce 0x39c42782030016 0x3e4076815911aa) (w 0xcee269856109da 0x1b8c3998dd310b1 0x22a2496ce1b0eba 0xcec496893f8ca6))))) (q (q (q (q (w 0x39c101809f00ce 0x44c561433b91aa 0x24b60a581411302 0x24d446389770e1d) (w 0xcec41f88af1bda 0x27c03386e709a6 0x80c0a680e70406 0x134c53b875c8677)) (q (w 0x27c44e833b00ce 0x1c3e42788cd0406 0xb8455e895b10b1 0x20e449388a90dc6) (w 0x1c3c101809f00ce 0x1c3c399833b1846 0x1c3e00888868677 0xcee101833b0299))) (q (q (w 0x13b4388845b043d 0x3e42b083450892 0x27c00586e709a6 0xcec1018067032a) (w 0x87c19881748893 0x216c17086e3060a 0x363a0bac0e7032a 0x249a3aec1950242)) (q (w 0x63c03b495b8822 0x1da43be87551296 0x1d561ef87b10f6e 0x1c150887f01fd) (w 0x2a742e687ec8ed3 0x256c20888fd0a46 0x5d607381751bd6 0x22a441582b11155)))) (q (q (q (w 0x177c3d2817515fe 0x1da45ea8755019a 0xd0c3ae85010792 0xeac22d87110662) (w 0x2c373821f08a6 0x23540338195013e 0x13b401283a90892 0x161426982030676)) (q (w 0x620bac2030016 0x1b8c68f8a6d135a 0xd4210fc85b05c2 0x6aa158c6f3053e) (w 0x714363820d0bc6 0xcd41a1870517ba 0x384c3dc876b0562 0x363c069850108fe))) (q (q (w 0x27c37384d317aa 0x14b419d8067032a 0x6ae2ae82030016 0xa7c154858505bd) (w 0x6ac6ee81c5852a 0x5d4296855d008e 0x27c00586e709a6 0xcec1018067032a)) (q (w 0x2daa023c44911aa 0x22bc6f68935128e 0x27c37384d3008e 0x11e0738203109e) (w 0x1ea406b87950a01 0x10ec3b7877b023e 0x161458387750f7a 0x35e37381950ec6))))))) (q (q (q (q (q (q (w 0x27c06b85850561 0x14cc2788067032a 0x157455e8c230016 0xcec269804709de) (w 0x71410940d78406 0x2af461180270042 0x11c277855d09e2 0x19c0ca800b0676)) (q (w 0x35e06b84d30406 0x217c16b86e31bad 0x22bc6f6893516d6 0x1b9c26980d7107e) (w 0x2af4427809f00ce 0x80c0a68203008e 0x8440208500808f 0x2cc4547871081af))) (q (q (w 0x584363414d8cba 0x36842e085b70542 0x17040ae41758a6a 0x1b9c3de87430542) (w 0x65404f81750b0a 0x3b4101800b00ce 0x13b4023887301f2 0x5d63738b7d09a6)) (q (w 0xd3a0d5c9b71181 0x2e6410641c594de 0xb7e6f0898d0563 0x36ca158cde10561) (w 0x363c280847f05be 0x1bbc2e086670542 0x2c509870d0e22 0x80c0338195013e)))) (q (q (q (w 0x13b41da89fd10e6 0xb7e02384d30dce 0x16bc36386ef0389 0x3fc00380d31b66) (w 0x1d743ad879d0a02 0xcee0ca87bd0876 0xa8436380d317a9 0x14d46d085c10b6e)) (q (w 0x161419d4351832a 0x27c03382df06a2 0x21cc0ba82030016 0x1b9c27683b513fa) (w 0x134c277804709a6 0x2e4c2198db282eb 0x34c36385b90b5e 0x1d9428080ff000e))) (q (q (w 0x10ec3ae875b0eee 0x1c0429681950f7a 0x2c1c3bd433b8b0a 0x8c59085af1726) (w 0x2f0419d8001003a 0x2c0ca86e709a6 0x11c2aa85610aba 0x13ac1018067013e)) (q (w 0x2f4108433b82ea 0x2e340d48ad500e2 0x1df43ce8765069e 0x140423f8aa31b66) (w 0x1b9c2698007019e 0x1574005852d032a 0x6dc2e185af0d86 0x158427587070b92))))) (q (q (q (q (w 0x19c04f81750aaa 0x1e3a05ec0470406 0x2f407f87590b0a 0x65419d87071706) (w 0x15842ae800b0a5a 0x80c033809f008e 0x100c35640bd82ea 0x16bc5c941a98422)) (q (w 0x400e80231642 0xac43c3433b81fe 0x1c0433386c705ba 0x362158c5af0b8a) (w 0x1c2c35f80d982e6 0x7162d78239038a 0x2634377831f126d 0xac40db85c1038a))) (q (q (w 0x1e742808db30b5e 0x65421d87b9023e 0x2db20e2c0070a5a 0x16140e242dd8e8e) (w 0xebc2ae800b0dce 0x158426980bd09e2 0x80c033809f02ea 0x1cc471241c5808e)) (q (w 0xc7e1d783a9064a 0x195c18f87cf11e9 0x4842e085010792 0x1fcc3e28b690542) (w 0x1ee43c787b30e86 0x65437384d30f7a 0xebc1da820300ce 0x14b40e28585008e)))) (q (q (q (w 0x2f4278855d0016 0x80c0ba855509a6 0xc040d98b8a817b 0x2de20bac10b06c2) (w 0x231c0ba885f0ac2 0x19c05e883f115e 0x2f60238203013e 0x79c10881a700ed)) (q (w 0x3fc4308789000e 0x1d4c3ad8bdd0686 0x27f45ca83b505be 0x308c6c8843b0f72) (w 0x15f42bc855519f6 0x65404f800b09a6 0x80c023887300ce 0x63c03b821082eb))) (q (q (w 0x1ef43dc875317ba 0x11fc03bcdb31bc2 0x65400380cf0a02 0x11fc0f280d6838b) (w 0x1d7c3c7874717ba 0x65407f8bd50eb2 0xed41a18351038a 0x27f42768b9505be)) (q (w 0x19c37384d312ca 0x11c439809f0016 0x2b7c40f40d78406 0x1b241b387bf038b) (w 0xb8408583070602 0x79641c88a910b2 0x17046ab819500ed 0x14046d982b1036e)))))) (q (q (q (q (q (w 0x14b40ca87b9023e 0x1b9c2698585000e 0x80c439800b00ce 0xebc1da80bd01ae) (w 0x355c5ee4077808e 0xa8428085c10cae 0x1ecc3a1812116d2 0x161437387bd0f72)) (q (w 0x134c1da83af00ee 0x11c4398067032a 0x2c05e80d70a5a 0x16e42e140778406) (w 0x2fa158c5af0562 0x2fe106839104ee 0x2fc5ee817f064d 0x1ee42e487010e0e))) (q (q (w 0x2fe296847f1b66 0x81c13e81a90d11 0x23a45e686a68353 0x63c0be81a90422) (w 0xcd44c68bdd06f6 0x2fc0db85b91782 0x1ee43f982b11b66 0x34c068850108fe)) (q (w 0x14b43738007019e 0x1d6c3bb833a817f 0x13c405f81ad01a3 0x65404f84d300ee) (w 0x5d4023887300ce 0x80c00580bd01ae 0x83413b878280ef 0xa8470e87431206)))) (q (q (q (w 0x3b407c85c10cce 0x2af44fe84ed0e22 0x1dc2b0834516fa 0x19c0ca86e709a6) (w 0x1de10180bd008e 0x15841988aa710bd 0x2e2c5bc8b6b0366 0x19c03b883f115e)) (q (w 0x1bfc0238203013e 0x16745d1829680ef 0x39c076857f1306 0x19c04f84d309de) (w 0x2f603b82030016 0x233205fc7330789 0x6cc05f889d1652 0x160c3de87430542))) (q (q (w 0x1b9c2bf81950b0a 0xed41d980bd017f 0x80c033809f0016 0x13bc0738077008e) (w 0x2f626984ed09a6 0x30fa06bc2971169 0x48c58187fb0a46 0x19643cb8737024e)) (q (w 0x3b407c80be82eb 0x5d42af84f101ce 0x171c06b8cd10e72 0x2f42bf854709a6) (w 0x27c02385b500ee 0x2f610180670016 0x19f205fc78509e1 0x1ca438c84731afe))))) (q (q (q (q (w 0x2a743fd40d782de 0x148c0688865019a 0xaa44a640d1908a 0x14041e4865718ce) (w 0x5d65b481211286 0x1ecc06880ed0e96 0x148c3de843b188e 0x241c2c2858305c2)) (q (w 0x1b9c45a88451262 0x19c0ca809f0016 0x39c4fe88d500ee 0xecc1da83a909de) (w 0x134c10180bd09da 0x2b7c3e540d1808e 0x1bd451d8305103e 0x15dc37082e102fb))) (q (q (w 0x80c27780e70016 0x3443b980d109a6 0x34610188d5013e 0x2a740a281230ff5) (w 0x57c43241a98a46 0x241c2918c470352 0x39c46a80771262 0x1cbc32f894c8353)) (q (w 0x2ebc43a840d0412 0x6a4345878512e2 0x11c033819509d6 0x235403b89310a5a) (w 0x6a6101800b0b0a 0x109421485df14f1 0x140404783c91b66 0x1d0c066811f0ff6)))) (q (q (q (w 0x5d20d6c5230f7a 0x7fc53c41758dce 0x2a346018de9084a 0x6b400681270106) (w 0x1ef429187b302ea 0xed41d783b31606 0xb840d484f10752 0x1b9c26989310b0a)) (q (w 0x2f402385b5032a 0x23540688aad0a5a 0x80c033800b00ee 0x11e0c288588017) (w 0x2f4005872b1346 0x19c03b88d5155a 0x1dc04f83530406 0x35a005c20311aa))) (q (q (w 0x19e1b586f50dc2 0x4400b80151001 0x1dc110800a813f 0x2c03088288017) (w 0xecc490843a80c3 0x13bc2768b7f01d6 0x1de37384d3186a 0x108a05ec2e11a99)) (q (w 0xf6c3a140d18c6e 0x1ef428080f901da 0x1b9c269887309de 0x3e6399883881af) (w 0x1dc4944175905a 0x1840ba8733017a 0x6a631a8bca80ef 0x1cbc46541ad83ee)))))))) (q (q (q (q (q (w 0x2c1c12b840e840f 0x3d44398b310e22 0x2304103865d12ca 0x5d403b88b7119a) (w 0x16142bf82ed0016 0x320c41640778b06 0x134c07c8221913a 0xa8607b8dd484fb)) (q (w 0x8842bf827d09de 0x101a03bc4d300ee 0x22ea13ec47f08f6 0x2c51842b193fa) (w 0x39c0a689c685bf 0x2cc218fc9650b36 0x13bc4e3865d0de2 0x15fc39984d31152))) (q (q (w 0x29a44fe89068677 0xcec277893101ce 0x15fc18f82df09a6 0xf24535431f80ee) (w 0x148c04c8aab028e 0x29a426982b08677 0x2304005888301ce 0x1dc2bf831f09de)) (q (w 0x336442c407789a6 0x20e407982b1924e 0x1bbc16e431f81ce 0x184399831e85bb) (w 0x1f0a18fc57f00ee 0xc7c277434f83de 0x15fc07c431f89a6 0x5c00a870e81f3)))) (q (q (q (w 0x15fc15080f886a3 0x3e626984ef063e 0x2342150c57f05bd 0xcc427682df8752) (w 0x73c3718cbf159e 0x134c2bf89271262 0x13b218fc0e70e66 0x24bc534890504b6)) (q (w 0x1b9c26988b30afe 0x1cc40738133032a 0x1dc07c82a1063e 0x22841498d4286a7) (w 0x134c276825d08ba 0x160c2c280fd0dce 0x241c12e84ec878b 0x160c1e2893114d2))) (q (q (w 0x65437384d30b0a 0xd4c2bf8dd50266 0xa840738077063e 0xcc446840f981f2) (w 0x3e44b2425d959e 0x1b8c12e830081f3 0xa8607388f084bb 0x134c110800b1106)) (q (w 0x13bc03b80f91186 0x73c12e431f89a6 0x29a412d88ba84bb 0x97444e88c1116e) (w 0x1b9c26984ed0752 0x220c46688c301ce 0x1dc07c857f0016 0x1de26984ef063e))))) (q (w 0x3e600880170fc9 0x1da12ecb4b1099 0xf203bc57f0b3e 0xd04388431f8142) (w 0xf1635f82f686a7 0x103e4228a071055 0x534208c72f1131 0x867)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,69823915614877930778443909),(5,57180443811881),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(20,16979460192),(24,972895727280898183),(29,4538430527368699109414),(35,123155772080193),(42,1035941177416278159),(48,756688307261988949),(51,9335079442970500636820),(54,123705259687960),(59,32040371570447552690692160),(79,1035947774888738918),(87,2028451434957481487536541967368196),(90,968384432145899670),(91,1837536825943236669),(92,8301940140817106763921),(93,232760535889618931535023636501),(94,127006546501801),(95,2150165700527083429826656962060294),(96,3837251556495415607321),(104,69823436013043914066395305),(107,11419163622717781669800098881380165097827896369174),(108,3505250696663526440979),(114,968373436022988947),(116,4612176961917619044372),(120,4612122914324849532953),(124,8043708269822064246824),(154,423388948346871833),(156,34155954870293305093595161),(166,54709354136819870991163484),(173,6571758233337409888185670548127748),(174,563009333223464981),(176,19949416080169151068422148),(186,83569326686232),(190,9335151501664050364564),(202,548888),(212,1085494517078237350),(213,123152819290176),(214,132506654916777),(215,139095737884759),(216,1008898681883779112),(223,454892702778163205),(224,10773132750418941878276),(225,10773348923201055662084),(226,1126021964580118700),(233,99517413433477),(238,20771479616327491572077834781940203566),(240,8523422693281852891271),(242,67708036991431079761248280),(245,1324083581899038726),(246,2150158273491421285300415744196626),(249,1040433780048076967),(259,123707943944256),(266,18777597050402363529304283675741339692),(267,8301940153461960220805),(268,1035925232752582793),(269,4612194981816908029993),(271,5111642643804955943705352770191388),(272,58035080853966462424596544),(273,972895731106242695),(283,3837377677628765970468),(287,1806001728584532012),(290,3726625148993387438100),(292,743162665577013349),(293,4353900032388126728239),(294,12483674284),(298,240188780772717486578908463125),(301,19608263108480400939470256204157460501),(302,58034195140031098231717913),(318,468426593351049284),(320,105015844151461),(331,139100301033524),(336,125906229469205),(344,554655474949129313402942652444),(345,106115355779241),(349,8892267488467496321164),(358,470462553483873065505227350052),(359,382843355748802585),(361,6678284360168126455881),(362,4612122914325990383641),(366,2535605765745018684318307206922268),(367,604183958513105492052281958460),(382,414377899861377029),(384,103366241058964),(389,12752167062),(399,59243416400319521383055493),(400,9297848146915528573052),(401,123707138736180),(402,131948912312384),(405,9298023808193998979227),(406,9003029036947452944562),(413,4888617848252489117559136790962258),(419,238715522013962260),(423,869298644079419559),(424,981897982156111924),(425,563009333223759925),(427,106115557081245),(430,139100905914525),(439,68723436593188),(440,1135012671898681500),(441,9335097462319832539309),(442,3984965149811403989012),(448,12953575596),(451,69823140833611887920095368),(457,118761685459080),(459,80273342496835),(463,106114147287080),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(470,4169432590550513066057),(475,3726625148993857298457),(476,11953940561512800755716),(478,7969916788280344584325),(481,112163609419908),(482,67623992074276),(483,35667149065323534828773383),(494,1035932379846656168),(495,12027736546106405347334),(496,12027736550504854511622),(498,1044962122311262409),(506,963883583378350214),(507,1035941177416278150),(508,138554573168781),(509,1035945575865442438),(512,1008890439305035872),(519,76168968148202393189228568),(520,123706333331496),(521,8707894637619850805385),(524,436895897461628957),(526,112163609419925),(527,531472590289051655),(535,17614197995917986568899581444951810054),(537,4563990345896192376115023191965736),(540,67792919959790646135736381902550482992),(541,15053020595190753755202),(543,112709740839044),(545,119989023840511190087385094),(546,113809252466820),(549,120406322233476),(550,17614319690372888063741565640026431525),(551,5704802357),(560,20605326109426132610780269359451734044),(585,1040449724912705683),(594,707149264204136581),(596,1080973868241920017),(600,2271892346101135253292025345753104),(601,139103254085696),(625,119861130453138),(638,51682885550102),(641,118210252030105),(645,563005484866117705),(646,8265145763751085457574),(659,869294240193765461),(663,92798595785576080602484404117883468094427116134072341),(664,98967322140813),(665,52232909922324),(668,1008928926910300366),(670,846776247090651269),(681,604186074244249544311061151885),(690,139104327958592),(697,138553499295900),(698,60754721230774898969837608),(718,138546787385408),(719,16979329088),(721,8322285632),(728,56631627399206),(739,123153624596544),(742,118757524668551),(743,617050326775963686),(744,125906229428372),(747,1062977070777794724),(750,60480052568102),(754,9297825614070897082392),(804,1126030763827601598),(809,123707138244660),(810,247610980067397176060280905734),(812,106113073643544),(818,68726255427661),(820,15089733919010300411908),(821,13429734148748914294828),(822,160630891486090920759429394964380205465607),(823,13429788191944442740780),(824,7969898756286629200020),(830,1080994217999302828),(831,1135039063399170220),(838,1648378493358686254),(846,1080995317645164718),(852,10779756650939664321236299883729308835633409990677),(856,1643872141999194156),(859,132506655170726),(922,1777731),(926,1751936540138848260),(927,16845750444),(928,1769950938648330244),(929,1787965337157812228),(930,414377898519330836),(931,1751958533056086060),(932,1823994134176776196),(933,1842008532686258180),(934,7748447747163028619411),(935,20273120537384713750988959751904575532),(937,3252489),(939,2662693),(944,9683596971822858508291848056152254807904096550933),(949,3252517),(950,3285285),(952,3350821),(953,139100301295668),(955,3252519),(956,3285287),(959,9261364533069216522436),(960,7084238843221471821852),(961,1783483730447679532),(963,1819512527466643500),(964,1842030525603495980),(965,277330607695589446404865884176),(967,14352044320389790793794),(968,14499618272979467206722),(969,747659117976141924),(972,9003096605238333579460),(973,307041168638452088749129302044),(976,3350847),(977,4077200137519648869663935199453208),(978,4169450606598088564777),(979,2150098845719447346883892655210500),(981,127006345101462),(982,3318085),(986,3285319),(988,14942340130748496445506),(989,125906229502109),(990,14610298737421724516418),(991,103915996954781),(992,623995533130310267332200071364),(993,106115557138606),(996,123707138146329),(997,139100905971886),(998,11946786966),(1001,132506654679176),(1002,106115355779217),(1004,1040457422434017449),(1005,123710025072775),(1006,15503605935),(1007,508965588744806441),(1008,80273342496875),(1010,756685010740740136),(1011,8043748802220925706372),(1012,1013429776952729733),(1014,1026900988382969956),(1016,900800198816596040),(1018,981897982156251301),(1019,80273342496852),(1020,864771401797632064),(1021,1134987379439861884),(1022,1080944183911415920),(1023,963850593599782998),(1024,1035908187637710950),(1027,4612194980715517452305),(1031,8523301078498788278405),(1032,657604719426961424),(1039,137454927200428),(1043,59380540940324),(1047,58337533764408135539343493),(1048,684627416702812184),(1056,104465148747926),(1059,1085494519158989001),(1064,508946894631018513),(1075,307042076661112988414421516332),(1076,563012082607079492),(1077,47834460635158),(1078,1008886589873487968),(1079,16912310364),(1080,1031423831812808851),(1081,563007134804648013),(1082,468429892288651341),(1083,563007134804615245),(1084,68725181653069),(1085,70126110225834137407889544),(1086,123314344747336099095494722),(1091,810728206269186100),(1099,3837377657284981751813),(1104,309519165997544756919897989124),(1112,106114952593460),(1116,864775251229179968),(1124,3837233542096905895941),(1132,3837377668281373466665),(1134,1134992872366907445),(1135,119860593524820),(1136,125357748199465),(1137,815235655193903188),(1138,2150098844208105591415719610859524),(1141,2150098844208105591415721020260358),(1142,1071983720276877513),(1143,8523395679932774531204),(1144,125906229469332),(1146,906206264896267624863316426793),(1161,3837138962656239230997),(1174,3894601498288415351814863857532992),(1179,68726724984891),(1183,98962489475124),(1191,463922444504809545),(1192,463924093772251215),(1193,531476438915391510),(1194,779213455781740692),(1195,563009333223923780),(1196,382838957635182617),(1197,8264988121267560022112),(1198,463922444504735766),(1199,1071984270166614182),(1200,8117549263472565567628),(1201,51682885394454),(1202,50583374045204),(1203,270245118056046617),(1204,13540387581146570522690),(1205,977365238222061640),(1206,508967237945262128),(1207,977365238222078024),(1208,2515281263158786803703400460992540),(1209,4899495977),(1210,1044962122311188649),(1212,68311392817365298662866984),(1213,8560329705974398525606),(1214,68309917077839401898541080),(1215,8523364151435908554902),(1216,8006751703237483102272),(1218,1013428127148482695),(1219,1026943867390058592),(1220,815237854485725320),(1221,126457260343401),(1222,262470492037476332793191841836),(1223,97867877499015),(1224,968384434159108228),(1225,846776247359185044),(1226,104464947265671),(1227,797194311400996900),(1229,8560262140434176327816),(1230,1044962122310688903),(1231,47834460618772),(1232,1080989265095893016),(1233,139100368904345),(1234,1564844),(1235,8892375584755768656008),(1236,14161330326),(1237,46733808001044),(1239,8892375573760652378248),(1240,8560158544446727987336),(1241,8892235973167320187016),(1242,563012082607030332),(1243,123158255239264),(1244,6493961058811382923397),(1245,972888030699503761),(1246,106115489980583),(1247,972863841443577989),(1248,9003029041897000100018),(1249,45633759518740),(1250,743151116342337574),(1251,12952928352),(1252,2150190453584585897409895756611588),(1255,8301958157414907936913),(1256,2150183033198643116711202311913476),(1257,37783101313563761207377956),(1258,76473561146694288360972484),(1260,1099002568590901426),(1261,486445941139333188),(1262,3984965149814021595204),(1263,1126034062429536443),(1264,1099002568590942395),(1265,139100368904339),(1266,3837377660034230853670),(1267,4169419053361002782758),(1269,139100368904325),(1270,54431530385428),(1271,9335151503865624019122),(1272,436895898602479645),(1273,90713266470932),(1274,14757926742553046450194),(1275,8412616123095850721344),(1276,463926291520200745),(1277,563017031214440493),(1278,454914145604223049),(1279,810733700538114069),(1280,3726571104149598183449),(1281,8855464086055177527368),(1282,8412616116498780954676),(1284,563017029805252677),(1285,247610980104290664207699984388),(1286,1031430430090764457),(1287,81919790981188),(1288,134153036538020),(1289,68725584339004),(1291,4169401049959085973512),(1292,1099004215777730733),(1293,563000535318700052),(1294,4612100396326712680473),(1295,475423382946137693177195593753),(1296,972888031773270166),(1297,563009333223923732),(1298,554002134774620228),(1301,7084401004151520624668),(1302,68725651431484),(1303,563000536661000252),(1304,106114147156008),(1305,4169419070955336572998),(1307,382843355278901268),(1308,7379454324941129851014),(1309,1098977826827509908),(1310,382835108740366361),(1311,900799097895395409),(1312,8117414155483744444549),(1313,9335097462319832473764),(1314,108307600261140),(1315,436895898602676292),(1316,12752167078),(1317,4949482415780776796520441406890021),(1318,1126004373065261210),(1319,7674638263315883761806),(1320,68725651243059),(1321,563000534983155732),(1322,1040437078246555688),(1323,4868332964281059952613237246247048),(1324,7674534665130284777605),(1325,436896998315434013),(1326,81919790981202),(1327,68916151280405058473836608),(1328,563017031214735452),(1329,563017031214342189),(1330,6494042135699504857224),(1331,15973728443),(1332,1013420428419604628),(1336,13825794191),(1337,4169292949822187552793),(1338,4353927054535982473286),(1339,562996688168656916),(1341,1044962122512515238),(1342,117657945956485),(1343,131407143190700),(1344,623995531359238162279457529989),(1345,1013430327178879174),(1346,118761685827731),(1347,604186074354943536044875022504),(1348,6641476447009623318580),(1349,68916151280401209981665300),(1350,13356122247),(1352,35667149065321336745304102),(1353,1071984270167023791),(1354,69521204589670400624230553),(1355,8486470663838111170694),(1356,9002983985007522160773),(1357,8486358055704008655001),(1358,972888030967963781),(1359,563017031214735420),(1360,1040455769877504071),(1362,118757524684933),(1364,4169432575156343152648),(1366,83571205996568),(1367,127006345150639),(1368,7969930299079226622021),(1369,12953469094),(1370,103366240837765),(1371,9224412490427845296295),(1372,103366240018453),(1373,126457259827241),(1374,562997787881611284),(1375,1013428123927232648),(1376,3837386685927331012676),(1377,463918595878494230),(1378,51682885672982),(1379,1071983720276738214),(1380,594283158540450264216363139238),(1381,73753035317191151377784965),(1382,124807187701924),(1383,124806717800596),(1384,1013428677844189334),(1385,73752924623199418436657316),(1386,3837283095438514528273),(1387,508966136420106257),(1388,131956697014313),(1389,127005539614855),(1390,1031423832416747653),(1391,16040476847),(1392,12148138134),(1393,4353927054535982620710),(1394,70126220906302428157116551),(1395,1013428677844287638),(1396,137453853196399),(1397,1080943079768596521),(1399,531472589483352083),(1400,463926292795432998),(1401,12953493654),(1402,792725353370058887),(1403,562996688168853533),(1404,1071984270167023814),(1405,73753035317191152250495140),(1406,8855301925678172479529),(1407,8486403092793753395252),(1408,131954817966121),(1409,9298185943824139460677),(1410,125355601207437),(1411,14942340133497879494722),(1412,70125667436395982534803588),(1413,1098977826223325317),(1414,8892344050210917433480),(1415,131956697792617),(1416,1135039062794535017),(1417,131956831232101),(1418,463918595274121235),(1419,1026930678283706420),(1421,1085494515803168934),(1422,756688860172288040),(1423,810732055700734004),(1425,132506655146153),(1426,132506655170729),(1427,454896551270432809),(1429,1098981675319574661),(1430,14315051745353585434628),(1431,68916889132202542184505492),(1432,4612172464368527310884),(1433,262468981064678267941168398340),(1434,4169432588350818648072),(1435,35667370430758769427931209),(1436,56826191711672146827321412),(1437,382843355748802580),(1438,752191854459879465),(1440,123314603042287727034376258),(1441,6678428501746964791380),(1442,62129588469808),(1443,8265105208261137842324),(1444,124804368728071),(1446,1026940575633997924),(1447,75564874335441879278264467),(1448,53332421550148),(1449,1076422440328495152),(1450,495453140528414790),(1451,981897982156210240),(1452,1139544861311647922),(1453,7674750854955835465861),(1454,1067415241476603984),(1455,1044962122311188615),(1456,36876591371251481760538674),(1457,62129588469840),(1458,8560104498502420471974),(1459,4612194982366664212548),(1461,16912310332),(1463,2393586806745581217320862983831572),(1464,12953551024),(1465,37783101295547713162223652),(1466,3837283095438514528281),(1467,106114818867350),(1469,68725651243067),(1470,68725651234845),(1471,6174711875),(1472,1098981675319459988),(1474,8302034753247350694033),(1476,134153036538004),(1477,58830852235300),(1479,54432000286740),(1480,68725651152941),(1481,88859885123832280323784710),(1482,68725651284027),(1483,1044928033289609351),(1485,486445941273698340),(1486,262460819671553603842240454660),(1487,8302030241949530955840),(1490,4169432590551519699012),(1491,486445941273698372),(1492,130305551278212),(1496,8322416704),(1497,8854932610720404930640),(1498,1382806833200303608436959859097664609058979844),(1499,65289336770480576039813254),(1500,1085494518957662409),(1501,72846340826363998915141768),(1502,3837283095438648746009),(1503,999919528229519510),(1504,4612172464368527114300),(1505,108312969494662),(1506,106114818695303),(1507,76171551048213166906933438),(1508,563017029335531597),(1509,1085495069048881318),(1510,1648378493358686247),(1511,58830852235332),(1512,12148113558),(1514,163423802254450952530827460612),(1515,2271899778577775274351287710793772),(1516,75566645376010738036424871),(1517,68725651497020),(1519,981902380337037398),(1520,8892371097102147199126),(1521,130857119236286),(1522,1085494518689226953),(1523,972895731106521223),(1524,50583642480708),(1525,8781650096413811916950),(1528,4612194982366664065072),(1529,1126021966526472382),(1530,1130537659036631188),(1531,70126220933327874010955926),(1532,8560104494653659848837),(1533,37783101295547713162223684),(1534,1080983771162443888),(1535,68726725247067),(1536,8523395679932774949014),(1538,8560262142083443769477),(1539,70126110225837986101665990),(1540,999917878962077831),(1541,999917878962102407),(1543,8117490733720443977873),(1544,123705259589656),(1545,15053002578593220976646),(1546,1134999471584419880),(1547,562996688168656921),(1548,118761685459092),(1549,277331515718200808123054522372),(1550,18611402971251436539972530031500501053),(1551,4353900032388126875727),(1552,7084310912915574169664),(1553,563003285574426644),(1554,127008962560169),(1555,936845489248256133),(1556,292185889495310207192488157204),(1557,104465551450281),(1558,85770296369245),(1559,1085494518219350185),(1560,120411020517574),(1561,1085494518957547718),(1562,454914145603756037),(1563,549702806031294986360667471910),(1564,563017030878896181),(1565,122608969900183),(1566,3837138962656239230993),(1567,972888032578576517),(1568,972877035583185029),(1569,4612194982366663966780),(1570,3837377677628094857224),(1572,37783101295547711215902773),(1573,999917878962176153),(1574,53332153090070),(1575,1080989266169634856),(1576,131404995559591),(1577,972895729159970963),(1578,972895730300928153),(1580,50780529785106249844572200),(1581,4353940564784773193801),(1582,508942496182009897),(1583,1044962120431952038),(1584,4612194980715517313041),(1585,83019436843093),(1586,81919790997589),(1587,72846304040972138493558980),(1588,12953469078),(1589,53332488675408),(1590,869299193499721885),(1591,73753367372096930460377261),(1592,1080956276592681000),(1593,6198813158030546354216),(1594,6678284360167790911561),(1595,685850821877394178768682688578),(1596,707149264204210309),(1597,6678478045741919027240),(1598,463922444504834070),(1599,7010564445374929100873),(1601,414377900465627161),(1602,4612194982366798454852),(1603,10810269458237556883522),(1604,6087988553658181394524),(1605,4169432575156343218193),(1606,1035925232349929606),(1607,8264830478786988376160),(1608,1031423832416821381),(1609,4169459613797343305745),(1610,3984965149813551693844),(1611,454914145604149268),(1612,508966138433806372),(1613,4612194980714980483113),(1614,1044931881915850887),(1615,85771571437596),(1616,972870438781919365),(1617,68725986992195),(1618,10470162529),(1619,1013428677843796115),(1620,563003285440069692),(1622,981897982155882520),(1623,66498963782544987180384389),(1624,5839020054),(1625,7342313103625336520777),(1626,1013420428419604630),(1627,123707944042560),(1628,328801260268757000),(1629,131956831232073),(1630,1040455772629680294),(1631,1031427680908943508),(1632,123158255337568),(1633,51682885672985),(1634,8265105199464843477137),(1635,1013431976379072665),(1636,8818075149170713051206),(1637,999917878962176135),(1638,8191327264457945718919),(1641,73752924623204367514050724),(1642,8560329707622726180999),(1643,8302034753247350726857),(1645,81919455436868),(1646,8523413684433733386406),(1647,9003056070092773687460),(1648,73752924623204365970473093),(1649,563000534513369133),(1650,1139544861982818492),(1651,1135039063399170237),(1652,999919528296767623),(1653,4169459613797343305769),(1654,562985691106394148),(1655,16443228326),(1657,1062977070777794597),(1658,11141300371),(1659,127005539770518),(1660,8560329674634894049415),(1661,563003285440184388),(1662,131957436235919),(1663,120411020517526),(1664,752158315597078536),(1665,999919528296767638),(1666,12953370774),(1667,64877025181766),(1669,170159961016954809447304334504568998232070),(1670,531478088182808646),(1671,9335178535360133562461),(1672,760206096035976525931016492671287838931701166679175249924),(1673,72846562344937562689806512),(1675,1044962118485704840),(1676,972888030699503751),(1677,574474002033391393989526339718),(1678,70125630574459423940616337),(1679,1031423832416788613),(1680,9003029036946714640556),(1681,6973648475517619568776),(1682,106114818891945),(1683,1062977070777532485),(1684,76473782561670216627486877),(1685,972895731106496665),(1686,617050328923709508),(1687,761192459732680849),(1688,123709488152729),(1689,92919001415815),(1690,1076422440597127248),(1691,574474002033391393987513073798),(1692,3837377684775725768740),(1693,97867877523591),(1694,1013428127752831126),(1695,8560329705973458739335),(1696,12953452605),(1698,73753035317191154398240964),(1699,12752216230),(1700,127008962322503),(1702,127006546477225),(1704,999917878961823879),(1705,7121258454154327359516),(1706,8523409192380991725769),(1707,68726725025851),(1708,999917878961815702),(1710,35667149065323534828748807),(1711,1472713363241877508),(1712,7896107245602079424593),(1713,1071984270166507670),(1714,130857387729065),(1715,2028404386586195586886435954900998),(1716,105564390883353),(1717,32038674249289998237229062),(1718,4169459613798484222000),(1719,1008926177124515936),(1720,262470492037476332790507159556),(1723,8302039255746660728856),(1724,122060287959187),(1726,1044931881915957381),(1727,1067474069576982676),(1728,118211661512857),(1730,8707908163811694452869),(1732,14647012045846229434372),(1733,8560329705974398263431),(1734,7933005259342915731601),(1735,163423802254450953630540414980),(1737,562996686692458525),(1740,17614096571487847391846150224063021060),(1741,31435871794169839217975337),(1743,68726725238869),(1745,68726724976693),(1746,563003285440184340),(1747,4612194982366663966756),(1749,3837377660034230853640),(1750,1071984270166999175),(1751,4021845109568224796722),(1752,4612194981816908292169),(1753,2150187984958800258232302042628102),(1755,118209446723737),(1756,118757524660360),(1757,508966138500735047),(1758,508942496182009901),(1759,382835107062530056),(1760,508967238012370989),(1761,108307734503444),(1762,4501284810151336255514),(1766,563017029469773901),(1768,105565196288025),(1770,106114952462388),(1772,68916889100672946746400916),(1774,468400752277233669),(1779,105565196656692),(1780,12148064406),(1782,64878367359026),(1783,1085494517279801510),(1785,15100371008),(1786,292763115857453076),(1788,4021858607171692167176),(1789,72846230253987597116801177),(1794,132506655170758),(1795,35738154827823),(1799,14610330271413866733609),(1800,13429788191944442880044),(1801,119688268305299409180672066),(1802,97868078956694),(1805,125351037239360),(1808,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c2224c63119bd 0x534608445d8a46 0x11ce47888391076 0x11cc2afc18b00ed) (w 0x2594073857f00c2 0x166e1a2884888e7 0x2b740ea8b1d0f99 0x223c21988910ba2)) (q (w 0x2594073857f0016 0x49c3e6443385c2 0x3340e681c70896 0xf6c06b874303ca) (w 0x12fc25b89291ade 0x26431f84270fa6 0xea45bf88fb125e 0x4cc17082ed09da))) (q (q (w 0x35e1e484d313fa 0x35c534872f1209 0x15dc23f84f90f7a 0x13b40128b7f0afe) (w 0x134c4fe84730866 0x35e4b280e7029a 0x24a447f833b1281 0x33dc18a81e30b62)) (q (w 0x15fc06b85010226 0x27f4239843305c2 0x2594073814d09a6 0x74c4d240d78dce) (w 0x34cc0fb87ed0622 0x3b410f87611266 0x1ef43368743019a 0x10cc47880d70b0a)))) (q (q (q (w 0x945bf80e7071a 0x259426986e709da 0x4cc17082ed00ee 0x29a447e40d788e6) (w 0x256c18286e31122 0xeac22d87110662 0x2c23980d70766 0x13b44b280e70afe)) (q (w 0x35e2c182e109a6 0x87e41c80f71151 0x1afc1a983411b5d 0x62c19dc40f1056) (w 0x134c06b807709da 0x175c318883c8867 0x11fc24181b30bce 0xd04354865b05ee))) (q (q (w 0x20ec35f86bb06a6 0x2dfc4b2840f1056 0x1b9c03b84ed0752 0x10cc03080d709a6) (w 0x20aa219c0770316 0x116c1a984738316 0x1dc26984ed0866 0x1c32219c58301ae)) (q (w 0x13e62e083c5878a 0x22042dbc3530682 0x22a45348a048b73 0x16de2dc85b70b6a) (w 0x224c317840b1111 0x14042f385d70082 0x11fc23d84830366 0x1afc35d86a905ee))))) (q (q (q (q (w 0x116c3868a13085e 0x22441a983410cb6 0x4cc1d48b7f1102 0x13b406b84330b6e) (w 0x259407386e709a6 0x16e600580770afe 0x1d842808d491159 0x19b43a180ed019e)) (q (w 0x9437384d30f7a 0x29a445140ed9156 0x16142c180ed0756 0x16dc0998b7f1152) (w 0x39c26984ed01ae 0x2c03b857f12ca 0x56a2dcc4330b72 0x14043b780410f5a))) (q (q (w 0xbdc23f847b0386 0x10bc35f86a919c6 0xd0422d870d1426 0x4cc2db85b906a6) (w 0x2dfc01280d70866 0x134c4b280e709da 0x15fc03b800b0dce 0x2c0c6328a688083)) (q (w 0x250a03bc00b1136 0x35e1e483d1035a 0x157c422807709d9 0x10449884d30b6a) (w 0x297447840778afe 0x226c26980771276 0x241a03bc00b0082 0x3dc4228a6904b6)))) (q (q (q (w 0x22d427784ed01ce 0x226c479893100ee 0x1b9c269857f0082 0xf4c28040418016) (w 0x1f2c37a81c480ef 0x2594073817c82b7 0x10417086e10aee 0x210c07b88b282fb)) (q (w 0x209407d882a835b 0x3dc41d41c593fe 0x157e36c85fc8867 0x16de4b2872b043d) (w 0x3b20d7c1af0081 0x281445185b50756 0x22a42c2858314d2 0x4cc0ca800b1102))) (q (q (w 0x1040be857f0b6e 0x134c276896501ce 0x12641498b5281db 0x18dc1c38d7d0bfe) (w 0xa4c11745b983ee 0x249c297863d03a2 0x24a41ed842f0766 0x140443683c90b72)) (q (w 0x34cc0a081130246 0x160c12d88fb0132 0x65400584d3111e 0xea437380e70266) (w 0x259427680ed0e56 0x134c2bf85b7035e 0x1060be80410dfe 0x269421f81f50621)))))) (q (q (q (q (q (w 0x1c640e381cf0cfa 0x278c4f587291422 0x1b8437a82e106d6 0x5f61da84f081db) (w 0x226c4988a69120d 0x96e04787e4835f 0x14be37181cf0891 0x36c6a982490561)) (q (w 0x2acc49481f50262 0x23040d58af3017a 0x13dc2b0818b05c2 0x20e4005888f0082) (w 0x62c2e340bd8afe 0x2f62bf8839017a 0x71c0e6840117a1 0x28441b4815a8493))) (q (q (w 0x7942b089310dc2 0x223c05e81330492 0x15fc02085770016 0x2c740a240bd85c2) (w 0x37620adc523187e 0x7f444941e58f76 0x224459787bf1b62 0xc443978c911132)) (q (w 0x7945e889a5163a 0x2124085815b1112 0x56e170800b00c2 0xd9c51589a51855) (w 0x62c42642b185c2 0x7d43fc4401904a 0x2f444d280df0622 0x5bc0b4830104ce)))) (q (q (q (w 0x17122c1c53d05c2 0x1a9c0e08db30bc2 0xa4c32e83b5075e 0x71c3dd82251186) (w 0xc4402689a5049e 0x1fe401f81f5062a 0x160c073810709e2 0x2c1c29e876f0a02)) (q (w 0x22dc08d82b11196 0x2c37384d3105a 0x1ccc200872f05c2 0x15842ae858502b6) (w 0x1042a380bd0a5a 0x26943df89928b6f 0x37c0b445b98716 0x7d40f781310f7e))) (q (q (w 0xb842dc830b0622 0xafc0c788028b8f 0x1344d281c7044a 0x20c40fa83150622) (w 0x171c083810f0316 0x13dc39984010b6e 0x2f42b0815b05c2 0x160a200c0410a8e)) (q (w 0xf4440042b18562 0x14043df853d0fe2 0x44c09181ef03ee 0xb842dc830b0622) (w 0x42c5348d330216 0xc022c1c6e709a6 0x16de0e3808d1a46 0xc4409189a50032))))) (q (q (q (q (w 0x21722e3c2e1062a 0x171c0f181f715e2 0x29a4699885b10a6 0x34ec00c45c791e2) (w 0x160c2e38105021a 0x151c2b0815b0802 0x56e05e82e10082 0x2c200c72b1135)) (q (w 0x17860c588cc8b8f 0x2ab439585e38e66 0x26942db87fa8caf 0xb8418a83110246) (w 0x7dc57889428b6f 0x6bc2db865f83c6 0x4cc00585e51a66 0x43469d87fa835f))) (q (q (w 0x195c39581af020a 0xb8405e815b0b8e 0x1f2441540bd8afe 0x2f42bf88a902b7) (w 0x17241a181c0835f 0x3094455865d1782 0x140400d83c915fe 0x16de4408113163e)) (q (w 0x1740498a890819 0x228c44085b70282 0x16dc39788b28b6f 0x2bfa2dbc88114d2) (w 0x47c28083c9184a 0x28141d8866d0e96 0x29a445185b7075e 0x2274005888109a6)))) (q (q (q (w 0x1b9c45481af0e66 0x15fc2ae852d0876 0x227c0208e130ed6 0x2b4c11245b7817a) (w 0x1b642918a050396 0xc540a489a50d9e 0xea40fa8081062e 0x4242788b1f110e)) (q (w 0x16da32bc0e70206 0x212c0d786570b0a 0x220402084d30ac2 0x2f42bf88a90016) (w 0x2f42bf88a90646 0xed40228078817b 0x140409e8189075e 0x384c3a9811b16de))) (q (q (w 0x161403cc4d309e2 0xbb43738839043e 0x155400588db017a 0x18dc2af41af8082) (w 0x23ec4948d4d03ee 0x14041e483d307b6 0xb6c06c43238242 0x48c436801b0e86)) (q (w 0x236c69981410226 0x265206cc88f0132 0x323c0a2455f824e 0x13dc06c85251942) (w 0x21b206cc859111e 0x3642dbc1030212 0xe1419180050abe 0x236c2698e130876))))))) (q (q (q (q (q (q (w 0x14b405e855d035e 0x158442c800b111e 0x161437380410aaa 0x249c621892e81b3) (w 0x24a404c8c250fa6 0xf241e983db11f6 0x13ac00281210a02 0x223c46d86e709a6)) (q (w 0x19b2191c00b0aaa 0x9c38587430b82 0xbe417f86bf05b6 0x384c21d832309e2) (w 0x236c2ae852d09a6 0x3644608341035e 0x1b9c05e80410aaa 0x16144b840d98b0a))) (q (q (w 0x134c27884590a5a 0x20e410f818111b6 0x2f417680410afe 0xccc68841af81b2) (w 0x16bc3a182db05f2 0x1182191c4f1076a 0xdb40b74667855a 0x1a0440c881f014a)) (q (w 0xa423086a5055a 0x151c26984f101ce 0x116422a845f0dea 0x14b42bb858512e2) (w 0x12cc0208133032a 0x15fc06c893110b2 0x6144604029835e 0x15fc49880290e5a)))) (q (q (q (w 0x1d9c0e1402981b2 0x1c2c39e85c104b2 0xbe417f86bf004e 0x3dc08e8117059e) (w 0x1ccc41640d98016 0x1e40be8bb4822f 0x3dc08d8cb116de 0x10400586e709a6)) (q (w 0x16140148599017a 0xf6c612883c80f3 0x48441d85010792 0x134c275842f1892) (w 0x1574030852d0dce 0x2a7c336874282fb 0xbfc35f82db004e 0x30440be84f105f2))) (q (q (w 0x134c2ae8e130682 0x1614020852d0dce 0xa403c8117032a 0xa403c806d017a) (w 0x2114396882c80f3 0x15840c08185022f 0x220a03cc04100f2 0x1dc45d417d8e66)) (q (w 0x39c0028a690242 0x4cc0ca86e709a6 0x231461289f680ef 0x234084892d14d2) (w 0x23120d7c59909a6 0x27dc1e88461984a 0x260451088ba8cdb 0x19c41fe866c8ce3))))) (q (q (q (q (w 0x16641e481af1172 0x19c41d88742835f 0x1404089811f0242 0x1ccc03b899f035e) (w 0x6542cc86e709a6 0x1de005817d0266 0x10ec03b87331099 0x104296855d0f7a)) (q (w 0x16140998195017a 0x167203bc02900f2 0x166403b859d8e56 0x148c5c240778052) (w 0xbe41d886688cdb 0x134c20f842f09e2 0x6542c2843b0dce 0x202433688888cd3))) (q (q (w 0x312461288fc8ce3 0xf241ed890511fe 0x29a409085010e5e 0x134c07384eb085e) (w 0x15741a086690ce2 0x1b9c2968133031e 0x10be00585770a8e 0x9c38585c113a1)) (q (w 0x13c417c82ff0d7e 0xd042c28669085e 0x65429684d30aba 0xa403c80770266) (w 0x241a217c041017a 0x199c4a646698e56 0x1d4403a872b01ae 0x107c203840d0e82)))) (q (q (q (w 0x3bc2008a690cd2 0x116427880e701fa 0x10bc2c2897108aa 0x14b400586e709a6) (w 0x1dc09981950b32 0x10405e802900f2 0x226c396888280ef 0x2f639988cc80f3)) (q (w 0x1dc2b080290e56 0xa603b81850082 0x10637181cf1421 0x1de611813504a9) (w 0x1dc06bccc3022d 0x155406b40778326 0x209208bc07701af 0x184415884501da))) (q (q (w 0x15542ab8117034a 0x1de01480770a8e 0xe1442082bd18d9 0x2b140e2811301db) (w 0x45e17680611846 0x88408b8c830cb1 0x1dc06b82ed09a6 0x220a03bc1930052)) (q (w 0x35e00588810a4e 0x514027825b0a49 0xba427780e70282 0x220c1c28c69062e) (w 0x2c2cc84d309ee 0x4d60738b46822f 0x8862cc84f712ca 0x2d5a12ac9a51081)))))) (q (q (q (q (q (w 0x88408b425b8ad2 0x226a08bcac50226 0x3b443242218e5a 0x1e456281130e5a) (w 0x98c11240ed8016 0xc54367871904d2 0x42408187f903ea 0x51220fc36d0282)) (q (w 0x2643fc85250206 0x95420f808d0102 0x166427b8ac50226 0x3b4466884d0dea) (w 0x151c2aa855700f2 0xa403b800b022e 0x16ec05b86c680ef 0xbec17c81bf0e96))) (q (q (w 0x16e4185407989e2 0x64c03b40b78216 0x3b608d817480ef 0x44c579811b1059) (w 0x45c08d882a822f 0x297a08bc029158a 0x259407388f108ba 0x2bcc4608af309a6)) (q (w 0x5d606b8ac50226 0xac60ac810b0561 0xac446685611099 0x167c562811315e6) (w 0x35c49f81750a8e 0x35e0148077022e 0x2ea08bc11b1071 0x6144b28ac50236)))) (q (q (q (w 0x2b120bac02901ae 0x46c4224117822e 0x41c08788308563 0x20942dc841f904a) (w 0xc2c18a81f50236 0x44c030856105c2 0x1cac158442f958a 0x5d408b8ac5085e)) (q (w 0x20aa158c0770052 0xac601482b11986 0x2ea217c6ed0a6d 0x134c09984ef030a) (w 0x223c05b88588177 0x214c1e8885c816f 0x1174170858319ee 0x21240f28bd08a4f))) (q (q (w 0x42c0f245278a4e 0x149a29bc84917a2 0xb844c745278016 0x41408680190b07) (w 0x2c29b85270216 0x2dc2b085470226 0x1b9c27d81130016 0x2ec2b08ac509a6)) (q (w 0x33dc1748886816f 0x11740a08aff011a 0x220426986571a66 0x2dc454884b0a4f) (w 0x44c27d80bb0ac2 0x2c37384d3158a 0x9241b48302816f 0x44c37082e117a2))))) (q (q (q (q (w 0x2c4478931158a 0x9260fa87fa8177 0x17946f4865f120d 0x171c22e872b0266) (w 0x2dc05d8ac50226 0xac4014807701ae 0x1cac1248de88a6f 0x44c29b8105021a)) (q (w 0x2dc05d85c7158a 0xa403b80d70562 0xf2c0f680be816f 0x228a05dc54f09a6) (w 0x149c42580bb196a 0x65437384d309f6 0x47c00588810266 0x2b1408988a90242))) (q (q (w 0x1dc1588175016e 0xd0406c40b78052 0x2fe01380ae8177 0xebc4948c25124d) (w 0x45a06bc8fb07a2 0x2d1a06cc0770052 0x2bda08bc8590b6e 0x157c08b8cc109a6)) (q (w 0x223c46084f7070a 0x4d208bcc630016 0x170405741218226 0xb6c01381ed0e16) (w 0xbe417f84f10d7e 0x484057ca1309a6 0x223c46d84f70682 0x4d2090c0490016)))) (q (q (q (w 0x2c447811309ee 0xbec03c80be826b 0x1c6203cc4f109de 0x1b7c0bac67906da) (w 0xc8c2a7892710b2 0x17a43428783131a 0xc5449481e307ae 0xb5c36182d919ee)) (q (w 0xff4394892f00f2 0x95412786f511b6 0x47c22c85470226 0x24c409a84ef09e2) (w 0x1b9c27d80490242 0x2b14005888f09a6 0x2dc03b80d9022e 0x4d427880d70052))) (q (q (w 0x13ec1e4800b111e 0xa456284d30dce 0x324a03cc07701b2 0x1dc07640d78956) (w 0x359a06cc029158a 0x13b419d840f0d7e 0xd0437f844f05da 0x20cc04b87a281db)) (q (w 0x200c0768e130796 0x38841c8818f0526 0x2094030800b049e 0x3f43a184d315ee) (w 0x3b62278341015e 0xd4c0f6845b0771 0xbb426984ed0676 0xd0450986ff089e)))))))) (q (q (q (q (q (q (q (w 0x25d436c8318822f 0x20cc41e81f70c6e 0x45c70983cb07ae 0x1d0c3d780ed134a) (w 0x2bc06780fd000a 0x44c03083410176 0x18602483c9089e 0x1e205dc1851049)) (q (w 0x1b9c27d806100da 0x134c03b8029158a 0x250a030c0b701b2 0x182067cb03184a) (w 0x22ea030c0291986 0x1ccc46240d98e66 0x27f470d8c2501db 0xf2c1e987431c26))) (q (q (w 0x65426983c907a2 0x29a406c84fb0266 0x2c37384d302fa 0x3bc07380770052) (w 0x1e403080b701fa 0x45e1748cf681b3 0x36603b80d90b45 0x134c27881af09f5)) (q (w 0x21340be87330dce 0x134c57b800b0e66 0x18403c80b70052 0x1e403b859d01b2) (w 0x7b470984ec80ef 0x202206cc4d30796 0x204a05cc8890172 0x63c05c845d1a5e)))) (q (q (q (w 0x1d0c06c80e70226 0x284c05780ef01fa 0x4cc0ca800b0682 0x63c41140af8092) (w 0x10040a080930e56 0x39c05781130016 0x2b1426986e709f6 0x1e403080770052)) (q (w 0x5407c40b9816e 0x13ec05785c681b3 0xa456284d30dce 0x1e405b806100ee) (w 0x1cac65a890681f3 0x1cac067411f8226 0xf2408f83fd07a2 0x2bc07c84d309e2))) (q (q (w 0xa456286e709f6 0x134c05c807900c2 0x1aaa014c0b700ee 0xb8467b40618d0a) (w 0x200431b897480ef 0x2be0fb831080f3 0x283431e82b3045d 0x1f2c50840b7839e)) (q (w 0x33e1d88d988173 0x3e607580f50e95 0x1e61d380790fe1 0x47e0fc86310455) (w 0x3342e183b502c1 0x14f402087e1126a 0x1584385885f0662 0x193c11e86510c96))))) (q (q (q (q (w 0x24f2090c8af11ce 0xf241ed8935184a 0x24f209ac5011716 0x19340f181f70bd2) (w 0xebc2e141618c9e 0x2cdc49e8c25126a 0x193c326864b0dce 0x5f60058029112a)) (q (w 0x1ed40f585e907bd 0x4844a441af8ef2 0x62c41f872b024e 0x6bc4fa80d312ca) (w 0x15fc1e4892b02fa 0xc5446381130a02 0x134c36381611566 0x8ec21b86510dce))) (q (q (w 0x2c44a864f0c9a 0x48601488af05c2 0xc540e081130269 0x44fa81610eda) (w 0x1b9c2698121000e 0xb840058895046a 0xc52003c029115e 0x1b9c562811302c2)) (q (w 0x4860058029112a 0xa445782e1000e 0x4d60858a68800f 0x6cc0e78b8b1269) (w 0xd0455988c682fb 0x6be328864b0e16 0x15fc0f5c72b1255 0x22540b081af1292)))) (q (q (q (w 0x194436382d70016 0x134c37380070c9e 0x62c41f40078052 0xb5c00381208017) (w 0x134c32886e70d8e 0x17f2003c0290c9e 0xfe401e40299a36 0x9844d2403d8bae)) (q (w 0x58618882250243 0x2ba20d7cd250f85 0xb840d741ed8aee 0x8d60e58a42835f) (w 0x93211dc6930bf5 0x18dc67c414f829e 0x9265128a60847b 0xc02158cba90ba9))) (q (q (w 0x2ea2191c10b0f7e 0xcee2ec85d50072 0x93211ec0850479 0x19840ee43cb84e2) (w 0x159c2b5801683bb 0x2a746dc888687a7 0x1ab423e86a687bf 0x10de1e187c0881f)) (q (w 0x10a4216848707f5 0x72c57d822887f7 0x149e0138b3a88bb 0x345a29bca8d0745) (w 0xa4c355454f8c62 0x15344c6455f8932 0x16ec27845858aba 0x168e358866a8b3b)))))) (q (q (q (q (q (w 0x35c22ddc1230629 0x257a1edc3db07ae 0x171e18882e714fe 0x70a2f2c63d19a9) (w 0x195e17c82fb067a 0x197e15f82b50499 0x2fe59d80bf05fd 0x179a12dc56f04b5)) (q (w 0x1ddc70746678d86 0x33a338cb930426 0xa2c18b40cf8732 0xd1e1a388ea8cfb) (w 0x1292344c6e9166d 0x127c2d0468b811e 0xefc0ec85d88d27 0x223c31089268d53))) (q (q (w 0x1bc656c8c4e8d63 0x218a379cb011111 0x249a387c8490c4e 0x17ea39cc92f0c32) (w 0x188441d47538d2e 0x20a431388428eab 0x22cc31388808eb7 0x224c31389408ebb)) (q (w 0xefc0e884488ebf 0x4400a87f08ec3 0x18344994763802e 0x7cc3a947659272) (w 0xeec4ea4753849a 0x1b742708b570ed3 0x18645d844e185d6 0x2ec23b6c0070dfe)))) (q (q (q (w 0x1dde37f87758d3e 0xf943a984e10ff1 0x1d8411a86f50bca 0x220c45d88c50b66) (w 0x232c31386250c1a 0x1db446186df0eee 0x138639680070c06 0x1b3436481510a89)) (q (w 0x17963058b9a8a8b 0x182e54382650ba9 0x1c623b0c19710b1 0x59237bc6f70ad2) (w 0xa0c168426d84da 0x285a3b6c0cb018a 0x1a5c549477780ca 0x85634182148ef3))) (q (q (w 0x15bc26080a708e9 0xbda3bdc6770776 0x424520477d836a 0x14fe29f81568f0b) (w 0xcbc071854109c5 0x842071c2e713be 0x9fc10c454180ca 0x1e5628e8d548433)) (q (w 0x347a3cbc593177d 0x186c1d6479d85c2 0x1e8e31387de875b 0x2cca354c6e30d51) (w 0x6545ea439d873a 0x1eb61cc8a0a8f53 0x363a3d7c6231b35 0xe6c32a47b1832a))))) (q (q (q (q (w 0x1ece3748a908cab 0x7723dac39913a1 0xe6c1ed41dd8c96 0x85632682148737) (w 0x19521edc3990871 0xd2c6c94439808a 0xf6e5a283da8cab 0x342a0a6c6190299)) (q (w 0xebc27847c98c96 0x1f7e36a83188f9f 0x151c1d4877f0e31 0x12f425a80108eff) (w 0x67c0d288249083 0x180461d881e909f 0x7f434b862f0632 0x16cc071824d0ef2))) (q (q (w 0x21c0a140e3934a 0x20a4079884890bf 0x21fe17380e290c3 0x13ba45cc8e11111) (w 0x180c269899f0efe 0x1854494477f800e 0x185441e48d1911e 0x1d5441448d59052)) (q (w 0x183430a88988eab 0x1de43e580e291cf 0xdcc17086e10dea 0x239c3af80e38b66) (w 0x24ba1b9c6030de2 0x2242474c88f0c4e 0x22e647088b90c3e 0x1bce5808c710de5)))) (q (q (q (w 0x1fd243fc87f0499 0x19e452185d30dee 0x16cc36f835d10fe 0x23a237bc7790dea) (w 0x1bdc3878a5b0e56 0x16cc3b484f707ca 0x1bc436f86030de6 0x1c3ae88e70ebe)) (q (w 0x225431389448def 0x21fe36c83128feb 0x13dc1b987290ded 0x21aa1b9c0070e52) (w 0x261c49446f78792 0x23a604c89ae91c3 0x23ae41d86071079 0x23c630f860711fd))) (q (q (w 0x23c447e86131265 0x23ce2c58d7691e3 0x5400b8011074d 0x26840c584e09207) (w 0x1d92490c729000e 0x186443147659626 0xb9c3a9492d90b6 0x2694188893f8db2)) (q (w 0x8b412f894783ee 0x1d9430181f70456 0x24840038b0f0132 0x3432490c72906e6) (w 0x30941e486e709a6 0x20f24a5c92106e6 0x694421495b834a 0x1c4a5895b0c1a))))))) (q (q (q (q (q (q (w 0x20e2270c4e10e52 0xe64270892b1852 0x1b9c49085b5133e 0x13861e48d0c8733) (w 0x252c45680f71079 0xe640d6821f0c1a 0x31f20d6c729000e 0x19e412a81130afe)) (q (w 0x405f83310efe 0x25044a887b50006 0x1c65d86df128a 0x15244cf845906e6) (w 0x4cc0ca84d309de 0x639489210b6a 0x2b14089817504a9 0x4306885d0afe))) (q (q (w 0x1c49086df0dea 0x13bc2ab854706e6 0x1834456400189a6 0x252c00081759166) (w 0x639481ad000e 0x8d40038603128d 0x248400386030b66 0x318c5a3423586e6)) (q (w 0x13dc00080e70afe 0x24ba000c1ad06e6 0x8d400089290c1a 0x63958729000e) (w 0x1040e787170bad 0xdcc30184d3148a 0xa8400380011242 0x61b989210002)))) (q (q (q (w 0x6b6482860d11fd 0x8d644086231155 0x20d21b9c7d5018d 0x7f412643998002) (w 0xe660c683988eff 0x22f21bac62106e9 0x242a490c0010316 0x24841cc80010e6e)) (q (w 0x34da1ccc001106a 0xe8c4ba473783ee 0xb9c18c4921874e 0xbe24adc9a51297) (w 0x11042cb496585b2 0xbc0624597887a 0x136427f4975806a 0x1cf43ac810092ef))) (q (q (w 0xab44044981832a 0x48c08b49838552 0x118c2448014822f 0x1eae1c087aa930f) (w 0xc424c7c0991365 0x32ec0d649938db6 0x179410285dc835b 0x179604a8424840b)) (q (w 0x1e7a4cac1ff0621 0x7f462f423f847e 0x1e8e3d189448f3f 0x19124ccc72d118d) (w 0x26b62ed85d70b66 0x84c1d4865b0366 0xaac0388ad50d5a 0x12e406c49af87fa))))) (q (q (q (q (w 0x19345d949b38982 0x2d742e949cb8c96 0x119c23185d2939b 0x210a4e8c4cd08c7) (w 0x230a4eac83d0c1a 0x218a4ebc8c50c0e 0x228a4f1c85d0c1a 0x23124f4c8ad0c26)) (q (w 0x230a4f5c8cb0c1a 0x424fac8cb0c32 0x293225bc4b7097e 0x7dc5244a0786fe) (w 0x182e38b860a9417 0x2fea247c48f0d39 0x89238bc61b075e 0x73419182b514ca))) (q (q (w 0x15c215ac0930142 0x30bc48f4a158a76 0x225449e89451202 0x2896095897e9443) (w 0x289e2c7851d0a25 0x186448087d91269 0x1fd64a287f50c4a 0x2442514c18d1255)) (q (w 0x2524437c86f0aaa 0x1ccc4958999146b 0x18ac4804a41871a 0x1a3c59288ed112a) (w 0x5f411347f58fea 0x30e4395894882fb 0x192c318817d115e 0x1e8a0bec1f70ca2)))) (q (q (q (w 0x5841804a4d8e5e 0x296e17081f7039a 0x24ac3d187291469 0x231c44a87a3949a) (w 0x28d649e8af300ee 0x1e8e52087a3118d 0x29361f386370bf9 0x129c149817d1255)) (q (w 0x24044638b63168a 0x7dc3ec87931482 0x24d43fa87a3112a 0x3420bec91f127a) (w 0xebc48083e70a3a 0x1cbc4e584991222 0x3465e783a9127a 0x20741f38097070d))) (q (q (w 0x126425384ad1202 0x252439489451396 0x231c068892b1872 0x22545e783a91482) (w 0x247c328864b0f46 0x2882068c93d02fa 0x5f430c86210c3e 0x231c095800a82fb)) (q (w 0x3444578a41146a 0x17ba005c91f02fa 0x19346ac81e30dca 0x163c69883c90c9e) (w 0x5f630a8b5481a3 0xe1e514818b1be5 0x20fa2f7c5550e19 0x64c4cc4387870e)))))) (q (q (q (q (q (w 0x147c06841eb83d6 0x21bc49540d18256 0xe1c0f5894901a2 0x231a005c91f0016) (w 0x2be2068c8af1872 0x1b3428941eb8d22 0x193660283a0870f 0x13ba327c4d10a35)) (q (w 0x196c61c47939386 0x384c2a889808f47 0x15460ca87430f7a 0xc623ecc6291ad9) (w 0x116c33547f58256 0x197430e86a6903b 0x240666583f690df 0x25265028c951155))) (q (q (w 0x2fe36282db017d 0x26060c581891019 0x229a4ccc05b0631 0x144a4e1c8a50002) (w 0xebc5d349cb87c6 0x163428e89ca9443 0xf243408ac89397 0x35e460283a49453)) (q (w 0x12d41f189cb1816 0x180251ac58d0a3a 0x319a3bfc5b30efe 0x2ff404f83a10fce) (w 0x147400a80170022 0x144c36b8600813f 0x121c00a83f69483 0xe8c1d2851294bb)))) (q (q (q (w 0x29ae3078ac094bf 0x29b634a83ed0bf1 0x29be331865d1acd 0x29e640580951145) (w 0x1c223bec3490ef9 0x1bc216ec71105ba 0x22fa53fc6f30776 0x26ba543c8bd000e)) (q (w 0x1fac33749af8956 0x1bb40ee4a898f12 0x156c5be870d151f 0x2a3e3778a8e9523) (w 0x4c2551c34105f1 0x1e8c2eb4aa781b6 0xbfc17c81b30d7e 0x23449047a38682))) (q (q (w 0x45c0fb822b172e 0x2aae000890a9243 0x228c440823516e9 0xd4211ac8a5140a) (w 0x1932560c5950b26 0x124c29084230446 0xd041c8422387ce 0x2b2600387f68c9b)) (q (w 0x21ba56ac4c30b55 0xf342034ae98552 0x19dc2ed4aed983e 0x2bee2b58cd695f3) (w 0x2bfe248849717d5 0x13ba221c0ef0885 0x5fc2d04b0189ae 0x121e24383f69627))))) (q (q (q (q (w 0x168258cca2d09dd 0x18945644b1d8b02 0xeac33089569643 0x2c96312800692af) (w 0xbe22a5c54b17fd 0x288a382c6bf0e0a 0x3cc58c4b298aaa 0x15845168a769667)) (q (w 0x19741d78bc0966f 0x147c0c58830967f 0x163c1d283a30a26 0x2d140c98d6e968b) (w 0x2d1621f84450896 0x1d224abc55d12ad 0x36fa075c0eb01ea 0x15542d0474980e6))) (q (q (w 0x2d4e35e8a609697 0x1d8c40885210bc9 0x112c24c84a7095a 0x10fc22283a30742) (w 0x155439687fa8bcb 0x15dc5a28b570b42 0x11142c78d6f0bca 0x17963fb844b087e)) (q (w 0x17943b1c18d1061 0x112c222858f1ade 0x4ac65645e5887e 0x10fc2258445031a) (w 0xe941d185e50a36 0x17943998d6e8bcb 0x112c2228b4516ae 0x189c56445e5887e)))) (q (q (q (w 0x10fc22285e517be 0x19741ba4ac98896 0x1c306807886eb 0x1fdc56487e50746) (w 0x10fc22585e517be 0x14bc3f24079888a 0x186c3148801169a 0x11141d0844b0c1e)) (q (w 0x2f02307c079087e 0xebc3e785c905ea 0x2b2612f8ad28c53 0x18042fc81f70c8d) (w 0x2f7c590807895a7 0x112c222843f0bca 0x2c860fa822480f3 0x1f025a6c4c1084d))) (q (q (w 0x27f25aac4231a8a 0x2f145794b5d8d7a 0x4343ff4b6385c2 0x49c2c14b69820a) (w 0x48c09387fe8b07 0x2dbe2b08c7496db 0x2dd6043807b0ffd 0x2de6040808d0ffd)) (q (w 0x13b2593ca51164d 0xfb40f54237846e 0x32c24580c283d7 0x2e0e154864c96ff) (w 0x5925c3c6bf153d 0x55a5c5c0db01be 0x57416e4b8d8a76 0x59c195816e82bb))))))))) (q (q (q (q (q (q (q (q (w 0xcae2c48d0285bb 0x319a2c4c2c9044d 0x1b1457b4b9387ce 0x94c12882fe9733) (w 0x1f9c1f1801084a3 0x11042b58cae84a7 0x2e6e08481428fcf 0x221a148c2910165)) (q (w 0x18025d0c129024a 0x4b44434ba39a6a 0x30144434ba9825e 0x2eb62aa88a49757) (w 0x30f25aecb5d0e11 0x28145004baf8556 0x22ac1e483e71146 0x2ed60c688a89767))) (q (q (w 0xfda3ccc6730f31 0xa421fbcc3119d2 0x18c3a14291892e 0x1894459449780d2) (w 0x1c45247439146 0x147c5e2c8a7177f 0x2f4e0c6882a979f 0x1ec25eac5211895)) (q (w 0xd423d8c0250092 0x15c25eec4b50f2a 0x1f540614beb888e 0x2fbe0c988a897db) (w 0x1ed25fdcb3d0ba9 0x2ff627684ef004a 0x2ffe36d830d0a35 0x1dca601c1a51055)))) (q (q (q (w 0x4ac63447738326 0xa5e3b98296981b 0x7aa3b9c3ab148d 0x1141f041eb8c5a) (w 0x1682523c407081a 0x18c46c54c118936 0xe742764c1f8b66 0x4b418a40f581ea)) (q (w 0x15e45fe4c2985d2 0x7dc1144bfd89a6 0x30be1ab83949857 0x1c9a61ec4970f79) (w 0x4243f345058a0a 0x7542e84c47801e 0xf0a627cbd1020a 0x20ca01ac03508de))) (q (q (w 0x315e45188530216 0x2526455865d1291 0xebc32e89db0f9d 0x1c9c36a831093b7) (w 0x49c09187f698bf 0x5fc4bb898c98c7 0x31961bd837902ee 0x319e4fd86bf0ef9)) (q (w 0x11d2636c18d1215 0x12345f945538aa6 0x4546c4448d87ea 0xdec1bc874697e7) (w 0x32061f58b5e98e3 0x2a4c641c28f0631 0xca41824c9383fa 0x384185432985c2))))) (q (q (q (q (w 0x348437180dd0652 0x91c37185b305c2 0x1be400b40e18486 0x37419d86dd07ca) (w 0x1754236826b0612 0x7f412681d50bb2 0x38437182e10b66 0xc6439186dc8653)) (q (w 0xb8406d80dd192b 0x16cc19485fb0dc6 0x1754135830881bb 0x932194c6e303aa) (w 0x38406e83290ef2 0x246206ec2e10b66 0x38641b88570332 0xc2412684e30659))) (q (q (w 0xfd419d8675088e 0x340ec86a90baa 0xd6c126432d8dc6 0xf0419483090cfe) (w 0xcb42ec85d50676 0x7fc1d181d90d52 0x16cc2fd85f91526 0xcb606e86e305c2)) (q (w 0x7645e18c810785 0x110433f87c10baa 0x16cc39f86dd09c6 0x38c06e86e305c2) (w 0xe82071c32d0d1e 0x176401c833b1902 0xb842d981d50652 0x38c194c0dd0dc6)))) (q (q (q (w 0xe8c35483f481c7 0x1a6464985fd00b2 0xb842d980e303fa 0x31ba071c32d01ba) (w 0x1e43fe432d8dc6 0x31be0398cb887eb 0x19fa5afc3f316bd 0x1754008835b0d22)) (q (w 0xe45e183c10612 0xd6e37185b30742 0x7642f2868f0ff9 0x9344e0835b0bb2) (w 0x17f42fc81fd0652 0x2d7c06e86e305c2 0x19fa1adc5b301c6 0x1b740fe823b0e26))) (q (q (w 0x444e084dd049a 0x175419d83c10612 0xca41d181d90bb2 0x2d7c06e86e305c2) (w 0xd6c1f683e70b66 0x19ec4d240dd81c6 0x17d461483a281c7 0x210a11dc0dd07e6)) (q (w 0x18b43ce83298316 0x2acc465435b81ba 0x17d431682e106b6 0x13744f7435b81ba) (w 0x441e08af88d23 0x8ee1ad823a8e27 0xd6e37181d90e25 0x2922389c4c30191)))))) (q (q (q (q (q (w 0x38c3fec0dd0bea 0x7641e085da81c7 0x1c6c36e49c18dc6 0x38c4e085e509be) (w 0xfcc37182e10b66 0x2762071c7fd0476 0x5a11dc01109ba 0x179617084df13b2)) (q (w 0x38c2f2823b0745 0xfcc37182e10b66 0x4c418a40e387da 0x14da098c2e1151a) (w 0x8ee170879d0b76 0x16ee1708a3b1349 0xc542dd80db0261 0x8ec37182e10622))) (q (q (w 0x38e07180dd0bea 0x223441b80c111f1 0x22fc15480c1800e 0x18bc3018007111a) (w 0x1c49141318c62 0x1dfc0fe8c828477 0x16ee07182e1049a 0x1f0c2f2cadf0efd)) (q (w 0xb845c48a3b06aa 0x334a38dc0e30dc6 0x28623bfc6e303aa 0x1ff637183810f86) (w 0x1ff24e0c12715b5 0x1804170899515be 0x265607185b303fe 0x27661858ae10ff9)))) (q (q (q (w 0xd543e1835f0bc9 0x276406d83f51656 0x1b8c170871b132a 0xd5607180dd0c5a) (w 0x176a2f2c12b0651 0xe4595871b84d6 0xc2c1fa8a8103b2 0xb842d985e515b6)) (q (w 0x37431688cb0dc6 0x4bc56d45e586aa 0x179456e83f5132b 0x248c06e862d05c2) (w 0x18b448a8603000e 0x163c29545e581ba 0x137c542851b189e 0x248c2f289d9825a))) (q (q (w 0x18bc3018915000e 0x179607180dd0c5a 0x137c5428d3d0a55 0xc6414787be93df) (w 0x78c42b83090c02 0x30453981970366 0x1c17089ef106e 0x62c41b428f8552)) (q (w 0x1c147812d1433 0xa3c0918c4e851f 0x18bc30186e30b66 0x179407180dd0c62) (w 0x1e744e083f4851f 0x292606e862d05c2 0x6cc1fa812f0181 0x1b8c170830715ba))))) (q (q (q (q (w 0x18b430182a90c5e 0x292406e86310bca 0xb7c51740c1851e 0x1efc42288250ac2) (w 0xc640f181fd14e6 0xc24198839106ee 0xaa437182e10b66 0x8340f18e1485bf)) (q (w 0x180c17081b303aa 0xd9c2dd4a8181ba 0x2a0416f4af986b2 0xaa41478a490182) (w 0x62c41940c18bca 0x3743178a49051f 0x18bc06088f913b2 0x374301800701c6))) (q (q (w 0x37431789d88183 0x28ec3e642df81c6 0x163c39d49d985c2 0x269418c85f314ce) (w 0x37431682e10b76 0x218459b4a3b86aa 0x2e260c588289503 0x30444682df1492)) (q (w 0x3743188603000e 0x320e0c588348183 0x48c6414c939492 0x1b8c06089d91926) (w 0x324e1a28b188183 0x12743e44ca18ac2 0xddc67586a70722 0x7fc30083190d02)))) (q (q (q (w 0x2114650841f007e 0x39c17089730316 0xa3e641828f0552 0x29123e4c1051491) (w 0x36436e877f09a2 0x1e5c51d86950e46 0x31ec0ff86010632 0x1c4468ca11092)) (q (w 0x16cc147888b1136 0x18bc30186e305c2 0x37431885e501c6 0xa3e06087c901ce) (w 0x21140978ca1083d 0x39c003818b106e 0x20d4039813c8e47 0x44c5c4872311ee))) (q (q (w 0x30407387c9051e 0x374318862f0c06 0x4f40738adc8183 0x4bc41683f500e6) (w 0xb84089812d0256 0x22ec31888830c5a 0x22f400388bf0c5e 0xa3e1aa80dd0c06)) (q (w 0x16ec01f831b0ce1 0x6cc0ec81d507ea 0x37431686030bbe 0x19c62b08b328b77) (w 0x22f41988af9109a 0x16ec184472386aa 0x231c37182e105be 0x180c45e8007117e))))))) (q (q (q (q (q (q (w 0x18bc45d872300e6 0xa3c06e86311106 0x3041aa88cd0bca 0x16ee38f831885bf) (w 0xfd22f2c2e10c02 0x2132083c107021e 0x7fc08387238302 0x18b42d982df0bca)) (q (w 0xa3c1aa80dd01c6 0x313c52442df8182 0xa3c16f882d0bcb 0x2e2060c3550182) (w 0x1f2c18140b983fa 0xd6c05c86010d32 0x1a4409783f503b2 0x18b437182e10b66))) (q (q (w 0x2e606080e301ba 0x62c41a8001106d 0x222c000888c851f 0xa3e1478a8685bf) (w 0x3743018a490172 0xa3a05cc0c106aa 0x180c05c812d0246 0x2e6060835501ba)) (q (w 0x27bc14743038bca 0x38c1aa80b90606 0x30406e86030c5e 0x1a665758afc8bcb) (w 0x1dfe30087250631 0x16541ad83f503fe 0x2e4181828f0d22 0x180c31680e306aa)))) (q (q (q (w 0xb8437180c101ba 0x14aa2f2c5e50b66 0xa3c2f285190e56 0xd5406080b90606) (w 0x374301862f01c6 0xfac39585248173 0x1c7c18b40c187e6 0x16cc060860101bb)) (q (w 0x18bc29440c183fe 0x38e093812f0bfa 0x7fc2d980c100b2 0x7fc2d980e28183) (w 0xa3e0c7881881c7 0x14a429589a91a79 0x24945c188be8607 0x229c1aac923111a))) (q (q (w 0x26a41bb87250a36 0x1c0ff8d05062e 0x16cc2fe86010c06 0x2e41fa81ff184a) (w 0x24243738c648bcb 0x35b424e890b1a62 0xaa4633864d19d6 0x245445e8917114a)) (q (w 0x1794488888b11ee 0x38c68287350606 0x30400a84510172 0x17f43178603184a) (w 0x7fc2d986010d02 0x256c12640e387ea 0x18c422487790396 0xfcc1f585288607))))) (q (q (q (q (w 0x372294c3f501c6 0x16cc0ff85fb00b2 0x245a06ec3f501c6 0x222c48a88bd1706) (w 0x19263ef86488bcb 0xd562f2800706a9 0x2e429286f3179e 0x17c43248377070a)) (q (w 0x3040ff852501ba 0x14a402c83eb07e6 0x2e5a060c3f501c6 0x30431882550396) (w 0xfd407180590a52 0x1bcc1aa8bc48183 0x144060814881bb 0x248a060c3f500b2))) (q (q (w 0xe640d989090262 0x19ec06e85d30bb6 0xc5c3678377134a 0x7fc05c85b3151a) (w 0x37602c83eb07e6 0x258439d839901c1 0x2f14395835481c3 0xc5c1bb80e10de6)) (q (w 0x7fc06e846b08de 0x1641f583f3002a 0x30405c811107ea 0xfd402c81ff1a0a) (w 0x17540e587528183 0xc0c64a846d05ce 0x3766b286310b66 0x374070c6cf0b75)))) (q (q (q (w 0x1640608d6509c6 0xfd400a81ff07e6 0x7fc1f88cbc8183 0x38e1d789dc81bb) (w 0x44626a854d085d 0x8b4098c2e70501 0x248404c8cf7062e 0x18cc21443038c6e)) (q (w 0xd561d183a107ea 0x1d4a181c1f70605 0x1e21ccc6d10df6 0x1b8c0ec830505ca) (w 0xffc5d143f18602 0x1b042d685010792 0x2302217c5c90b8a 0x135c3e74207840e))) (q (q (w 0x1d9c3b7873d01d6 0x13d2034c06300d2 0x332439340eb81ea 0x1d7a07ac6eb0d76) (w 0x4ac5b6446d91ce 0x138e121882e88df 0x2bfa280c6df0ed1 0x14745c94495892a)) (q (w 0x176e1c187fc8a53 0x2a222f2c61f1889 0x3c3f345f18c96 0xc609380308c93) (w 0x182a348c4bd17b9 0x186459f460b8e2a 0x8de1d782368e2b 0x2ca39ac203135d)))))) (q (q (q (q (q (w 0x1cf606580c50506 0x1d7e48386131285 0x1da64a186071275 0xdfc1c082b316c9) (w 0x25321bfc1f71416 0x250a3b7c89b0c4e 0x10e443547c98c1a 0x134c2778459027a)) (q (w 0x11fc3da47df933e 0x21ac3ef8ac50006 0x232c31388828007 0x1f9e6e187a28fbf) (w 0x1ff6003860301ee 0x1ff4417c0b90eb9 0x1bc423680010ede 0x11b2473c0070fbe))) (q (q (w 0x20be00386f1105e 0x1f9e00386030fcd 0xd4c1e2865b19e5 0x26be1a083a909d6) (w 0x14c416e826502dd 0xfe46bf82dc84cb 0x106c58481428a63 0x162c00b83f48837)) (q (w 0x106c2d583e50fb6 0x14c42eb8a7f077e 0x26bc276854704ca 0x2bdc38787e701ce) (w 0x1d6c291882f05da 0x1dbc2d987df11ce 0x180c26986f108da 0x106e0008733000e)))) (q (q (q (w 0x1f244a6470f94d2 0x5d43b287e70f93 0xea421483eb13d6 0x40c084899f07ea) (w 0x180c09a870f01ce 0x148c0008733000e 0x29a209ac41b0132 0x1f7e55e870f81ce)) (q (w 0x400389e30f92 0x106a417c1350836 0x47c30747df8fbe 0x47e0e788710d52) (w 0x264301884b10c6 0x47c4a6460f8b66 0x430787df116a 0x106c04c80070c06))) (q (q (w 0x47e41785b3026a 0x3ec17f81b31241 0x183e466886511ba 0x1954426870f0fcd) (w 0x1c301811f0c1e 0x4d420d80010e66 0x1f7c496411f905e 0x1c09a811f1622)) (q (w 0x1784422411f8002 0xf2468341358002 0x1b9c20d84d3184a 0x27ac3fe89d48c1f) (w 0x47c09a80070c1e 0x474001460f8e66 0x267c22c85bf017e 0x284c5b582ff05f2))))) (q (q (q (q (w 0x26841a080f7143a 0x1c227860f13ea 0x47c09a800107fa 0x62c4d0411d8e66) (w 0x1ccc08f800713ea 0x106c6a4886a826b 0x116400145bf826a 0xa844cf84ef0a66)) (q (w 0x1c56285bf02ea 0x47420d83fd09a6 0xe08d81350b6a 0x1c4ea80b91055) (w 0x46e09a811d023e 0x112418483a919b5 0x73c19882d7127a 0x2dac6f6860d0dc6))) (q (q (w 0x46c0018945115e 0x1b9c20d811d026a 0xe2698001000e 0x73c50681f30b11) (w 0x281a08dc5b3065a 0x47637e835702a2 0x2fa2068c64b01a1 0x15345098d9f183a)) (q (w 0xa08fc4d30862 0x26946a340038e5e 0x47c2de8be8826b 0x47e003854d1b3e) (w 0xa8649d86211135 0x1cdc009800d0181 0x110421e85b3184a 0x2c3c379860309ee)))) (q (q (q (w 0x1c001872f035a 0xf0c07087c08183 0x359439b8059001a 0x3862d98c2503ee) (w 0x382196c01107e9 0x1bcc58781ad0182 0x180c00084f70e5e 0xac2060c003000e)) (q (w 0x16cc371852f039e 0xac605c88a281c3 0xac431580b91101 0x1e541dd809e8563) (w 0x1a7c2ef852903d6 0xe8c1d28d2a813f 0x249c4fc89288837 0x1bb4296870c8863))) (q (q (w 0x91c34e881e8893 0xe0418845298486 0x22f406088be8a5f 0x16f61a589668b13) (w 0x16fe2d9862f12f5 0xaea307c58f1995 0x448742bb8996 0x1c3e2f886a48dfb)) (q (w 0x1cde25d858d0b55 0xb4237ec6fd1239 0x17b23efc243048e 0xe1a3f3c27704f6) (w 0x188c6d547fd9202 0x21ae0478b9a905f 0x2376211846b180d 0x89a473cafb04a5)))))))) (q (q (q (q (q (q (w 0xace0e78a0d0566 0x2406060812b1249 0x24c24a2c5211801 0x9524b3c0c1031a) (w 0xc845cb8c9d04be 0x23a43e443218ff6 0x1d7e30189210ebe 0x72c19081170ed1)) (q (w 0x45e301875f0392 0x251c0898c7d1285 0x24c42bf811704aa 0x211400386030182) (w 0x1384702411792ce 0xa8430a89430643 0x1c08b889b0ede 0x30449884d30dce))) (q (q (w 0xa861dd8b4c822f 0x1ee043807b0ff5 0x13864928117122d 0xb8408681050a6d) (w 0x1da60c988cc8ebf 0x33a3b7c6c917e9 0x13d427784d509ae 0x4a42908d1891d3)) (q (w 0x4ac579876892cf 0x1da648b8117124a 0x25ee28f8125194d 0x2762480c901122d) (w 0x2b9c56886cd0ebe 0x1da4498851f1202 0x1da648b8117124a 0xe72480c607174d)))) (q (q (q (w 0xebc27a87cf08be 0x27be07c8c12933f 0x1a4a503cc510a09 0x1c343888a8f0b02) (w 0x16840f686aa8d27 0x14844b383de83db 0x20ac42583df94f2 0x28ee451818d030e)) (q (w 0x22d21efc3df1145 0xea46374a45852e 0x29a63c78b2c9493 0x1bb413d844d0b89) (w 0x24dc54f83910d76 0x21dc154886f08fa 0x9ee30e865d0f4a 0x163c5e78ba111dd))) (q (q (w 0x155440588a90f0a 0x11cc19888510a8e 0x197438a83af01c6 0x18740c2884b178a) (w 0x14742d5444d948a 0x1554454858f0d22 0x29023c2cbc50a8e 0x1094340805d1a02)) (q (w 0x18744ee83a910de 0x14741f382a90cba 0x1e145e2858f0d22 0x1874522844d1146) (w 0x113645688a517de 0xff42aa8189095d 0x288c5e6891290a3 0x1e443e287ef10a2))))) (q (q (q (q (w 0x21bc356847d0f1e 0x367c332889f115e 0x11f6522865d0c3a 0x1e140aec15d1445) (w 0x22bc23e82990546 0x113430e88ad0cba 0xa2c0a7447d948a 0x17f405080a5110e)) (q (w 0x5bc0b4803f0bf2 0x151c40589ef0b5a 0x127407389ff0662 0x38c6458a010b86) (w 0x281411a89490e2a 0x227c23e88a30c8e 0x1c32e869f0406 0x2f142da8a451766))) (q (q (w 0x20ac45288ad0c3a 0x5a630e8bbe829f 0x113444e85551ba9 0x2ac211aca45114a) (w 0x375425689dd14f2 0x38c45183e70a42 0x22b432e861d046a 0x2294522844d113a)) (q (w 0x12640a78169114e 0x291432e861d0d5a 0x5a62268652829f 0x5a4454855502b9) (w 0x2914226865d115e 0x22940a782a30532 0x1ccc5d688a8829f 0x814437415d948a)))) (q (q (q (w 0xecc45241698cba 0x298437686ef042a 0x6dc480889f02ba 0x53c0b4865d1932) (w 0x367c452415d948a 0x1e940b48877042a 0x22bc13d83350686 0x53c32e861d113e)) (q (w 0x53e522815d113a 0x57634281e70bd1 0x29a4377855514c1 0x5a632e854b131a) (w 0x175a0dbc6cd0ff9 0x2545db420588ce 0x10f45f5423587d2 0x10ec3358d9e84f7))) (q (q (w 0x72440743e98fd6 0x11363158bbc8877 0x2eaa233c2990b09 0x11f628e8691150a) (w 0x152e1f6858d198d 0x248230ec1ff110d 0x146a348c6310396 0xfcc376cad30e4a)) (q (w 0x1d0c0e48887178a 0x202a392c6910606 0x23411282bf031e 0x227437683f3110e) (w 0x1c9434883031a0a 0xc5436c82e91636 0x9540fb83171352 0x24c32f82248e87)))))) (q (q (q (q (q (w 0x270c45a88071016 0x1a4445587250e86 0xc5c12a83031146 0x1b64682889d1352) (w 0x2c6c45982e705d2 0x227423981f7062a 0x361212ac1f71a0a 0x98c209809b005e)) (q (w 0x1a44113854f057e 0x18c402c89470396 0x227204dc1f7184a 0x2292181c2bd0342) (w 0x12ac58b840d140a 0x95404d88a31166 0x202c18182270c6a 0x17404680891056))) (q (q (w 0x318445a441383ee 0xc0c415812b1386 0x22cc14982bf1016 0x22ac0fb87d3044a) (w 0x3742181c2550136 0x20ac2a7c2e91566 0x104c348cb1f110e 0x228c0fb8303009a)) (q (w 0x153c443430384aa 0x104e58f882b009a 0x1b9c217865d1169 0x2d12217c8a71386) (w 0x44c2178c29025e 0x221c097842e8a9f 0x153c44e8d4d05d2 0x72420987d31166)))) (q (q (q (w 0x44c0fb83030366 0x26c58b88a31156 0x30ec393430384aa 0xb9c1268cdd0d2e) (w 0x269405786d50db2 0x2be12a81f70606 0x7844a3843b0d21 0x95404d80af0c6e)) (q (w 0x11e41f0409b83ee 0x3e4204840d0f6e 0x143c18c40af826e 0x22043108bc481f3) (w 0x1d745e241378136 0x93439f89de83c3 0x2ff43758dcc84ab 0x13ec2bb857d0e4e))) (q (q (w 0x22a445284d30aaa 0x1a3c702872f0792 0x26c45783fd03c2 0x270c45a88a70dce) (w 0x2f120f0c1371156 0x4dc45581e10562 0x289460141378136 0x1cc436b88a9113a)) (q (w 0x7865f28bb90b1e 0x22a441581a31475 0x53c455862f08fa 0xf9c006809b1102) (w 0x1b345aa42b19146 0xf9c095897f0a42 0xefc158862f0b66 0x784459814f1156))))) (q (q (q (q (w 0x26c44088a3052e 0x1a9424e878e83c3 0x56c5da42b19b3e 0x2adc28d415b9056) (w 0xc0c6708ac08607 0x1eac36a86cf03ae 0x16cc6348d811a0a 0x2204459814f1156)) (q (w 0x4dc0ad812b0136 0xf8637a873a829f 0x1fd20a7c14f1bcd 0x1b4c36d87270bee) (w 0x2f3c2c78d3115ce 0x56c095814f1152 0x220409b81e10c56 0x1b54189414f8136))) (q (q (w 0x56e0a7868f0e4e 0x22a40ad812b1805 0x4dc398889d0e5e 0x1cc46f3415b829e) (w 0x53c0ad858f1152 0x163c5f7414f826e 0x7863978bee82b7 0x1cea209c731113a)) (q (w 0x11ca14bc599052e 0x23bc14b88a9179e 0x1d7409b814f1752 0x56c209889d0136) (w 0x187204dc137113a 0x2ea46348d0505d2 0x26e04d8137029e 0x4de04d83851bcd)))) (q (q (w 0x23bc1958c4706a1 0x212c095851f0a96 0x163c0c581851056 0x227445280c1114e) (w 0x4dc454809b070a 0x147c0958aa48137 0x34c462586db0a6e 0x22a4239851f12f6)) (q (w 0x5d45e2815b0326 0x217a09bc09b03c2 0x9d42f6414f8212 0x115c384415b84e6) (w 0x34120f0c5590b42 0x25743d9811303c6 0x26c45688a313d2 0x14bc137113a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,123708547719253),(2,15089819494550180372486),(3,6980034645),(4,69823915614877930778443909),(5,876630),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(20,70126220951341722898841734),(24,118761685459079),(26,13423386765),(29,4538430527368699109414),(30,5111761501465224958596606862622853),(32,125906699329705),(35,123155772080193),(42,1035941177416278159),(48,4169432591649823129647),(51,9335079442970500636820),(52,88557542911920581306949641),(54,123705259687960),(59,127005741097110),(60,80273342496881),(61,9297848144166682435708),(77,15503622196),(79,8892371100951109099721),(87,141574414040554356264270793750158394957830),(90,968384432145899670),(91,8449514115399096279176),(92,15504023733),(93,85772108046360),(94,138553565610048),(95,2028451431934945550567630908325894),(96,15100207189),(103,262470492295739760873408970758),(104,864790092891242603),(107,4169459613796873543697),(108,981897982156013608),(110,127008761307271),(112,70126220964844823924514948),(113,3984965149814021595209),(114,968373436022988947),(116,4612176961917619044372),(117,262471096758649569837196713990),(118,126458937524288),(120,4612122914324849532953),(122,67102393305367561158582342),(124,7933050320630641475750),(131,1080963426908545158),(136,563001636575420442),(139,138546787311701),(141,72846340961489029965455529),(142,986394433817002141),(143,4612190471619271630920),(144,12819341489),(152,105015374389413),(154,12550766758),(155,12080128052),(156,34155954870293305093595161),(166,6678387956154769383516),(167,7969700589106730508421),(173,4353900032386247565359),(174,35667481111223211684913193),(176,6973670993515756421256),(180,11419241678047903074185350767632374893690214514692),(186,1080990366486569012),(190,495452590436827177),(202,548888),(212,1085494517078237350),(213,123152819290176),(214,131956832010345),(215,106115557138601),(216,1008898681883779112),(219,74055192953587822306640072),(223,454892702778163205),(224,10773132750418941878276),(225,10773348923201055662084),(226,810733705034899477),(233,99517413433477),(238,309519165997544756919495245870),(240,563017030140936269),(242,8117382639083788148884),(245,1085494519158989007),(246,619027447788554420687454470192),(249,1040433780048076967),(258,8560320689428623818916),(259,105560633245760),(266,279808000370424893023302664236),(267,8301940153461960220805),(268,126455716831369),(269,4612194981816908029993),(271,8264952076524132671509),(272,106114147385384),(273,574474001627545014367587459225),(282,534855084150575985353580265617),(283,3837377681477190885412),(285,1080981565830135893),(286,1040442026183917703),(287,1436706559140151340),(290,3726625148993387438100),(292,37783101313563761207640132),(293,4353900032388126728239),(294,12483674284),(296,29140346839060),(297,981902929958609095),(298,1099002567986626732),(301,9335047910077265846336),(302,58034195140031098231717913),(306,623988277804270927761212940436),(310,8744603462786566275220),(317,138553499295951),(318,468426593351049284),(320,105015844151461),(327,123154966773825),(328,16040190086),(331,900818887829545012),(336,70126147069782688925884552),(344,529500134408599053125714860475375153651778),(345,8560320680630919962790),(346,6678482549341814923397),(349,8892344049661161619596),(358,470462553483873065505227350052),(359,382843355748802585),(361,6678284360168126455881),(362,4612122914325990383641),(366,623988277804270929959699251340),(367,139102583586856),(382,414377899861377029),(384,103366241058964),(385,619039843300095640392799936662),(389,12752167062),(399,59243416400319521383055493),(400,72846304058932653953048658),(401,815247201072816281),(402,131948912312384),(404,131951596798017),(405,1013430327178879126),(406,8855419053362740609158),(413,73753035317191153793925269),(419,2150098844208105591414070947512326),(423,869298644079419559),(425,563009333223759925),(426,69823435981488475943780484),(427,106115557081245),(429,76473007717344430653874309),(430,139100905914525),(439,68723436593188),(440,1135012671898681500),(441,7674714831655569309836),(442,4612194980714175078420),(447,1044962120096456873),(448,12953575596),(451,1103503968993730758),(457,118761685459080),(459,80273342496835),(460,1130531065322373289),(461,262474421489161483201370275844),(462,32039670540121858879045636),(463,106114147287080),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(470,508962288800735305),(475,3726625148993857298457),(476,11953940561512800755716),(478,7969916788280344584325),(481,112163609419908),(482,563000534983155748),(483,35667149065323534828773383),(485,12483657775),(489,1013431426018943123),(493,1010193228048634083570570797104),(494,1035932379846656168),(495,64986404339302112547995664),(496,138004817248448),(498,1044962122311262409),(500,67793163363561775000773786327532978220),(504,8449455562004655816817),(506,131951194325124),(507,69521425968616984666554568),(508,138554573168781),(509,574473699433001609407595872390),(512,123706333429800),(519,508966138500735024),(520,123706333331496),(524,436895897461628957),(525,7969961797884849471620),(526,112163609419925),(527,6678405983748827086872),(536,69521647351997886754103337),(537,8412399899736201928725),(539,5111771407403501709985382984646788),(540,3689691127350883926025),(543,112709740839044),(545,14647097636781151133702),(546,113809252466820),(548,68725852823612),(549,120406322233476),(550,360328107062009881),(551,5704802357),(558,604184865318429917036764512392),(560,8449500604049652498496),(561,9003056068993060839629),(563,170159960956075394195327871815983623929897),(566,131956831748201),(567,84122774044758),(579,1035942826683719814),(582,9224335917139552092294),(583,1080995317645107374),(585,1040449724912705683),(586,968387732090044559),(587,14647043593583743614985),(594,707149264204136581),(596,1080973868241920017),(600,2271892346101135253292025345753104),(601,139103254085696),(603,1085487370991116421),(624,16913186940),(625,7121222419309793493125),(636,37782953708079374922121269),(638,51682885550102),(640,9335097462319832735945),(641,118210252030105),(642,9224444012877531635902),(645,563005484866117705),(646,8265145763751085457574),(659,3136216737647807332357),(660,9224453027224081776827),(663,106114818867366),(664,623994324093756124721187102868),(665,52232909922324),(667,109413353537668),(668,1008928926910300366),(670,846776247090651269),(671,122608030015634),(672,3837251556495415623687),(674,9039904516195933970589),(677,1040455223410811033),(680,20771337599837721755763337266649415684),(681,40546241087151246336802813209816236200),(687,941349636483694696),(690,139104327958592),(697,138553499295900),(698,60754721230774898969837608),(705,99517144965255),(706,2535563671855448907461402672087084),(708,123709420994624),(715,123160269340877),(717,6198808639032118452264),(718,3726688205987186515988),(719,16979329088),(721,277331515939669825596911108140),(728,56631627399206),(731,8264848494286016135264),(732,860287045972762772),(733,131403586257046),(734,562979093835128857),(735,1040457422434017446),(739,1044962119895056550),(742,118757524668551),(743,617050326775963686),(744,125906229428372),(747,1062977070777794724),(749,125907034955957),(750,60480052568102),(752,138551351017497),(753,138553565610009),(754,454910296508121096),(759,563017030140862524),(760,37480722248663321169739820),(773,76473118411324068698947752),(775,1013428677844287623),(788,309517654655852341341196984373),(804,1013422626637512837),(806,562985691710398512),(807,999917328065019987),(809,123707138244660),(810,68725181423645),(811,722987208486467894123423760388),(812,106113073643544),(815,102266461036689),(818,68726255427661),(819,4353927054535982366771),(820,123708480913480),(821,13429734148748914294828),(822,8302034753246343667857),(823,13429788191944442740780),(824,562996686692261913),(830,131404391637142),(831,1135039063399170220),(836,4058752127208774099017),(837,905309847033135237),(838,1648378493358686254),(841,37783101264017565887725614),(844,1080969473349263401),(846,1080995317645164718),(852,8560320698774204096645),(856,1026943871617933408),(859,132506655170726),(886,39881525674734889878969593107135848598),(888,131956697530473),(889,131954818482281),(891,109407246131222),(894,139103657705574),(898,563017579627978772),(903,20605326119329653072569700807524859948),(905,8301958167859664371848),(906,4612194980716322824252),(907,4612194980717128228937),(909,73752924623199419241963684),(913,105563585773593),(922,604187283169560201597626425361),(923,8302025743849005637777),(924,1080989269927731296),(926,7674773355910401163398),(927,16845750444),(928,1769950938648330244),(930,414377898519330836),(931,1751958533056086060),(932,3136275284443231625238),(933,1842008532686258180),(934,7748447747163028619411),(935,20273120537384713750988959751904575532),(937,8560329705972452130985),(938,1026913084218613784),(939,2662693),(941,1080956279747059736),(943,109413554921621),(944,1008892084880941081),(945,684627416702812257),(946,131956832239721),(948,138550613057660),(949,3252517),(950,594274090083926928477748560008),(951,138000857333908),(952,3350821),(953,436895898602676297),(954,16174252096),(955,4169401049959085973511),(956,127558852845743),(957,9335083938325132976273),(958,562979093835259945),(959,69823805015477732058120342),(960,7084238843221471821852),(961,1783483730447679532),(963,1819512527466643500),(964,1842030525603495980),(965,277330607695589446404865884176),(967,14352044320389790793794),(968,14499618272979467206722),(969,414377898989232148),(970,1040455223679312073),(971,120410953269398),(972,9003096602489420095684),(973,307041168638452088749129302044),(974,125906229338245),(975,127558852591791),(976,3350847),(977,70126147029208501911461908),(978,4169450606598088564777),(979,2150098845719447346883892655210500),(980,15717068780756244143063044),(981,127006546428054),(982,30225949719762040749342724),(983,3800484189480675614761),(984,21460979183044415166013461),(986,262473514794756239832910438404),(988,14942340130748496445506),(989,125906229502109),(990,14610298737421724516418),(991,103915996954781),(992,623995533130310267332200071364),(993,106115557138606),(996,1135039062928752745),(997,139100905971886),(998,11946786966),(999,454910297112125460),(1002,106115355779217),(1004,4169459609948582707241),(1005,123710025072775),(1006,15503605935),(1007,1080969476235993256),(1008,80273342496875),(1010,756685010740740136),(1011,4353900032386247680047),(1012,1013429776952729733),(1014,1026900988382969956),(1016,900800198816596040),(1018,968378385436033177),(1019,80273342496852),(1020,864771401797632064),(1021,1134987379439861884),(1023,963850593599782998),(1024,1035908187637710950),(1027,4612194980715517452305),(1032,657604719426961424),(1038,13429734148748914237484),(1039,137454927200428),(1043,59380540940324),(1047,3726571094802407170056),(1048,684627416702812184),(1056,1013429776953188485),(1059,1085494519158989001),(1063,85772108308545),(1072,6198808653876867432469),(1075,307042076661112988414421516332),(1076,563012082607079492),(1077,7969898749689559433349),(1078,1008886589873487968),(1079,4612194985665198686249),(1080,1031423831812808851),(1081,563007134804648013),(1082,468429892288651341),(1083,563007134804615245),(1084,68725181653069),(1085,70126110225834137407889544),(1086,123314344747336099095494722),(1087,15235268758),(1099,3837377657284981751813),(1104,309519165997544756919897989124),(1112,106114952593460),(1116,125357748715625),(1124,3837233542096905895941),(1128,1035951070872674400),(1130,1035920283473354776),(1132,3837377668281373466665),(1134,70126110248360382553465030),(1135,119860593524820),(1136,1035953273654026336),(1137,815235655193903188),(1138,2150098844208105591415719610859524),(1139,557140121105163047491669123229),(1140,32039928803546089866297350),(1141,1035953268822188056),(1142,1071983720276877513),(1143,8523395679932774531204),(1144,126459139653737),(1145,1013432525396312088),(1146,906206264896267624863316426793),(1153,124809201172684),(1174,1080989265364328476),(1183,1044962119156859049),(1186,8523395679382079217814),(1189,104466155356310),(1191,463922444504809545),(1192,463924093772251215),(1193,531476438915391510),(1194,779213455781740692),(1195,563012081533165641),(1196,382838957635182617),(1197,102815881281686),(1199,1071984270166614182),(1200,8117549263472565567628),(1201,51682885394454),(1202,32989308690452),(1203,118210990121095),(1204,13540387581146570522690),(1205,977365238222061640),(1206,508967237945262128),(1207,977365238222078024),(1208,2515281263158786803703400460992540),(1209,4899495977),(1210,936857034120347781),(1211,531476439183843350),(1212,68311392817365298662866984),(1213,123709487784083),(1214,68309917077839401898541080),(1216,12886081561),(1217,756683909819277361),(1218,1013428127148482695),(1219,1076480171736342663),(1220,815237854485725320),(1221,126457260343401),(1222,262470492037476332793191841836),(1223,8892235973167320187033),(1224,968384434159108228),(1225,14161526950),(1226,127008022872199),(1227,797194311400996900),(1228,896320791397974151),(1229,8560262140434176327816),(1230,1044962122310688903),(1231,2211045120614873819911350741155844),(1232,1080989265095893016),(1233,139100368904345),(1234,1564844),(1235,8892375584755768656008),(1236,14161330326),(1237,46733808001044),(1238,604187283428337088971148689572),(1239,574473393843658247406673633301),(1240,8560158544446727987336),(1241,8043721778971679006760),(1242,563012082607030332),(1243,123158255239264),(1244,6493961058811382923397),(1245,972888030699503761),(1246,106115489980583),(1247,972863841443577989),(1248,127005539639431),(1249,139102583685172),(1250,743151116342337574),(1251,12952928352),(1252,2150190453584585897409895756611588),(1253,1013428127752904905),(1254,4949482416688577983917176231100496),(1255,8301958157414907936913),(1256,4949502224636011730346007116497096),(1257,37783101313563761207377956),(1258,1080990364607520792),(1259,1035953271506542656),(1260,134152566522004),(1261,37783101295547712356818964),(1264,1099002568590942395),(1265,1080990364875956252),(1266,3837377660034230853670),(1267,4169419053361002782758),(1269,1080990367291875392),(1270,54431530385428),(1271,2069018730951779147328130038013958),(1272,436895898602479645),(1273,90713266470932),(1274,1080989267780247616),(1275,8412616123095850721344),(1276,463926291520200745),(1277,563017031214440493),(1278,454914145604223049),(1281,8855464086055177527368),(1283,75565870581225647408218279),(1284,563017029805252677),(1285,127006345175209),(1286,1031430430090764457),(1287,81919790981188),(1288,134153036538020),(1289,68725584339004),(1290,1135030266232406171),(1291,4169401049959085973512),(1292,117657945423937),(1293,563000535318700052),(1294,4612100396326712680473),(1295,475423382946137693177195593753),(1296,3984965150914137202761),(1297,563009333223923732),(1298,1040449725517078681),(1299,1013428127752855750),(1300,594281647124804217713315405895),(1301,7084401004151520624668),(1302,68725651431484),(1303,563000536661000252),(1304,106114147156008),(1305,4169419070955336572998),(1306,1044958823038181577),(1307,382843355278901268),(1308,7379454324941129851014),(1310,382835108740366361),(1311,900799097895395409),(1312,71939609662750368669941926),(1313,9335097462319832473764),(1314,12080611380),(1315,807168341448901064183173947460),(1316,887249263464357913),(1317,4949482415780776796520441406890021),(1318,8523413693780588830886),(1319,7674638263315883761806),(1320,68725651243059),(1321,563000534983155732),(1322,1040437078246555688),(1323,4868332964281059952613237246247048),(1324,7674534665130284777605),(1325,8523211006505032679557),(1326,8486484173537817460935),(1327,8191327264453851922564),(1328,563017031214735452),(1329,563017031214342189),(1330,6494042135699504857224),(1331,15973728443),(1333,4169428079254102941764),(1334,1044962122311327951),(1335,20771479616315401206964439781539463174),(1336,13825794191),(1337,4169292949822187552793),(1338,4353927054535982473286),(1339,562996688168656916),(1341,1044962122512515238),(1342,117657945956485),(1344,415995006915225937998315323421),(1345,1013430327178879174),(1346,118761685827731),(1347,117660629925952),(1349,68916151280401209981665300),(1351,37783470270965980770877486),(1352,2535581007852144903101537122107421),(1353,1071984270167023791),(1354,69521204589670400624230553),(1355,8486470663838111170694),(1356,9002983985007522160773),(1357,8486358055704008655001),(1358,972888030967963781),(1360,1040455769877504071),(1361,562985691106394132),(1362,118757524684933),(1363,963853893275656326),(1364,4169432575156343152648),(1365,139103254085719),(1366,83571205996568),(1367,127006345150639),(1369,12953469094),(1370,103366240837765),(1372,103366240018453),(1373,126457259827241),(1375,1013428123927232648),(1377,463918595878494230),(1378,51682885672982),(1379,1071983720276738214),(1380,9003042556542897758381),(1381,73753035317191151377784965),(1382,124807187701924),(1383,124806717800596),(1384,1013428677844189334),(1385,72544330867513709645332678),(1386,8302034753247350726801),(1387,508966136420106257),(1388,131956697014313),(1389,127005539614855),(1391,16040476847),(1392,12148138134),(1393,4353927054535982620710),(1394,70126220906302428157116551),(1395,1013428677844287638),(1396,4612194985665198825513),(1398,35667149065323535231688772),(1399,531472589483352083),(1400,463926292795432998),(1401,12953493654),(1402,792725353370058887),(1405,8302034751047589240989),(1408,50583239294995),(1409,9298185943824139460677),(1410,125355601207437),(1411,14942340133497879494722),(1413,1098977826223325317),(1414,8892344050210917433480),(1415,131956697792617),(1417,53332488618047),(1418,463918595274121235),(1420,563000536660934676),(1422,53332488618063),(1424,792726454156722311),(1425,132506655146153),(1426,62128246136905),(1427,4612140932571314167849),(1428,563009333559468052),(1429,1098981675319574661),(1431,68916889132202542184505492),(1432,4612172464368527310884),(1434,4169432588350818648072),(1435,562996686692261908),(1436,56826191711672146827321412),(1437,382843355748802580),(1438,752191854459879465),(1439,37783101295547712356819004),(1440,123314603042287727034376258),(1441,6678428501746964791380),(1443,8265105208261137842324),(1444,124804368728071),(1445,563003286044188752),(1447,75564874335441879278264467),(1448,53332421550148),(1449,563012082607030355),(1451,981897982156210240),(1452,1139544861311647922),(1453,7674750854955835465861),(1454,4612172462718655832137),(1455,1044962122311327879),(1456,36876591371251481760538674),(1457,12953493639),(1459,4612194982366664212548),(1460,7896021699202881994838),(1463,6678284360167321051165),(1464,12953551024),(1465,37783101295547713162223652),(1466,7895895594564756512854),(1467,106114818867350),(1468,7895967656007152246870),(1469,68725651243067),(1470,68725651234845),(1471,932341889620869256),(1472,1098981675319459988),(1473,4612194960923569856553),(1474,8302034753247350694033),(1475,563012082606768179),(1477,846763051743076492),(1478,121508518387858),(1479,54432000286740),(1480,68725651152941),(1482,68725651284027),(1484,562996686222680093),(1486,262460819671553603842240454660),(1487,8302030241949530955840),(1490,4169432590551519699012),(1495,4169432557562143907857),(1496,8322416704),(1500,1085494518957662409),(1501,72846340826363998915141768),(1502,3837283095438648746009),(1504,4612172464368527114300),(1505,108312969494662),(1506,117659824619572),(1507,76171551048213166906933438),(1508,563017029335531597),(1509,1085495069048881318),(1512,12148113558),(1513,98966247841844),(1514,999917328870744217),(1515,2271899778577775274351287710793772),(1516,75566645376010738036424871),(1517,68725651497020),(1519,981902380337037398),(1520,8892371097102147199126),(1521,130857119236286),(1522,1085494518689226953),(1523,972895731106521223),(1524,50583642480708),(1526,7121280961706701455496),(1528,4612194982366664065072),(1529,1787965337627713540),(1531,70126220933327874010955926),(1532,8560104494653659848837),(1533,4949492321115697447272464794386473),(1535,999917328065257639),(1538,8560262142083443769477),(1540,999917878962077831),(1541,999917878962102407),(1542,118210453455001),(1543,8117490733720443977873),(1544,436900847076106313),(1546,1134999471584419880),(1547,562996688168656921),(1548,118761685459092),(1549,277331515718200808123054522372),(1551,1040457422433755271),(1552,7084310912915574169664),(1553,563003285574426644),(1554,127008962560169),(1555,936845489248256133),(1556,14429765779),(1557,8560329678483520520328),(1558,85770296369245),(1559,869299193499730077),(1560,120411020517574),(1561,1085494518957547718),(1562,454914145603756037),(1563,549702806031294986360667471910),(1564,563017030878896181),(1566,2150158270771006149771421596925961),(1567,972888032578576517),(1568,972877035583185029),(1569,4612194982366663966780),(1571,1013422626637553797),(1572,37783101295547711215902773),(1573,999917878962176153),(1574,53332153090070),(1577,972895729159970963),(1578,972895730300928153),(1579,7379368705414207340568),(1580,50780529785106249844572200),(1581,4353940564784773193801),(1582,508942496182009897),(1583,130856783429798),(1585,84122774044756),(1587,4612194960922965811241),(1588,12953469078),(1589,53332488675408),(1590,15033073689),(1591,328801260268757017),(1592,1751958533525987372),(1593,6198813158030546354216),(1594,6678284360167790911561),(1595,685850821877394178768682688578),(1596,707149264204210309),(1597,6678478045741919027240),(1599,7010564445374929100873),(1600,1044962122311213191),(1601,10201235521),(1602,4612194982366798454852),(1603,10810269458237556883522),(1604,6087988553658181394524),(1605,4169432575156343218193),(1606,1035925232349929606),(1607,8264830478786988376160),(1608,1031423832416821381),(1609,4612100396326712483860),(1611,454914145604149268),(1612,508966138433806372),(1613,4612194980714980483113),(1615,85771571437596),(1617,68725986992195),(1618,10470162529),(1620,563003285440069692),(1622,981897982155882520),(1625,7342313103625336520777),(1627,123707944042560),(1631,1031427680908943508),(1632,123158255337568),(1634,8265105199464843477137),(1635,1013431976379072665),(1638,8191327264457945718919),(1646,8523413684433733386406),(1650,1139544861982818492),(1651,1135039063399170237),(1653,4169459613797343305769),(1654,562985691106394148),(1655,16443228326),(1657,1062977070777794597),(1658,11141300371),(1661,563003285440184388),(1662,131957436235919),(1663,120411020517526),(1666,12953370774),(1671,9335178535360133562461),(1673,72846562344937562689806512),(1678,70125630574459423940616337),(1683,1062977070777532485),(1684,76473782561670216627486877),(1686,617050328923709508),(1688,123709488152729),(1692,3837377684775725768740),(1694,1013428127752831126),(1695,8560329705973458739335),(1696,12953452605),(1704,999917878961823879),(1707,68726725025851),(1708,999917878961815702),(1710,35667149065323534828748807),(1711,1472713363241877508),(1712,7896107245602079424593),(1713,1071984270166507670),(1714,130857387729065),(1716,105564390883353),(1717,32038674249289998237229062),(1718,4169459613798484222000),(1719,1008926177124515936),(1724,122060287959187),(1728,118211661512857),(1730,8707908163811694452869),(1734,7933005259342915731601),(1743,68726725238869),(1745,68726724976693),(1746,563003285440184340),(1747,4612194982366663966756),(1750,1071984270166999175),(1752,4612194981816908292169),(1755,118209446723737),(1756,118757524660360),(1757,508966138500735047),(1758,508942496182009901),(1759,382835107062530056),(1760,508967238012370989),(1762,4501284810151336255514),(1774,468400752277233669),(1780,12148064406),(1783,1085494517279801510),(1786,292763115857453076),(1788,4021858607171692167176),(1789,72846230253987597116801177),(1794,132506655170758),(1795,35738154827823),(1799,14610330271413866733609),(1800,13429788191944442880044),(1801,119688268305299409180672066),(1802,97868078956694),(1808,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64408f88790961 0x134c30685a112a2 0x22bc4528bc50aaa 0x270c45a857f113e) (w 0x22b414b83fd09ee 0x22c214bc57f0136 0x35b44504351894e 0x1a1413980250e22)) (q (w 0x28bc61b86931632 0x2dc445981750662 0x22b444f82c70e62 0x15540c8880b0136) (w 0x15ec2c08577114a 0x26e09b889d070a 0x146c62586d5140d 0x4ac6c08c691a0a))) (q (q (w 0x26c5e98175870a 0x227414b88a70aee 0xd441ef409b826e 0x6340c3882b1096) (w 0x22942aa81910b42 0x4dc44e8297114e 0x31a04dca450136 0x4dc3294297814e)) (q (w 0x232204dc09b1152 0x19cc35941378042 0x1f3c1e4864e86a3 0x147447343df9466) (w 0x10be4738ad08827 0x26a02ac49100a9 0x283404d443b8f86 0xd8e1b1809a88af)))) (q (q (q (w 0x2f7a22cc4591411 0x245a239c58b0b22 0x1b344ec447d8aae 0x263414e8bd68923) (w 0x101c55086aa8963 0x26c05c88c28a9f 0x160607b8c228ab3 0x306a2f6c81d09e9)) (q (w 0x259c1fa461d88b6 0x1484327cc3f18a6 0xe0439f832e8ca7 0xb846064673849a) (w 0x26405b46918136 0x1a4e0038914816f 0x26a1a7c34f0565 0x156c528472596c6))) (q (q (w 0x24ba2dec5bd0696 0x137c54a4743831a 0x2a941fa82e90926 0x4ac2908967016a) (w 0x44c4a98914816b 0x2d4491857f0dce 0x7d40ff846c8ebb 0x27c4431868b07ea)) (q (w 0x2d4491800709a6 0x31a468282e9122a 0x24143a188430eba 0xdfc3b24743925e) (w 0x210a1bfc6030de2 0xdfc349475d831a 0x48c49183f50f3a 0x2bcc3ae8653024e))))) (q (q (q (q (w 0x24bc48287430136 0x4bc09683f48ca7 0x1d0e39986528d27 0x1e1637386e51239) (w 0xe41a8003106d 0x33ca3d9c0f70e89 0x1f0e32d87b78752 0x1f1642b80c110a9)) (q (w 0x1f4e5ef80c111bd 0x1fbe027804d062d 0x4b4542832b04a5 0x30448747fd8a3a) (w 0x2e6417c480b923a 0x368c4c6480f8696 0xd3e1a780409057 0x242a425c7691089))) (q (q (w 0x1cc43a14851800e 0x2206129851a90bf 0x9b2443caab1231 0x9ae4aa85d504d6) (w 0x1332136c33312b1 0xf04008489d8912 0x227e35f8c388783 0x2272451c65d16b9)) (q (w 0x227c17c446988d2 0xe0e1c18aae913b 0x229645f8c9b1249 0x1734091808700f1) (w 0x274a453c1450296 0x2e340b248a98cba 0x15ac2b380109157 0x21540878b42915b)))) (q (q (q (w 0x22c643c898c915f 0x22ce0008c23022d 0x25da45aca1502c9 0x197412448c98af2) (w 0x17fc4c3842a8493 0x298c41548df8852 0x276c27386289057 0x139e30d865d0492)) (q (w 0x32b2314c12907e9 0x18a447748e78976 0x18a409288ee8c53 0x24064ce8ae48c53) (w 0x2ce4489c3311951 0x15bc4b049218aaa 0x22241d7888a926f 0x22b41e983a2928f))) (q (q (w 0x21064208c049293 0x9762a38b9f04b9 0x25661f5899d0851 0x226a4aec0110749) (w 0x15c46f459b8b36 0x166c4414057809a 0xcb600a832c91bf 0xcb24b3c49d13dd)) (q (w 0xf4e2b583d30ace 0x22fa196c0170659 0x4f24bbc8bd0002 0x2ae24b3c40d12ce) (w 0x2cfc4ed8da70662 0x20824bfc61b075e 0x544ae44a98952 0x15a42b7832c92bb)))))) (q (q (q (q (q (w 0x12f625e832c8ad3 0x2f0417c84eb0e21 0x1ab422a82149387 0xea43d144558d4e) (w 0x19745c389c293a7 0x27762698cfa9387 0x26a4efc2631b09 0x181464249e986c2)) (q (w 0x127c2be85a093df 0x12161e6848493ff 0x3052500c7310de5 0xb544144a058e5a) (w 0x26c1c284d11b02 0x63441442d595e6 0xb5616a8be70a42 0x1f94503c2e918d1))) (q (q (w 0x1f9216ac88b05aa 0xb5616a812f025a 0x6cc448837f16e5 0x31ec180869f07e2) (w 0xd8604d885f06c2 0x4ac29081090289 0xb5616a818d1052 0xd8604d8b6306c1)) (q (w 0x15dc2d084a7073d 0x28140c6882902ea 0x5d611082d51112 0x5d60ba81871091) (w 0x15d216acb2b0135 0x31a40a0868b05d2 0x44c2bf8952873f 0xd842c08829073e)))) (q (q (q (w 0x22cc50080e707fa 0x226c44686e7000e 0x5d40c3884905be 0x30444541759116) (w 0x5d60ba8a3085bf 0x1b0c360859d1479 0x144243436181ee 0x1540528a4f0186)) (q (w 0x222c003888c873f 0x15d6149839e87e3 0x16762e48c490381 0x3162345c0c11119) (w 0x5140a585cd024a 0x254e0ba8882824b 0x356428c805b152d 0x26a500c12b1896))) (q (q (w 0x164c1fb410b8216 0xb9404d43f7888e 0x28160c3885485cb 0x26a1b3c3670135) (w 0xc1c04d41c7838e 0x74e0e9809a860f 0x26a185c30b0135 0xd7c04d4305860a)) (q (w 0xc26184809a86bf 0x26a180c3010135 0x43c04d453d8a7a 0x416082809a821f) (w 0x26a086c10d0135 0x1b8c04d46e18dc2 0x7360e6809a8dc7 0x26a170c2e10135))))) (q (q (q (q (w 0xd6404d42e385c6 0x73e0e7809a86b3 0x26a0eac1d50135 0xbb40ed41d983b2) (w 0x77e17681de83b7 0x26a1b8c2ed06e1 0xda404d436b86d6 0x26c64d8809a86d3)) (q (w 0x287a504ca110135 0x28ac04d4a0d85da 0x1efe3df809a9423 0x26a50acaf30135) (w 0x1f2c04d4a1f956a 0x28ae5e8809a8f97 0x26a518ca990135 0x2b3c04d4a3b959a))) (q (q (w 0x29465c0809a948b 0x26a534cb2f0135 0x1eec04d4a7998f6 0x29fe65f809a8f77) (w 0x26a072c0e50135 0x238c04d4a899922 0x2a365fc809a91c7 0x26a3a6c74d0135)) (q (w 0x21c404d45d18ba2 0x2a56620809a90e3 0x26a54bcc750135 0x1e7404d4a9995c2) (w 0xb4e169809a8f3b 0x26a4d1c9a30135 0x53404d4a9f9bd2 0x87e176821e829b)))) (q (q (q (w 0x7120d7c1af0135 0x107c04d41c585da 0x1de03b809a883f 0x26a020c0410135) (w 0x79404d406780ce 0x16e62dc809a83cb 0x26a191c3230135 0x282c04d46a98d52)) (q (w 0x182e176860a9417 0x26a15ac2b50135 0x262404d4a5b94b6 0xb7617682dc9313) (w 0x26a2c1c5830135 0xbb413245db8bb6 0x34617680d084cb 0x26a08dc11b0135))) (q (q (w 0xd6c04d49d993b2 0x386070809a86b7 0x26a2a9c2ed0aa5 0x2e404d4107820e) (w 0xbb617685308173 0x26a159c2b30135 0x1dbc04d45318ed2 0x1dbe585809a8ed3)) (q (w 0x26a3afc75f0135 0xd3c04d4aa196de 0x212e425809a869f 0x26a327c64f0135) (w 0xdfc04d4aab96d2 0x1246248809a86ff 0x26a457c8af0135 0x248404d40b7816e))))))) (q (q (q (q (q (q (w 0x26e4bf809a9243 0x6fe1da89ab037d 0xed627886c51479 0x84a362c51f07ed) (w 0x2c624bfc6270556 0x4dc45049ab8662 0x3f429382fe955f 0x78c51485d68a4f)) (q (w 0x196c355840b0d96 0x1cd410883a90366 0x2aa44bf8ad70956 0xff434f82ab00e2) (w 0xc7a038c2030c4a 0x39c17c431f8212 0x25fe39989188e6b 0x17fa1f0c3e10e4d))) (q (q (w 0x1a5436886d717b2 0x17fe1f6859514da 0x20ec42189a11885 0x2aa6340881e9453) (w 0x322225ac4b50979 0x12f653483010a8e 0x197425e83311151 0x2ac62dc8a0a897b)) (q (w 0xd6617183590611 0x1efc13f82890191 0x291652285d884ff 0x1c9a01dc6b50075) (w 0x146434a8a41061e 0x29061f385130da6 0x297c39385f31809 0x1b4c28c8d51061e)))) (q (q (q (w 0x17ce1f3851309be 0x20c252fc0e70279 0x1d0c4654ab58836 0x2ae60868300956f) (w 0x9245be80271739 0x45a55ec65d1662 0x27dc5b341178002 0x12642264ac19186)) (q (w 0x30aa566c5ab089b 0x15143a9865f0396 0x16cc3188b570f82 0x213446183a90986) (w 0x19545198407101a 0x1264466805d00de 0x1cbc2d5872b027a 0x16645668883040e))) (q (q (w 0x144c1e488bd01ee 0x81a2a2c5150226 0x81e2cc85450c4a 0x1b6c26f8adb0749) (w 0x26022a2c6930a36 0x2b445ab8693077a 0xf9c28e87951482 0x5ba32fc58f1176)) (q (w 0x17fc3cf8b9f1422 0x297c05080b90c8e 0x20340c0884d1b7e 0x22f410180730312) (w 0x1a4c089865f07fa 0x1fa42d48a829423 0x60442680a10e7a 0x20340968c21025e))))) (q (q (q (q (w 0x16b45604acd8312 0x1a543958601119a 0x220c52a8461159a 0xff445e85df1422) (w 0x1a4c465865f0c4a 0x81c0738a5a88c3 0x12741ce825d1516 0x1794519806310ea)) (q (w 0x163c45e88c71186 0x97600d862507fa 0x60410383d31099 0x2034610825d0172) (w 0x232c32f858f0312 0xfb41e48693025a 0x220c230850f0a12 0x1d242f28558840f))) (q (q (w 0x11841e4820700e6 0x81e32f88bd0226 0x137c1d2864916ad 0x213469e8797007e) (w 0x39c07983c912ce 0x13dc45b813d0bca 0x1cc31288bd0bbe 0x2bc4ed40f38bfe)) (q (w 0x233463780f30092 0x230c4fb86470e56 0x22f42ef84f7116e 0x232c32f862507fa) (w 0x174a024c203040e 0x2d5c1e087cd0cf6 0x151436686db015f 0x81c2c78d3d0f2e)))) (q (q (q (w 0x28f2079c0490b66 0x2416b86cf1496 0x2e42d98b570782 0x28f45248a4a8013) (w 0x293a09ec2d70d9e 0xea44ef832b0b52 0x1954637884d1302 0x240eb8a43119a)) (q (w 0x2645e80b90b66 0x2604052844d0e79 0x2744668655109a 0x1f3453880090e56) (w 0xff4079813d062a 0x2e445e82070cbe 0x16cc5af82030266 0x2bc1d240098092))) (q (q (w 0x1e5c36686db09be 0x2d7c00483c91a7a 0x2602485b3040e 0x25840b580390e35) (w 0x60405185a5109a 0x90c0eb898102ae 0x137c4ca87cd0ff2 0x34f43cb86cd0db6)) (q (w 0x1242d9820715a2 0xea45648a4e8073 0x31bc2d4884d1302 0xe2c05988cd0caa) (w 0x356439586cf134a 0xfb42fa8315062e 0x163c01c83c907e6 0x22f42d982070cbe)))))) (q (q (q (q (q (w 0x2201cc0490172 0x1172004c0390bfe 0x24fc1d181cb1596 0xe62d986cf05d2) (w 0x16ea024c49d1879 0x12201ccd650072 0x179426b84d5075a 0xe44618a8b07be)) (q (w 0x22dc5fb83c907e6 0x3dc1fe858f118e 0x32da01cc8bd00ee 0xe431888c313b6) (w 0x220c52a807701ee 0x197c31282070012 0x1242004c8cb117a 0x161a01ccc4b0256))) (q (q (w 0x922024c7910fae 0x22ac0b740af82d2 0x4f6121836501e7 0x225a0b4c1b51bf1) (w 0x50a035c62300d6 0x50e04185210252 0x75e0848103087d 0x19aa019c0330159)) (q (w 0xd043868c3908be 0x81e2aa897e815b 0xe52124c46f1429 0x133439e425d8572) (w 0x2844b084470882 0xe76007800d0212 0x32a21d6c79d08dd 0x155450d8341135e)))) (q (q (q (w 0xf7e0d983068783 0xc12226c2071211 0x28aa22ec6e305c2 0x4342378a0903aa) (w 0x117619886e308ba 0x215c04a810b0295 0x63c0c2896f102e 0x215a230c8f90326)) (q (w 0x2de40c281410216 0x2aac2e844cd90e2 0x13360e784cd024e 0x2dd410782e507bd) (w 0x26221efc14100ba 0xc5c42b81e30b9e 0xa9c1c883770336 0xa3415d89228a1f))) (q (q (w 0x78c10983170552 0x2dd43a687bf02c6 0xc141ef81b300ba 0x17440a08cc50922) (w 0x205c17086e30216 0x2e448e86150a1e 0x1174266888d075a 0x58c0c2885682c7)) (q (w 0x176c1d6831282c7 0x58e0b188bf05c2 0x84e4918731117d 0x2464146c18d106d) (w 0x1b0c0ae88e4875b 0xbfc17c81b50372 0x18614c806082bb 0x29421efc0591331))))) (q (q (q (q (w 0xc2a22ec5cb19ce 0x29d427d44cd8d26 0xf5e2be868307ae 0x2122287cc870385) (w 0x223c4418545833e 0x1d2a2bec59902b2 0x7541844587808a 0xbdc12c86a68b77)) (q (w 0x35aa152c33d054a 0x64c44145cb8096 0x13c22edc1750b9f 0x69441445f589a2) (w 0x212446f8a808c03 0x2022311c89b1116 0x1cdc06c465f8342 0x163c28f866d07ee))) (q (q (w 0x19ee28f8ad50cd7 0x21240cd88090c46 0x144a0cdc58f1106 0x118c36b860f090e) (w 0x147c57d85ab0c8a 0x2b5432f44878b1e 0x2f6a307c8291106 0x35a238dc98d0b0a)) (q (w 0x35a4414474d82ea 0x1cac397819b090e 0x177c0ba85db111e 0x17541bb8be2890f) (w 0xa4c12f82630722 0x314065876d19fa 0xbb422e47d79106 0xbc01585d90bae)))) (q (q (q (w 0x34f2015c09d1472 0x13402884370dae 0x1412015c02b001a 0x32434087df0502) (w 0x177c1e480550bce 0x1343498d3c809b 0x175c36886d70b5a 0xd405083f90f82)) (q (w 0x191401587d7009b 0x4cc2c785ab0a3a 0x66c44181a11012 0x1cac397846d0dca) (w 0xfdc06c40518bbe 0x1562d484c70976 0x220c0d0880900a2 0x11b402640518bbe))) (q (q (w 0x147432280550dca 0x175a026c72f0bbe 0x5bc12f8263083a 0xac02680cb0eda) (w 0x1542d5851d0c8a 0x177c397819b0b1e 0x1cac02883310266 0x2022015c8830cbe)) (q (w 0x20a4335804d831e 0x220c2ef84870056 0x1462ed888f02ea 0x1b141c38a5d0b55) (w 0x6da02ac58f0a3e 0x20a428f8055087a 0x1562c785df0342 0x147462581a11051)))))))) (q (q (q (q (q (q (q (w 0x156366858f00aa 0x163c0dbc51d1709 0x3dc4e982ce84c7 0x19ec41443878682) (w 0x98c3978645070e 0x14437180551012 0x220c2ef888b0b1e 0x223c395889b02ea)) (q (w 0x176c447868b0bb6 0x1d3441440519116 0x284087816e80ab 0x11760c9888e883b) (w 0x5d4397846d9106 0x14162538b4a890f 0xcac06c858f15a9 0x223c28f87370256))) (q (q (w 0x222c44488990a0a 0x121c37983f100aa 0x884026c953009a 0x1cac44742218b9e) (w 0x13444d82210657 0x2b143d884fa809b 0x6941e089dd1b4a 0x304373888f0afa)) (q (w 0x222c446811709a6 0x12d42f942219106 0xfc63ca858f0a3a 0x108c3f283bb0ff9) (w 0x27c25a88411202 0x18bc2d987950a3a 0x814267409f87ce 0x26cc24484b7005a)))) (q (q (q (w 0x8161df8c050852 0x1f944ac89871201 0x18bc2d98a85040a 0x81604f83e711da) (w 0x12262808a6d01b1 0x220c10285210c01 0x5d4110809f111e 0x144449804d0c5e)) (q (w 0x1b7436f8bc6896f 0x1be43cb830d061e 0x27c25b84dd0b26 0x5d411085bf07ce) (w 0x224c2d9804d0c5e 0x1b7c36e404d80a2 0x25e407886f91136 0xc3441480b902ea))) (q (q (w 0x1374289851b0a42 0x177c27b85771116 0xf9c2df83fd0b66 0x1222028c09f111e) (w 0x134028862f0b66 0x5d450680b88443 0x20a4110889b0aaa 0x223c02882050a42)) (q (w 0x146445804d013e 0x13b2102c3c10171 0x81444d42219a4e 0xc360ba88831116) (w 0x196c672860b0f95 0x226437984a70d4a 0x16cc340868f0d2e 0xc3436f80511112))))) (q (q (q (q (w 0x19e43058ce48913 0xf84143824d0172 0x15dc0ba872914ce 0x16cc2fd86df009a) (w 0xa1e2cc830d0912 0x19dc12689e101b1 0x1a92186c5b30cf2 0x1242418489893a)) (q (w 0xc3444d8d9f12ae 0x225444c86f31526 0x222427b804d110a 0xfb4143888b00a2) (w 0x1cbc32d85b30bf2 0xed2028c287111e 0x35e428f882901ee 0xea40d98bc30172))) (q (q (w 0x15dc02885d30baa 0xa1c447888b009a 0x312a028c5b31b5a 0x3a43d9430d8a3e) (w 0xc3402a40e981ee 0xa1c447804d0aee 0x14602883b58d9a 0x42417682650ba9)) (q (w 0x1a3c02a851f0c52 0x16cc026857702ea 0xed40288287111e 0x222c32a88490dfe) (w 0x2e4143888f0802 0x2a0c3f485aa80a3 0x15dc02a851f0c52 0x996028862d009a)))) (q (q (q (w 0x147c1f98c730249 0x5d4236805504ca 0x1064195889a824b 0x2122132c88b0caa) (w 0x5d44418265024a 0x311c4ae41258172 0xc342a5862919fe 0x69c447851f12f6)) (q (w 0x20240d088290256 0x2e41328849024a 0x1342bb81751106 0x101a028c0510c5a) (w 0x94a092c3ab0942 0xb4214842d08c6 0x137436b86cd0bb2 0x69c44741a1877e))) (q (q (w 0x9964d984b51012 0xa1e33b855306b5 0x1cec0cd8c470c1d 0x1b5c1f18253050e) (w 0x68431c8265077e 0x5d444184dd0d9a 0xa1e026857700a2 0x23c045865f1051)) (q (w 0x18e41328287084a 0x5d444183bf0342 0x302c1d241a189ba 0x1342bb84df0342) (w 0x68462580548343 0x223a02ac04d0aee 0x220c28e81a1834a 0x154290882902ea)))))) (q (q (q (q (q (w 0x174c397864480ab 0x1c241a0865b0dc6 0x226c0ba88830e1a 0x1442ed888f0e56) (w 0x19144e6426580aa 0x176c447872f1132 0x1b942f385ad08f6 0x9f41d4847f0906)) (q (w 0x1444498613009a 0x1b8a143c0551112 0x99427582871546 0x1b0c35d85ad0752) (w 0x1b9430985e704fa 0x5d444180511126 0x1cac44d80551112 0x120c44585db111e))) (q (q (w 0xaa143c04d08fe 0x39c0cd865f181e 0x26bc37184490662 0x14b45f486450a66) (w 0x1cbc44c89570092 0x221444a84f7050e 0x226c0ba8883009a 0x224c2ed888f0e56)) (q (w 0x154444888b00a2 0x1ea44bd8b488057 0x1b1c069802b1052 0x9942eb85ad03b2) (w 0x26bc1d483b10cb6 0x14d42998be91b3e 0x56402484d50a5a 0x2264322819b12ae)))) (q (q (q (w 0x226c37282870e5e 0x22242ed888f0e56 0x224c0ba888300aa 0x221444a84f700a2) (w 0x6c2015c04d1116 0xac446804d0182 0x324c424402b9116 0x254c01585471116)) (q (w 0x147c2c780388093 0x195402480e710c2 0x222c060888d1092 0x7642eb40498802) (w 0x1c6c5f483410752 0x1a1432d866303ba 0x20244c180d715ae 0x151c5ca8885112a))) (q (q (w 0x13644589570056 0x1914026812b029d 0x11dc2b6889b1126 0x1634666897b0fca) (w 0x36439786f31132 0x147c015856b0ace 0x222402482df111a 0x36416f888d0a96)) (q (w 0xac024856b0ace 0x29e401f88e8809b 0x146445889501ce 0x15626f812d0a35) (w 0x207a069c5a50055 0xd9c38686eb0d36 0x76452883310f7e 0x28343718d790fca))))) (q (q (q (q (w 0x222c01585471052 0x30220d8c38d0337 0x14406981b107de 0x11dc060888d0b1a) (w 0x28342b5856701b2 0x151c024856d1136 0x222402688290056 0x321a024c88b071a)) (q (w 0x9c0e184d50756 0x3dc3d984ef09ea 0x1260248952804f 0x15cc01a846b1169) (w 0x254c024845c809b 0x1462ed888e8093 0x135c02280fd1abd 0x49427a8b35148e))) (q (q (w 0x34e25383ab0ee6 0xc2206cc44311d1 0xb7c4474125941e 0x29e40cd41b18bb6) (w 0xac31c862307a6 0x14742c781751816 0x6c4446872b1136 0x66e02485db111e)) (q (w 0x22b432d88611445 0x7640cd8a350bae 0x302c6bc87e5077e 0x222c2c7872b1136) (w 0x223428e802b0a8e 0x176c44780490362 0x20a40cb88488337 0x5d4506426592a6)))) (q (q (q (w 0x151c445856d1136 0x20a42ed888f0056 0x2802015c2650336 0xac28e809f0b1e) (w 0x6c444685db111e 0x25ec3f2402b8092 0x2614290812b10d6 0x12fc111404980a2)) (q (w 0x2ee42ca86d71206 0x14845f28c311bde 0x32a204fc63307ce 0x15541a0835309f2) (w 0x220c02486008337 0x1cbc44741b182ea 0x190c46e41b18362 0x159c1e982531482))) (q (q (w 0x14740d8802b0ad6 0x163c28e85ab0b1e 0x226c3028bf08447 0x260c3ca872b1126) (w 0x88c24c84c7096a 0x6c444c802b1122 0xc220d8c1751106 0x6c40d0422381ce)) (q (w 0x12441481751106 0x70401187ce8093 0x170c2e486c106c2 0x17e41e485e48343) (w 0x170c0d085ad00d2 0x8c26b87a880d3 0x8dc0d28407008a 0x129c59a8c9713fa))))))) (q (q (q (q (q (q (w 0x34a438c888f0a8e 0x564445836b0dc2 0x2244444861b128e 0x69c03a41a18056) (w 0x1d607787410ea2 0x2cec240838f0d55 0x186c2538407133e 0x69c07b8074834f)) (q (w 0x186c2538407008a 0x69c07e81be834f 0x684395888f166a 0x196c32e889b0dea) (w 0x222c4a38885112a 0x224402488890c36 0x6860ba88830056 0x2cd4203804500e9))) (q (q (w 0xd8444d832b094e 0x5d4441888509ce 0x170c36087cf0046 0x222c4a381a10b92) (w 0x224402488890c36 0x147c01c40758056 0x1d9c34082b0834f 0x255c4fd859d00d2)) (q (w 0x69c41480671136 0x191c44288950b1e 0x224c0ba88830d3e 0x38c2a386bb1442) (w 0x1b043e7802301ce 0x251c0d085c90b86 0x124444861b1116 0x19e03a802b1122)))) (q (q (q (w 0x226c1b586e114a1 0x1d4033888f0e2e 0x1b040d987cf01ce 0x222c0d085c30b92) (w 0x124444861b128e 0x2262033c02b1122 0x3042034c0670e52 0x7043b3878f04fa)) (q (w 0x13d411b83430046 0x15540cd8ca90cca 0x22e45a880691136 0x221444a81751106) (w 0x22240158891128e 0x1792011c88b0092 0x1042024c40d08f2 0x8e011888f00ce))) (q (q (w 0x1a2a033c70709e9 0x8e028888b0046 0x166c4da40518a8a 0x8c01588911136) (w 0x223c39584871132 0x1584200402b80a2 0x8c424888b0056 0x8e4a98051111e)) (q (w 0xc02015c62b0a81 0x12c2f24051839a 0x1c41a40438086 0xb842dc831080d3) (w 0x275405c89a080eb 0x20d4282883281c7 0x6861a089c282eb 0x16e403b812f020d))))) (q (q (q (q (w 0x1f1c04d84ae834f 0x103c43b81930f22 0x8c154818f0f4a 0x6546cf81a1034e) (w 0x614412869f107e 0xe14416883b0cba 0x69e41a8007106e 0x126432a8a4f1049)) (q (w 0xa441e4805d0816 0x30940e58c1f0452 0x25f40fb86311aca 0x19345c182930046) (w 0x1c41b818f1006 0x20d405c85b30bbe 0xe144168377034e 0xa742e541a7934a))) (q (q (w 0x2ba435385e90bce 0x20d46cf83b3042a 0x16bc32e89ef1aae 0x1b9441f81951076) (w 0x98c41941b1905a 0x11dc24e883907a6 0x200c3c4898d1682 0x1a9c35282ad053a)) (q (w 0x1a7c41f8195042a 0x1060208022837f 0x1c441a987a50662 0x367c0df855d08a6) (w 0x70c17b41c19aae 0x20cc62d83b10d86 0x9bc31e833106ce 0x72c052876b0bae)))) (q (q (q (w 0x12c401188030f06 0x33ac14982ad053a 0xea42da883f0d56 0x65412782150cb6) (w 0x20b432687ba84c7 0x93c0d3883d0362 0x9961bb8385134a 0xcd45ca84eb12c9)) (q (w 0x98c21a871a84fb 0x9bc1b3827d0662 0x8c40181cb014a 0xaa4156829d0d46) (w 0x196c33082650526 0x1b9441f81950382 0x6c40348837105a 0x269412781a7107a))) (q (q (w 0x12c2f341c1870a 0x1e0c35d803b0886 0xd045ca870d14a6 0xf6433382f684c7) (w 0x1dac07e84430386 0xf541e6855084cb 0x3bc0db8833080e 0x98c2a385271676)) (q (w 0x64c40188390b1e 0x1934156829d0d42 0x1b9441f81950682 0x1eec131c661106a) (w 0x1c1c0924287849e 0xb8437181d50f7e 0xa1c351864d0722 0x6c40348837105a)))))) (q (q (q (q (q (w 0x269412781a7107a 0x7041bb83850716 0x88c2794125906a 0xcc417086e303aa) (w 0x1c2438883530d7a 0x355c6cf81bf0aba 0x20b441a81c1024a 0x20f40d88069106e)) (q (w 0xe144d2824f034e 0x1a61c2882d0176 0x20d400183c11071 0x16cc0fb8833149a) (w 0x38c4ea875b0c4a 0x1a7c03486031342 0x28ea034c385105a 0x1cbc41c40bb8662))) (q (q (w 0x210c1c2882d0326 0x27246ae40e380d2 0xb6416d81b902ba 0xbe417f86b90d86) (w 0x182451041258c2e 0x101c00e858682bb 0x1143d441a7881a 0x762068407003a)) (q (w 0xae4161873f03d9 0x1ccc1ca88390526 0x2d3a022c843070a 0xe043a9839905d6) (w 0x70606088348363 0x88e41286551069 0x18c422b81f30565 0x30b423e886483e7)))) (q (q (q (w 0x136026816e850f 0x1e8a156c3e7144d 0x11340a642b181ce 0x1cb41248925021a) (w 0x22fc0b1891b0426 0x8a159c38d0493 0x46c3f642b9845e 0x18ac30f88010046)) (q (w 0x46e1fa86030c26 0xb6e37083630609 0xb7e36586d90609 0x8a0a9c1530ce5) (w 0xb9418342eb839e 0x18ac42f42ed820a 0xace34882b2860f 0x2a62195ca3f0951))) (q (q (w 0xb8c19743358256 0x14dc248851a865f 0x4a4006801305c2 0x4a64ee81168027) (w 0x1fb43fb8621000d 0x1b2436a83048687 0x2454143814c86b7 0x24b21b5c90b121a)) (q (w 0xdac0038739030e 0x44c3608c4c86d7 0x197425e8b470b8a 0xacc27b81b30c32) (w 0x6c469f87ec8733 0x2c3c37881c700a2 0x243400386030eca 0x18641cc885080a3))))) (q (q (q (q (w 0xb4c32941b18566 0x1440d8892f122a 0xc0439982df0e62 0xc1437182db0a62) (w 0x1cc455b40518566 0x24520d8c38d05a6 0x6c60d882df8e62 0x14c40d8818710b5)) (q (w 0x1a7c1b541b1936e 0x1ccc15980510362 0xc1437182db0a62 0x24bc0c3886280a3) (w 0x1bfc0ea836a8363 0xb6e313885083ab 0x1cc437f8a7f06d5 0x242a182c2b30e66))) (q (q (w 0x9743138007194a 0x1cc40ea8381049a 0x14417182b30e66 0x6c418280230602) (w 0xca0d8c7310e66 0xe540b289550faa 0xce39085970a7e 0x1c9c1c082670279)) (q (w 0xd6c15984f70066 0xb9417183010e66 0x1cb429881b100a2 0x93414283948067) (w 0x146019805105c6 0xc04028825f0729 0xfd2019c0330e3e 0x1462e6814b005a)))) (q (q (q (w 0x206209ec627000d 0x52e65288590306 0x156c38889ff1521 0x2b5c32e89268307) (w 0x23820d8c2ab00e2 0x1c30188d1069e 0xacc485843b0706 0xca0eac2e10066)) (q (w 0x60c16f41af835e 0x65442a843b04e2 0x14c415983310266 0xce01989e906c6) (w 0xcc003813d060d 0xacc0ea81af0046 0x1c9403c40338e66 0x217c019810d020a))) (q (q (w 0x1834003407987fa 0xcc39288e28307 0x2040e789a6835f 0x180c0d688f11316) (w 0x43415987f1000e 0x1e42ef8033020a 0x6bc0038613035e 0x7e449940798566)) (q (w 0xb244d3822d039e 0x2c3a0d7c08100f2 0x8c0d781ad01c2 0xff430f862b0236) (w 0x180c0198105021a 0x7cc53b885a81c3 0x134c019810b01ce 0x8c04089b1022e))))))))) (q (q (q (q (q (q (q (q (w 0x24ca08dc2b3027a 0x8c08d81ad016e 0xfd4329813d0c32 0x1e40198105021a) (w 0x38415980c10c06 0x24a40c3885c816f 0x30403c80330216 0x7e44c7411b8566)) (q (w 0x22cc70286b0835f 0xcc07383eb035e 0x2dc08d82b30182 0x2060408022816f) (w 0x4cc05b8a7718ad 0x45c269803301ce 0x21b205bc2b301c2 0x39c06080b71166))) (q (q (w 0xacc0198105021a 0x38617089c0816f 0x2de15980b7000d 0x2dc47180e1121d) (w 0x2ca019c0790066 0xb0c27180cb0916 0x1c4203cc0870482 0x8a05bc34b0ab6)) (q (w 0x124c1aa40e18456 0x62c460411b8a42 0x23ea0d7c8390e62 0x189439c89290b7e) (w 0x28aa0e7c92f0c1a 0x60c47f41d58256 0x7bc3df41f391f2 0x20da0fcc2e10622)))) (q (q (q (w 0x239c13f41c18382 0x6cc02e8a510e26 0x210c154820d0422 0x207c36486f90e5e) (w 0xa5a115c1e30046 0x162c2c88cad0986 0xa2c14488d50456 0xc6464682010482)) (q (w 0x209420f80e305c2 0x5ac2a187268457 0xf4c34e80150fb6 0x31416284bb0986) (w 0x14c02780a515ea 0x32425d801484bb 0x54439782d10e26 0x97439f824d065e))) (q (q (w 0x13c02981fb0f7e 0xb8411580e30632 0x702029c825071a 0x63c4018053025e) (w 0x64c41c8185155a 0x2945c580f282a3 0x207a079c24306ce 0x130c65686f90b16)) (q (w 0x30c06282850976 0x8ac26582d08457 0x702115c0c3018a 0x8ac0508831025a) (w 0x27409680028457 0x20ea001c8391062 0x210c33f8db1135a 0x1bfc18487bf0576))))) (q (q (q (q (w 0x36c4421425d9066 0x974371883b0e5e 0xb40178833106a 0xc05086490116) (w 0x20e441e82e10456 0x2c4656400381e6 0x207c016c6f90e7e 0xbe53e86490b1e)) (q (w 0x273c01688f3103d 0xa44017883101be 0x54420f80f30006 0x2ab441c838d00a6) (w 0x200c0c288250326 0x37c1974003831e 0x14f41ad824d1062 0xc2c0fc81ef01e6))) (q (q (w 0x209420f85b900ea 0xafc0e38b20805b 0x7d403e8311134a 0x63c4018003005a) (w 0x2afa001c2e1030a 0x1c42b802d8256 0x180c0c2885510b2 0xafc0e3822f0646)) (q (w 0x2162017c0930482 0x2c32029c2b50f8a 0x21b422282cb14e2 0x614029809307ea) (w 0x75451583110246 0x64c170802f134a 0x52a017c0030b06 0x4ac18781f90f8a)))) (q (q (q (w 0x23455c814102c2 0x14e170810d039a 0x149203ac18f1021 0x51404c85b90f8a) (w 0x52a06fc30b0282 0x5142dc80df0a3e 0x1d4091830b020a 0xbc0c2858300a6)) (q (w 0x2a5440a402f8006 0x2a543ff405398c6 0x4ac02980c1102e 0x248a029c123024e) (w 0x246c6d880758e5e 0x24740b184611212 0x6143e289a31096 0x31fa06fc0030256))) (q (q (w 0x1e740e9890d134a 0x202c060896b18c6 0x37c09587c505c2 0x64c0c2818f00a6) (w 0x29941ee40538006 0x21c4d28a9b0622 0x21b408580a101e6 0x48c02988591032)) (q (w 0x6140c782e1024e 0x14e0c98003005e 0x42c42c8d310f89 0x804027805b0282) (w 0x6140298a99153e 0xe0c98003005e 0x62c0e0402f8316 0x1442d28a6880a7)))))) (q (q (q (q (q (w 0x42c3ee83230f7e 0xbc05c82e100a6 0x2a343b740518e5e 0x6a431a86cb0a6e) (w 0x14e0fb82e11646 0x8f451d871f15a5 0x43c08381c70a6e 0x14c2dc89a50f7e)) (q (w 0xb840288a0b0fba 0xc02028c02f0172 0x1f743df8b8b160a 0x36c55880b905c2) (w 0x2092028c02f00a2 0x1f12029c1850316 0x146028805b830a 0x29a450f85a70ed9))) (q (q (w 0xb843ee87bf0e5e 0x36e0508ab10172 0x2e3434a86fb0e4d 0x28420e8165115a) (w 0x200c07980da81bf 0x62c0c78831083e 0x4bc096802f071a 0x1440958053030a)) (q (w 0x64c0c5883880a3 0x36a0a5c12b01b7 0xe245c6415180a2 0x2c1429c8165178e) (w 0xc8c1ad8a6904f6 0x42c3ee8ab10f7e 0xb840a881231346 0x52c01780b9071a)))) (q (q (q (w 0x64c023414b80a2 0x1460a5805102a3 0x52e42787611071 0x28420e83891155) (w 0x37e08383f501be 0x5862c78be507e1 0x334035802b0f51 0x210c06f82a913b6)) (q (w 0x163c0f1883b0eaa 0x30441b81611066 0x7fc0fe87bf106a 0x2e417080e30632) (w 0x16640ac8aad0046 0x63c401872f00ee 0x14c01780510316 0x64c147406b81b6))) (q (q (w 0x15c42328a4f019b 0x255413d853b14e2 0x42c19181e50502 0x2a6403b81511346) (w 0x28ac121830b153e 0x37e017805100d6 0x42c0f285a50289 0x16a03bca2b00ee)) (q (w 0x37c03b81450a3e 0x516017805100d6 0x43408281850031 0x270406f8077028a) (w 0xb84017805100d6 0x205c060881480d7 0x11bc0608c6280ef 0x5164b988ce81bf))))) (q (q (q (q (w 0x5462c985950659 0x106a0acc441126d 0x18fc01141618a42 0x1fec39483f482c7) (w 0x70626284b48353 0x1e020f2c58f08e5 0x194406841f98066 0x8ae2c0811681a3)) (q (w 0x2902117c56b15a9 0x21c18f423d8b2a 0x976170852e810f 0x168a13dc5210c9d) (w 0x184403042818c96 0xa163718a4480c3 0x45a006c00d00f1 0x192c5eb4079823e))) (q (q (w 0x8d62908234823f 0x227214bc6e907ad 0x1ad407a42ab8682 0x12630f804881eb) (w 0x8a159c2bd0045 0xb0401142b5857e 0x7260e480228577 0x8a0e3c1c70045)) (q (w 0xb2401142bd858e 0xb0631d8022857f 0x8a163c6310045 0x18d401142c98c7a) (w 0xb9631b802285c7 0x8a165c2cb0045 0x24c01142b7856e 0x25e04b80228127)))) (q (q (q (w 0x8a04cc0990045 0x224011408d811a 0x1f603e80228113 0x8a042c0850045) (w 0x87401141cd839a 0x7be0f78022843b 0x8a0f8c1f10045 0x72c01141f783ee)) (q (w 0x7460e880228397 0x8a048c0910045 0x89c01141f583ea 0x8961128022844f) (w 0x8a116c22d0045 0x80c10040238452 0x76e10181da8403 0xb420efc20303bd))) (q (q (w 0x80c32342298406 0xc16101864485a3 0x272183c2030c85 0x34f4436409d8406) (w 0x80e1d283a30326 0x70628e81c10845 0xc3e37182eb0bb1 0x76a18fce051001)) (q (w 0x76e2ec85d304d2 0x9a61d1831f07e9 0x141c10187310ff1 0x106c095851b07ea) (w 0x1fe2101c3a50746 0x1cbc1fa432f8782 0xd3e3b1834b90da 0xd3a1aac1f70bf9))))))) (q (q (q (q (q (q (w 0x26421442038406 0x25c5dd435b8a42 0x68c408436382c6 0x35bc1ad883106c6) (w 0xe843f881630382 0x112c21f83a307ea 0x7d43fc4163888a 0xd6e1c08c2e8383)) (q (w 0x67400c81ef065e 0x8b443688110396 0x2646fd83630572 0x184c3f687f1061e) (w 0xe840d486030c0e 0x1fdc1fa83a3074e 0x67644f8cec8033 0x181c0b180070ffd))) (q (q (w 0x620efc7ed03be 0x18541e087f9057e 0x80c31c87ff000e 0x1fdc1fe81a903be) (w 0x64c3fc41df87ea 0x30cc40081df0066 0x77e1fa83a70746 0x2642eb86af084d)) (q (w 0x180c30386150fda 0xe8c61988010742 0x77e0ef83f5074e 0x77c00381610ffd) (w 0x77e3f881618fee 0x1fc2187c2c1061d 0x1fdc436816105a6 0xe9c18787ed0352)))) (q (q (q (w 0x58a197c3f50742 0x1fdc19787d3152e 0x1114225843f0352 0xe841d3830f0fda) (w 0x15541a5430f87ea 0xc3e0d487f7061e 0xcbe099851f1569 0xc3c2da83430ffe)) (q (w 0x3fc63b801c8687 0x32a40de80d5068a 0x8dc2858c9713fa 0x77c3328555075e) (w 0xe5c310834310da 0x4cc0d487f70fc2 0x7601987f9061e 0x1ffc0038615063d))) (q (q (w 0xc3c00e87ed0406 0x763fb83f50746 0x1ffa06ac62b03bd 0x35400380ff8406) (w 0x30407f40d58fee 0x3563fb80d510da 0x8dc65482f5192d 0x77a07fc3af0aaa)) (q (w 0x80c3ff80070c3e 0x6418f41bd8fee 0x1fb41e087f9057e 0x1ffc0038603037a) (w 0x743fb81a90406 0x661fa80d50746 0x64436832f0fa5 0x6621f844b088a))))) (q (q (q (q (w 0xfd434783a30bf1 0x19c1db401d874e 0x19e07b83af02ba 0x7206ac1ef06ad) (w 0x21b200ec3f505c6 0x6441880c10456 0x5763fb82030ffe 0xd3a0d4c0e71355)) (q (w 0xa8c33740198032 0x6f624086ab1b76 0x77e0468c290031 0x38211bc33104dd) (w 0x72407042bf8132 0x1782187c091134a 0xaf45b8431f871a 0x208a197c8cd0662))) (q (q (w 0x32a197c32f0312 0xd0e05182b50112 0xc0a1a5c1f50031 0x36046828c690daa) (w 0x1c9c2fb8cc6869f 0x13a43a24363978e 0xdae0dd89f909ca 0xe5e15d82b70499)) (q (w 0x31521ccc55506a5 0xefc01e43a183ea 0x33d400c403d83a2 0x8760468081043a) (w 0x1e1a1d1c1f71565 0x1a0c24443a7960e 0x52409380188757 0x1fbc00c41499b72)))) (q (q (q (w 0x20400c43b58292 0x40c00c43b78292 0x4ac60c8aa50062 0xf5e0e482248063) (w 0xf760fa812f062d 0x167a19ec33d1b79 0x48c00c43ef81b6 0xc4c1c5820087e3)) (q (w 0x124c17483f59852 0x23c04c80830032 0x1462041c12b028e 0xf9c36d86d70efe) (w 0x36da047c12b144a 0x7d4682414783ee 0xe142664127824e 0xe864c883a08803))) (q (q (w 0x104608681cd0601 0xfd20efc1f703bd 0x8b21fac2e9025a 0x4c618b83150262) (w 0xb9c18b81ef0499 0x174220dc7cd134a 0x48c67a441d85d6 0x107e040808d0032)) (q (w 0x108e0fb82e30459 0x7440fa8c8f0835 0xb0415c822d0396 0x108c49485dd124e) (w 0xa6c49788190126 0xa4c13a8273053a 0x279214dc3411c0e 0xa5470344258c42)))))) (q (q (q (q (q (w 0x230403583410536 0x109e27b88871262 0x24a44858183138d 0x9e44f24429884e) (w 0x3213cc29910de 0xb6c497400d8146 0xb6e21380a38e62 0x64159808d07ad)) (q (w 0x1b6436d82e904aa 0xe8c09381f70d9e 0x109c16d842907af 0xce44b2427184e2) (w 0x17ec172848c85b7 0x1a5c36a86d919ba 0x49c0fb8241048e 0xf5e1c283d70746))) (q (q (w 0x271a051c4f70146 0x214405189290c1a 0x109e0918a068147 0x72c0e883f10835) (w 0x184c47d80990572 0x7dc0fa892911c2 0x107c11643f18c06 0xfc6428860307e2)) (q (w 0x230220fc6b7124d 0xb2c0518429819a 0x5e44a742cb87e2 0xbcc3a743f19586) (w 0x1cfc40f42f3836a 0xdbc14081fd049e 0xbce494870105e6 0x6746ab81b5074d)))) (q (q (q (w 0x157427d857705e6 0x1adc7028a2f0792 0x249c49489af0d1e 0x134c30186210c2a) (w 0x236c1a0890b000e 0xb2c34f82711256 0x24c405188c10dce 0x24a2179c4f7110e)) (q (w 0x188430a89270172 0x10d642882cb085b 0x117c14042f385e6 0xaac52982db0376) (w 0x10d41a082ff1bea 0x9c434f82cb05e6 0x221c49880a31182 0x5dc4b1427189ee))) (q (q (w 0xdbc676864d074e 0xb2e0ce86630cc2 0x13dc44382710e75 0x4c407040a38146) (w 0xc4409082268263 0xbce58a849684e3 0x20621d3c7311181 0x7bc12e44358312)) (q (w 0x13d212ec35f0876 0x10543cb435f93ee 0x634416441599fe 0x11060c3884c887f) (w 0xae21eec38507b9 0x7c4027824d038e 0xe63af8038809f 0x16c20f8c7331179))))) (q (q (q (q (w 0x2bb4075804307aa 0x27dc46185af10e6 0x22ec30986e5118e 0x13e02782268087) (w 0x5c00a80110031 0x20940e2880e8023 0x5e1118844802b 0xa4c06484690185)) (q (w 0x3ae3408cfd12da 0x155c38c835d1099 0xe7c28d42238a8e 0x134415a884d073f) (w 0x13bc40681870aee 0x88c25381910b42 0x64c45e88bb1196 0x111620d82410dea))) (q (q (w 0x8940fa85b7008d 0x111446080cd056a 0x50433c81cb01ce 0x1b7c095841b043a) (w 0x175210ec73b0c82 0x111636f86790396 0x206040808d02b9 0x112606681911019)) (q (w 0x99c5bf8a710185 0x24c15a82b9045a 0x30c22484288187 0x30e10e812b0836) (w 0x30c4438193150d 0x2822061c73b035a 0x28ac3e5821d838e 0x99e370812b1532)))) (q (q (q (w 0x10a6091810513b1 0xede1708a31076d 0x276454f810d0695 0x1f4112434b8852) (w 0x63441e407d83ea 0x112e0c9843e8893 0x112c226c0db1181 0x4bc54f40c38186)) (q (w 0xda410e412f83ea 0x1b0c32b41f58dc2 0x1e0c62d82650ed6 0x246210ec215131a) (w 0x98415c40a38146 0x39400c808d0822 0x1b8c191864102aa 0x4bc1a58243038e))) (q (q (w 0x39609581d5066a 0x20d20aac06b150d 0x13ac0d34261834a 0x7c59a41a781de) (w 0x121200fc74b019e 0x7c43e42658d06 0x4fc1db401f8a92 0x1b8c20e834b0852)) (q (w 0xc041d489128697 0xa1616082eb050a 0x13d419880e70099 0x15541d480351952) (w 0xae40468018809b 0xc8c1ac82b7009e 0x1b8c17682c10216 0x1ca4061404f85d6)))))))) (q (q (q (q (q (q (w 0x1341b8826e811b 0x19d40e585d7006a 0x106a01ac2c10576 0x126c58e426f8256) (w 0x230c01a826e856f 0x184c54380c301fe 0x23446688bb118a 0x2cda01ac193117a)) (q (w 0x2134073833b0176 0xbac371804f050a 0xd416988c30582 0x233445d88bd0186) (w 0x13d201ac193011a 0x3dc3d98b290f86 0x6a4142404f8aaa 0xb0402785550082))) (q (q (w 0x155401a882d0086 0x22f4462808d119a 0x24c201ac0c30326 0x24c06640438e52) (w 0x16dc01f88e4811b 0x93c046814101ce 0x236c14d812b0836 0x184c00389191256)) (q (w 0x195442c83410a4e 0x2162046c8c10086 0x249c0e38aa10646 0x14c41a581d5066a) (w 0x1c48c808d04ce 0xe1a046c9290c26 0x10c03389270582 0x23441c806b1182)))) (q (q (q (w 0x242c49488fb1182 0xb201ac0c3006a 0x1382046c97b0102 0xd404680bb8e56) (w 0x40c03e87fe8187 0x31e40a081cb056a 0xd0a03ec0930836 0x151c16e81a98b52)) (q (w 0x28404383a9145e 0x1f406f813f03a2 0x1bfc060818f00ee 0x1f632a87c50682) (w 0x24c45381090291 0x248c03e818f00ee 0x246c32a87c50182 0xd0404689231386))) (q (q (w 0x30c01a80c1035a 0x1f4046858880fb 0xc7c422407d806a 0xd403e80c38e56) (w 0x1b0c125821c83ab 0xb6c15582f90cc6 0x1542133c3411426 0x3d438883ab07aa)) (q (w 0x87207aca630cc6 0x29ba137c34106f2 0x1f9c0df86c307aa 0x3d413782390496) (w 0x284c227826701de 0x98a07ac9570682 0x8746ab827d0d46 0x3d4326833d053a))))) (q (q (q (q (w 0x113c421895700d2 0x1b941a08a130a4e 0x1fac62d80ac80d3 0x70c3b387710f1e) (w 0xbfc2ae82590d86 0x2874155870505f2 0x149c227806901ee 0x1a637283411426)) (q (w 0x16d41d780671451 0x1aaa033c34100d2 0x1d1c24e829d0d0e 0x9640e187670f1e) (w 0x3dc13682ab05fe 0x250441e871512ae 0x1a61a08a13089e 0x99c10e829d0c99))) (q (q (w 0x276c17f895704b2 0x71443182db0556 0xd045098655089e 0x2b42c78066815b) (w 0x19e1a085270dca 0x193419e829d0439 0x255c07b826d04ce 0x19c49188371b62)) (q (w 0x149c50980690dca 0x3040ea80d10682 0x6b403e844f006a 0x298c62d850e80cf) (w 0xbe417f86bf0d86 0x255c22785271426 0x2b611f837c80d3 0x316c1d58707171d)))) (q (q (q (w 0x27b42f440f58dca 0x1a94139815b07fe 0x1c1c2c2821508aa 0xd2407a80270a9a) (w 0x36c44ab82db00d2 0x1b9407b872b119a 0x231c46288cb105a 0xd403e844f00ce)) (q (w 0x23447c4067835a 0xf642f3407d8182 0x1b0c05f8215037f 0xbfc2ae82591142) (w 0x287416782ab05f2 0x1f441980f704da 0x24140d088cf0a4e 0x1b940d683411426))) (q (q (w 0x19c45d866911fe 0x1b140724067806a 0x2fe033806a80fb 0x107203ec07d1059) (w 0x2134072c12f020e 0x23346d886711186 0x2314465807d0e56 0x75607a88e880fb)) (q (w 0x23346d880411185 0x232c03e83310e56 0xd405f8589118a 0x2fc45d406780ce) (w 0x234641406780ce 0x19c45e806b00fb 0x316c0ee40bf806a 0x1af436084d91872)))))) (q (q (q (q (q (w 0xf443f383f106f2 0x1a84344421d8dca 0x1af4360864d1872 0x1cac48b83f1043a) (w 0x2454487890911a6 0x22f210ec8f7035a 0x22f410e823980d6 0x1cbc03380bf006a)) (q (w 0x6444114035806a 0x4ac101841b001a 0x1cb449883dd084e 0x2042524067806a) (w 0xf74213812b0406 0x327c42c40bf8066 0x2fc101841b001a 0x19541ee84270256))) (q (q (w 0x19e01a80670066 0x330410ec18d0cb1 0x89211fc067006a 0xd5c0e8808903de) (w 0x35e415e80450406 0x129c0c885771006 0x210c412883b02ea 0xf742aa818d01fe)) (q (w 0xa4c5b840458caa 0x9c2a6870708aa 0x1a4198834901ea 0x20e410f8db105b6) (w 0x2c2958045125e 0x9e372844f09ee 0x9c47d818d1065 0x41c1598152804f)))) (q (q (q (w 0x7bc32083010572 0x10409681cd143e 0x97450a84011566 0x24a2022c3dd05c2) (w 0xd402280270892 0x19c29583f7035a 0x9e01a8731047e 0x9e01387330069)) (q (w 0xd448580bf1409 0x31b441a4045804e 0x1ccc013804500cf 0x61c42b4027806a) (w 0x49c0408019137e 0x1c01a828d084e 0x1c48c8027035a 0x1cc40138525035a))) (q (q (w 0x26fc5024045806a 0x242c21381270032 0x242c253840b00ba 0x942034c61307a2) (w 0xf6c0ad82af0276 0x18c2bc874b0f1a 0x4e4577806f05e6 0x102c0108069106a)) (q (w 0xe34253829714d6 0x184c1e8890b11a6 0x23dc487890905be 0x1e1401a8525008a) (w 0x8601a8733004e 0x9c0d680070759 0x1cc401a80210066 0x2bc44864045806a))))) (q (q (q (q (w 0x974559804103c6 0x23dc487890905c2 0xd40108027008a 0x582010c0350e66) (w 0x20c08181090742 0x2641c940278a42 0x10fa01ac0210a42 0xd4226803501b6)) (q (w 0xac2022c08d006b 0xb24048803d077e 0x302c6bc883b02c6 0xff442188450342) (w 0xee43ab81c280c7 0x2cec2ae82590b82 0x2874155852705fe 0x18a034c0f70682))) (q (q (w 0x1cac28e858f0316 0x1e8c3e440638e5e 0x35e40b1872b077e 0x14742c783fd1816) (w 0x275407b87650c06 0x114031872f0042 0x272a022c021006a 0x151c5cf84ef09a2)) (q (w 0xd404c802c80c7 0x2e144c0402d8042 0x2134031858f0a3a 0x3dc39588cd0caa) (w 0x84022802d105a 0x67c42a402d806a 0x98445e890b004e 0xb445e890b0042)))) (q (q (w 0xb6c14082aa804f 0x22f403e8026808b 0x64c48c4027805a 0x24c40348838805b) (w 0x64c034c8870146 0x9c010806f87fa 0x26454e814880fb 0x16e010805b0a46)) (q (w 0x9c03e80c11432 0x1ed443c8c6a80fb 0x4a44598951004a 0x134c46383fd00f2) (w 0x183430384e10aaa 0x2a1c4bb88bf1182 0x8403e88c50b12 0x25804e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,126448199696408),(2,15089819494550180372486),(3,6980034645),(4,72544072586067930838990873),(5,876630),(6,869289846107152517),(8,14631420108),(9,8191322726769498316852),(10,5756068766865921843224),(11,1134992878205313048),(12,9798992004),(14,1040411787265081384),(15,1260136400722486254623276971787214720883376134),(16,15436677160),(17,8560081975006121230376),(18,1035933473116168232),(19,1035946124680536104),(20,70126220951341722898841734),(21,328789163828887559),(22,123159664312385),(23,15435571252),(24,118761685491865),(25,12953264180),(26,1035951074027503656),(28,8191327264457408847924),(29,554003234286264358),(30,5111761501465224981105808101122088),(32,125906698272808),(33,132506184548448),(34,2535578529251208416403032958664724),(35,123155772080193),(36,3726625152293264719880),(38,623989487025315002713406971989),(39,70126146709437536547545113),(40,10133970996),(41,10470228033),(42,122060220711059),(43,574474001738252496559116836999),(45,8486515701480564465704),(48,508963388110790697),(49,4564089395306169243651032155160596),(51,15033630804),(52,554661818673357453522995945512),(53,532532),(54,123705259687960),(55,67707742010153040179798056),(56,1031386441974095889),(58,123709420339286),(59,123709420601360),(61,9297848144166682435708),(64,689131016530862120),(65,972895730502148244),(66,110510113611816),(67,7231862353554964619397),(68,79723788017704),(70,1013428123926437928),(71,8523368657784315101337),(72,110510113595432),(73,84122371432488),(75,110510650499112),(76,110511187370024),(77,4612194980716322824244),(78,7379382251952721133609),(79,1085494518219350169),(81,123159664861280),(86,3910998008641085620268),(87,93546427826572506037128848040828197957398311920304132),(90,131955825385625),(91,563009333559205917),(92,15504023604),(93,15101247612),(94,138553565610048),(96,15100207189),(97,123705259688001),(102,15033565249),(103,262470492295739760873408970758),(104,105561505751093),(105,1260133678131243885693762707725487688963866677),(106,869298643139797032),(107,4169459613796873543697),(108,8052379083746471807875246555832326),(109,15033630785),(110,127008761307271),(111,123705327018116),(112,1044926384022028328),(113,105013562023960),(114,8855468597903289122856),(116,4612176957519572533273),(117,39881687938962874232869607093012586576),(118,126458937524288),(120,4612122914324849532953),(121,6383280597668063223860),(122,2535581006341209021044480258056212),(124,7933050320630641475750),(127,37782769240641387679522869),(130,84122639949876),(131,1080950232232017972),(133,86321931657268),(134,84122639835188),(135,86321663090740),(136,563001636575420442),(139,8322211925),(141,69823399088004176815374468),(142,986394433817002141),(143,277331515718263861816842534956),(144,12819341489),(146,18777495630917637206067979594068467732),(147,106113140842536),(151,118206560108584),(152,1044926383082504232),(154,12550766758),(155,468412297619251205),(158,62128246136873),(161,968384431072116871),(162,13422321705),(163,1040449723369201704),(165,123155772538945),(166,5460799257900634308660),(167,7969700589106730508421),(168,131956362371276),(170,117660629925940),(172,9334975825542240157836),(173,4353900032386247565359),(174,80273342496821),(177,7932757550916841308200),(180,4021858611570007154696),(186,60451899353941948777611288),(190,495452590436827177),(193,62129319895125),(202,548888),(205,4612140935321771057205),(206,563009331411722276),(208,37783101295547712356753461),(211,8295763047532366175352370523185173),(212,8302012209405925302312),(213,123152819290176),(215,132506184777824),(216,67704458093397200521732113),(219,8302034753247283585169),(222,60482389106810409663770859335569694761),(223,35667370430758769427865607),(224,7084301905715446415400),(226,702645110458195989),(227,95118829191208),(228,95118829854760),(229,125905692565544),(230,90718635196456),(231,8855446079905756684384),(232,125905155432488),(233,95118292983860),(234,170159960956102634316874932858566620643334),(235,923324245542609030),(236,125905155432500),(237,604184865318429929678664278057),(238,309519165997544756919495245870),(239,8523364120095532040232),(240,563017030140936269),(242,123710025072726),(245,1085494519158989007),(246,619027447788554420687454470192),(247,11745419304),(248,15100182592),(249,8486466154185397805128),(250,139099831173160),(251,15503515688),(252,689118917004001308),(256,1035923583015108649),(257,118207298977924),(258,70126220964803586600640577),(259,7896075727001489162325),(265,117655261069376),(266,279808000370424893023302664236),(267,8301940153461960220805),(268,126455716831369),(269,4612194981816908029993),(270,106113073643617),(271,8264825944947502260245),(272,71335183677927803335647314),(273,42041906573284950277145126338453741632),(275,1044931881714614312),(276,8855301943827497320489),(277,436896998315434009),(278,1044931881714384936),(279,8302034751047588880529),(282,64987179291706597158600849),(283,8707655931444088373309),(284,12885590068),(285,1080981565830135893),(286,1040450275608486089),(290,3726625148993387438100),(292,963854438668697652),(294,12483674284),(297,981902929958609095),(298,1099002567986626732),(301,9335047910077265846336),(302,106115556081704),(306,34155954856774809093218318),(308,1031404588010340454),(309,604184865318429917035959107732),(312,8560140528398481260584),(316,37783101295547710209122345),(317,1080982121559040052),(318,4612068862333228113973),(319,62871116241408038460784692),(320,33853944789819433645621292),(323,138548934877277),(326,117657945514070),(327,123154966773825),(328,16040190086),(336,70126147069782688925884552),(338,34156213156219589218418733),(341,563009331411722260),(342,1040455223410835657),(345,106114751766568),(347,53332488609865),(348,1044931881580167208),(350,106114751537192),(351,8560194564996805632040),(355,128108608659496),(356,128108474212392),(357,20771479608894108053220108665159532580),(358,470462553483873065505227350052),(360,1080992018976014377),(361,4612140935321771122740),(362,1098981675117879348),(365,68723436593172),(368,1466420),(369,132506789404712),(370,128108608430120),(373,125905154768936),(382,414377899861377029),(384,103365100077108),(385,619039843300095640392799936662),(386,1080992019110232105),(387,1080992019110461481),(388,9002857882567748780084),(389,12751913012),(390,1013431976379170969),(391,8560194578740835033128),(400,72846304058932653953048658),(402,131948912312384),(404,131951596798017),(405,1080973871396167761),(406,131956026753228),(407,9297717494691874013209),(410,118209245290548),(413,73753035317191153793925269),(414,508942496181952557),(419,2150098844208105591414070947512326),(421,125904349462568),(423,69823657405493597388873878),(424,72846562326921515114274992),(425,563009333223759925),(426,1044962122311188520),(427,106115557081245),(428,9002853371271070253108),(429,869291496784101533),(430,139100905914525),(431,68916151280405058473689108),(432,454917993894682649),(433,5111786259963521042465204519362713),(435,103915459944500),(437,3800484189481346703401),(439,68723436593188),(441,7674714831655569309836),(442,4612194980714175078420),(447,1080989267847356468),(448,12953575596),(449,127006546477231),(451,70126146709430938135601177),(459,132503634845736),(460,4612172460519162650677),(461,262474421489161483201370275844),(462,4868332968512300235693847414374533),(463,38219808106126034894552213647671869585),(465,127006546477096),(466,116008275722372),(467,132506184319040),(474,972881983385518212),(478,7969916788280344584325),(480,70126146709437536547643445),(481,112163609419908),(482,563000534983155748),(483,35667149065323534828773383),(485,12483657775),(489,1080987620459790493),(491,1040449174620020776),(494,118210453102632),(495,109414159106183),(496,8855509135252101005502),(498,1044962122311262409),(500,67793163363561775000773786327532978220),(503,139103254544480),(506,1035946121661300777),(507,1035948325315731656),(508,138554573168781),(509,574473699433001609407595872390),(512,1080982121021997108),(519,508966138500735024),(521,68010268689594547875405981),(522,986406529921523862),(524,436895897461628957),(525,11543953448),(526,125904013918248),(527,8892371098198369665120),(529,1085494515601571880),(530,454892702644117542),(531,12953264275),(534,1008864047334326313),(535,557140121105163047491668779158),(536,69521647351997886754103337),(537,8412399899736201928725),(538,123154966773785),(539,5111771407403501709985382984646788),(540,3689691127350883926025),(541,106115557081140),(543,105563317608512),(544,105563586043968),(545,14647097636781151133702),(546,9335097462319832473640),(548,126454038577249),(551,5704802357),(554,18777536198221792527885992874081648684),(556,68727664648261),(563,170159960956075394195327871815983623929897),(567,84122774044758),(583,1080995317645107374),(586,968387732090044559),(587,14647043593583743614985),(601,139103254085696),(624,16913186940),(625,7121222419309793493125),(638,51682885550102),(641,118210252030105),(642,4612194978517903646793),(646,8265145763751085457574),(659,46733271146501),(660,9224453027224081776827),(671,122608030015634),(677,1040455223410811033),(679,4685796217515883806402185171337264),(684,1040437073750261812),(687,941349636483694696),(690,139104327958592),(692,1139542661952815261),(698,69520614221782105506062385),(708,123709420994624),(719,16979329088),(731,8264848494286016135264),(733,73752924452052736723288116),(734,563003283292266521),(735,1040457422434017446),(739,1044962119895056550),(741,32039153918680209994088487),(747,1062977070777794724),(750,60480052568102),(753,138553565610009),(758,901254202544546668358113001492),(759,563017030140862524),(760,37480722248663321169739820),(762,116004181540884),(767,127558852731087),(782,33853944789817235360546820),(788,72544072572557683256926340),(804,1013422626637512837),(806,562985691710398512),(810,68725181423645),(822,8302034753246343667857),(823,13429788191944442740780),(824,562996686692261913),(830,131404391637142),(831,1135039063399170220),(838,1648378493358686254),(841,131955824976004),(844,1080969473349263401),(846,1080995317645164718),(852,8560320698774203703348),(859,132506655170726),(880,16980549684),(881,16443547700),(886,39881525674734889878969593107135848598),(891,109407246131222),(894,139103657705574),(898,563017579627978772),(903,20605326119329653072569700807524859948),(907,4612194980717128228937),(913,105563585773593),(914,12953116724),(922,81917643235378),(926,7674773355910401163398),(927,16845750444),(929,131954348261448),(930,414377898519330836),(931,1751958533056086060),(932,3136275284443231625238),(933,1842008532686258180),(942,131951596798049),(943,109411675840564),(946,131956832239721),(948,137999716352052),(954,16174252096),(955,4169401049959085973511),(956,127558852845743),(957,9335083938325132976273),(958,562979093835259945),(961,1783483730447679532),(965,277330607695589446404865884176),(969,414377898989232148),(970,1040455223679312073),(971,120410953269398),(972,9003096602489420095684),(973,307041168638452088749129302044),(975,127558852591791),(976,3350847),(979,2150098845719447346883892655210500),(981,127006546428054),(982,30225949719762040749342724),(983,3800484189480675614761),(985,414377898519330841),(987,1062977070776754213),(988,14942340130748496445506),(990,14610298737421724516418),(991,103915527053364),(992,623995533130310267332200071364),(994,123709420699676),(996,1135039062928752745),(997,139100905914420),(998,11946786966),(999,454910297112125460),(1002,106115355779217),(1004,4169459609948582707241),(1012,1013429776952729733),(1016,900800198816596040),(1018,968378385436033177),(1024,1035908187637710950),(1027,4612194980715517452305),(1029,126458938441830),(1038,13429734148748914237484),(1039,137454927200428),(1043,59380540940324),(1045,170161456479584663999728471862468642512942),(1047,3726571094802407170056),(1056,70125999554385140944257157),(1059,1085494519158989001),(1061,138546787024920),(1071,12952928328),(1075,307042076661112988414421516332),(1076,563012082607079492),(1085,70126110225834137407889544),(1086,123314344747336099095494722),(1087,15235268758),(1088,67103426737417438858125462),(1104,309519165997544756919897989124),(1105,4612194980716792684617),(1106,623986464415239727803475075113),(1107,972861642084851825),(1108,4612194982366663901220),(1111,671110017394835484),(1112,20771337592412197324946041076980236332),(1124,531478088451285014),(1132,3837377668281373466665),(1138,2150098844208105591415719610859524),(1140,32039928803546089866297350),(1141,1035953268822188056),(1142,1071983720276877513),(1143,8523395679932774531204),(1146,906206264896267624863316426793),(1168,37782769240641387679481908),(1186,8523395679382079217814),(1188,8302030241950000717958),(1189,104466155356310),(1195,563012081533165641),(1197,102815881281686),(1199,1071984270166614182),(1201,51682885394454),(1204,13540387581146570522690),(1207,977365238222078024),(1208,2515281263158786803703400460992540),(1210,936857034120347781),(1211,139102583783488),(1213,123709487784083),(1222,262470492037476332793191841836),(1224,968384434159108228),(1225,14161526950),(1227,797194311400996900),(1229,8560262140434176327816),(1230,1044962122310688903),(1234,1564844),(1236,14161330326),(1239,574473393843658247406673633301),(1244,6493961058811382923397),(1245,972888030699503761),(1246,106115489980583),(1247,972863841443577989),(1249,37783101295547712356712501),(1250,743151116342337574),(1252,2150190453584585897409895756611588),(1256,4949502224636011730346007116497096),(1258,1080990364607520792),(1259,1035953271506542656),(1265,1080990364875956252),(1266,3837377660034230853670),(1267,4169419053361002782758),(1268,106115556941876),(1269,1080990367291875392),(1272,436895898602479645),(1273,90713266470932),(1274,1080989267780247616),(1275,8412616123095850721344),(1281,8855464086055177527368),(1284,134153036398644),(1289,68725584339004),(1290,12953239604),(1291,4169401049959085973512),(1292,117657945423937),(1293,563000535318700052),(1294,4612100396326712680473),(1297,563009333223923732),(1302,68725651431484),(1305,4169419070955336572998),(1306,1044958823038181577),(1307,382843355278901268),(1321,563000534983155732),(1322,1040437078246555688),(1323,4868332964281059952613237246247048),(1324,7674534665130284777605),(1327,81915294171144),(1328,563017031214735452),(1329,563017031214342189),(1336,13825794191),(1337,4169292949822187552793),(1341,1044962122512515238),(1347,117660629925952),(1348,1031422181739896884),(1351,37783470270965980770877486),(1359,11141300276),(1363,963853893275656326),(1364,137453853048943),(1367,20771479616326887109168025268530839593),(1369,12953469094),(1371,131948912115776),(1373,126457259827241),(1374,170159960956102633712411874417619782402077),(1378,51682885672982),(1379,1071983720276738214),(1384,1013428677844189334),(1388,131956697014313),(1391,16040476847),(1393,4353927054535982620710),(1395,1013428677844287638),(1402,792725353370058887),(1408,50583239294995),(1409,9298185943824139460677),(1415,131956697792617),(1417,53332488618047),(1426,62128246136905),(1427,4612140932571314167849),(1428,563009333559468052),(1432,4612172464368527310884),(1438,752191854459879465),(1449,563012082607030355),(1452,1139544861311647922),(1453,7674750854955835465861),(1455,1044962122311327879),(1456,36876591371251481760538674),(1464,12953551024),(1465,37783101295547713162223652),(1467,106114818867350),(1469,68725651243067),(1473,4612194960923569856553),(1474,8302034753247350694033),(1478,121508518387858),(1480,68725651152941),(1482,68725651284027),(1490,4169432590551519699012),(1495,4169432557562143907857),(1496,8322416704),(1500,1085494518957662409),(1502,3837283095438648746009),(1507,76171551048213166906933438),(1508,563017029335531597),(1509,1085495069048881318),(1514,999917328870744217),(1520,8892371097102147199126),(1521,130857119236286),(1526,7121280961706701455496),(1529,1787965337627713540),(1533,4949492321115697447272464794386473),(1535,999917328065257639),(1541,999917878962102407),(1543,8117490733720443977873),(1547,562996688168656921),(1555,936845489248256133),(1556,14429765779),(1558,85770296369245),(1560,120411020517574),(1562,454914145603756037),(1563,549702806031294986360667471910),(1571,1013422626637553797),(1572,37783101295547711215902773),(1573,999917878962176153),(1582,508942496182009897),(1583,130856783429798),(1585,84122774044756),(1587,4612194960922965811241),(1588,12953469078),(1591,328801260268757017),(1592,1751958533525987372),(1596,707149264204210309),(1600,1044962122311213191),(1601,10201235521),(1605,4169432575156343218193),(1612,508966138433806372),(1613,4612194980714980483113),(1617,68725986992195),(1620,563003285440069692),(1625,7342313103625336520777),(1627,123707944042560),(1632,123158255337568),(1634,8265105199464843477137),(1650,1139544861982818492),(1653,4169459613797343305769),(1655,16443228326),(1662,131957436235919),(1663,120411020517526),(1666,12953370774),(1671,9335178535360133562461),(1673,72846562344937562689806512),(1678,70125630574459423940616337),(1686,617050328923709508),(1688,123709488152729),(1692,3837377684775725768740),(1694,1013428127752831126),(1696,12953452605),(1707,68726725025851),(1708,999917878961815702),(1712,7896107245602079424593),(1713,1071984270166507670),(1724,122060287959187),(1734,7933005259342915731601),(1743,68726725238869),(1746,563003285440184340),(1752,4612194981816908292169),(1755,118209446723737),(1757,508966138500735047),(1760,508967238012370989),(1762,4501284810151336255514),(1774,468400752277233669),(1794,132506655170758),(1799,14610330271413866733609),(1800,13429788191944442880044),(1801,119688268305299409180672066),(1802,97868078956694),(1808,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080943 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f403cc1931215 0x22f205fc02500fb 0x2fc013802500b6 0x9601288bd1906) (w 0xc4416a81ef0f95 0x7d43e689a50d26 0x19c2013c6e105c2 0x2fe42c805b868a)) (q (w 0x21ea094c02500d5 0x14841a580830ebe 0x4140e0412d8132 0x14840418db7021a) (w 0xecc5d2410585c2 0x4ee0738b288273 0x1c01a802d150d 0x163c01c8d30806b))) (q (q (w 0x28d434e8be28073 0x7bc2c782c90d52 0xae20a4c2e10622 0xb2402081490242) (w 0x1152090c1cd0122 0x1ab20a4c54d0e0e 0x54e6cf840f1162 0x4bc6bc81210031)) (q (w 0x1efa00cc51d0b1e 0x1da4180881f15be 0x486170810703a6 0x213460b856116a5) (w 0x58c46181cd0242 0x4bc6bc8019105a 0x14742c783fd020a 0x9c09488cd0d3e)))) (q (q (q (w 0x8401a80250d3e 0x943948026820b 0x1cbc01c884282c3 0x67e01080250a3a) (w 0x35e40b181cd0241 0x253402d8863025e 0x14742c783fd1196 0x4140b0819f0e5e)) (q (w 0xd601a80250042 0x10413881ef0f7d 0x41617082c905d6 0xd6012803502a9) (w 0x556012827b0041 0x39634f80e50ec9 0x2754072819713c5 0x9434f89eb02aa))) (q (q (w 0x41447540e5806a 0x8401a8603025a 0x4b40a54155804a 0x8401a860302aa) (w 0x4b4416414b804a 0x180c01280210296 0x694497412d806a 0x28b46d2414b93d6)) (q (w 0xcc407381558aaa 0x23344eb8041083a 0x52c39481291182 0xd401280e5025a) (w 0x1cbc00c876481cb 0x3940108035004a 0x1bf430689228033 0x41422040e58002))))) (q (q (q (q (w 0x8409488c113ae 0x1d2012c035004a 0x94060880b0c1a 0x22f200cc0350032) (w 0x211200cc0190252 0x6444014025831a 0x1cfc058832c806b 0xbd459440758df2)) (q (w 0x270c32e810596e6 0x2462094c8451076 0x2112096c9290306 0x4d41e54015802a) (w 0x175c0f185cb0396 0x85432d85e90bce 0x1b0426a84590e12 0xce41a483a90d7a))) (q (q (w 0x15540aa84f51b4a 0x1a0c0df41358dca 0x198445086bb0f5a 0x32a450987110e1a) (w 0xaf41ca414b8aaa 0x52c198803502ab 0x1b9409a80ef01fa 0x1d0c0ca883d108a)) (q (w 0x2c0c685b5070a 0x8b20a5c72d09ee 0xaf404b815501aa 0x52c41c8435012f) (w 0xb2405a838507fa 0x196c594832e81ab 0x1e4c27a83a90bae 0x52e14387450366)))) (q (q (q (w 0x52c42c86551261 0x3540e2872d002a 0x6416480b5071a 0x68c40d40158042) (w 0x1d0c3068385012e 0xb2405a89d507fa 0x278c32a87c881ab 0x183449480d50e5a)) (q (w 0xff400c8743002a 0x2d401040158042 0x1d940c6812881ab 0x1c145b0414b8e5a) (w 0x209c51189c305de 0x1b942d7865d10d2 0x24a410f8931124e 0x3543b2872d0296))) (q (q (w 0x841fe8743002a 0x5600c87330032 0x138401e80e70269 0x109c093872d02ba) (w 0x1d0c096844f0132 0x247448f83fd0032 0x841648015000e 0x52e39684e081ab)) (q (w 0x35441b80f7026a 0x1d0c096844f0592 0x247c01083fd0032 0x35600a8007123a) (w 0x1c4435e82f509dd 0x81c530865d16e6 0x246c0a58135800e 0x54096800701aa)))))) (q (q (q (q (q (w 0x841fe80190e86 0x4fc159841a81ab 0xefc01e82b907f6 0x49c400803d83a2) (w 0x275209fc099084e 0x39448e813f0456 0x354301860d0eca 0xff400c8743025a)) (q (w 0x6439980150042 0xcc0c38824802b 0x3960c0885a81ab 0x940728b531b49) (w 0x64019828701aa 0x1a1457140d581ce 0x1584338834d157a 0x24c449388590dca))) (q (q (w 0x43c06a89291072 0x7340f1837f0602 0x100400583110082 0xe14170825d004e) (w 0xcc01083fd0e86 0x1ccc27b8019002a 0x97402040d58032 0x39600c80150083)) (q (w 0x30d405782570e21 0x1384103865d16e6 0x177434286830e5a 0xe14170831103c6) (w 0x20dc48d85af0272 0x1c46b891f123a 0x1ccc09680e50eca 0x1d0c00a803301aa)))) (q (q (q (w 0x5601083fd0032 0x25c057c1911029 0xe1400a890b0042 0xf40ae40978032) (w 0x109c09380b50e5a 0x245a01ec2c90132 0xf441a85bd0e5a 0x54485809710aa)) (q (w 0x1ccc01082c90032 0xaf45ad403d8032 0x26fc2108191102a 0x8404c890b012e) (w 0x54213812702ba 0x26ec05740978032 0x2da06ac5210256 0x215439689170cba))) (q (q (w 0xff400c8743012e 0x242c01e890d0042 0x63441a403d802a 0x54485803d012f) (w 0x22ba01ec0190e66 0x32640d983010332 0x20d439689170cba 0x2de48687250066)) (q (w 0x10405b87331215 0x54487803d04ba 0x6401083fd0e86 0xd7a00ac0190e62) (w 0x6607d84190aae 0x22ec46180ff1199 0x17f41f982908043 0x219a01eca710bf6))))) (q (q (q (q (w 0x28c41c404181a6 0x232c3128a868147 0x77c09840b79176 0x16cc5af81f70256) (w 0xe7440c40e5858e 0x28cc2b4801d0956 0x23ec1e483ed07e6 0x1bb40fb8c29125e)) (q (w 0x6840c2893110b2 0xc5c36c89270102 0x36dc07289a91852 0x20e449781cf0256) (w 0x49e00a81f70326 0x1b644618cb30dd9 0x36dc07283171352 0x230441684a70256))) (q (q (w 0x7dc09388bb1196 0x1b6c07c4127802a 0x1b7c22289a504aa 0xb1c53d87790b66) (w 0xe1c49840f983ee 0x5416380f9034a 0x1f4424b8048827f 0x135c26a856312e2)) (q (w 0xebc3e7813909ea 0x24bc49383610342 0x65c22781a511f6 0x13dc005813f161e) (w 0x634460404981ee 0x28a024c1270092 0x2c9449741278326 0x49c0c688fb1232)))) (q (q (q (w 0x9a2024c049016e 0xba412a85150352 0x177c18c86cf0db6 0x2d7c3bc858f03ee) (w 0x8a05bc5b3058e 0x74404485ab0abe 0x200c05b86930a12 0x1894412894901ae)) (q (w 0x20cc421865501c6 0x3e4072858f108a 0x1a045af85ff14f6 0x16cc0fb82c70bf6) (w 0x8e02480150316 0x20ea036c08d00d9 0x1b41a089c3011a 0x147c0958d5880db))) (q (q (w 0x22403688428113 0x62c58781f70b1e 0x8e02480150046 0x8c036c0091059) (w 0x7dc024858f0112 0x1640984023802a 0xb1c53d8029133a 0x54046c1f70b66)) (q (w 0x246c0d080ba816f 0x23e44918625016e 0x12406080230b12 0x8f44cd832c8047) (w 0xb9404c85211862 0x2de06d804987ce 0x12405b843f1181 0x8a024c0150046))))))) (q (q (q (q (q (q (w 0x171a037c04900de 0xafc116825f134a 0x2660fb82e50132 0x27d4466804f105a) (w 0x1bc4608a8712ee 0x5401182e50092 0x137c02b83a48093 0xf9c1568ad11082)) (q (w 0x8a027c51d0f2a 0x13c50c80150132 0x30400a802305ca 0x12402785890092) (w 0x8e00a802305ca 0x36da024c1f70d6d 0x1a3c02bc1f712be 0x2112037c01505c6))) (q (q (w 0xc62037c06f0e52 0x17ec4af8be30a22 0x7dc02b80e31796 0x8c171868f00de) (w 0x12400a4057802a 0x4cc0c681ae8093 0x1ada02bc02300ae 0x1ca4270406f94aa)) (q (w 0x2ee17183c0816f 0xe2404083970845 0x257c6b183110246 0x20634782e303ee) (w 0x20cc219861f000d 0x286c05d8081106e 0x2dc00a80f10aaa 0x12430f89268103)))) (q (q (q (w 0x20447d8919000e 0x10ca024c0570046 0x2ec50d80990336 0xff405b80690aaa) (w 0x15c01180150092 0x187c03788c28093 0x8ac41640699176 0x230403488bf0132)) (q (w 0x8c02b8049150e 0x8e011872f002a 0xe140fb85030439 0x8c6608023002a) (w 0x210c38b883a8093 0x15e163818d1066 0x95415981c9044d 0x7402b895f0d2e))) (q (q (w 0x140c67789930db2 0x7dc1d183dd1852 0x1240118015070a 0xbe419881548093) (w 0x20e410f81891032 0x7dc1d1850305ae 0x8c00a8049070a 0x15e1c68bb08093)) (q (w 0x23f450181051385 0x1b641aa4069920a 0xb941f3806f8746 0x12601180150092) (w 0x206024814b0045 0x1c48d88a311f1 0xa205dc603058e 0xe1418b806f00b2))))) (q (q (q (q (w 0xa61d186d903ee 0xa430180bb0475 0x8b2014c023002a 0x7412a80910566) (w 0xba44af83eb0d2e 0x1bc67789930db2 0xb941c281f70746 0x8c00a85550052)) (q (w 0x44c37b83548053 0x1c18b86d90c06 0x24641c281f70746 0x12401180150052) (w 0x1ccc01187310102 0xb9402740238046 0x23340d289308053 0x9e01180271096))) (q (q (w 0x230a024c2e1028d 0x1ac027c8bb0e2e 0x1be05f88c080b3 0x164465805b10c5) (w 0x269407181d300de 0x30a40978311003a 0x12417081f70172 0x9e0138023002a)) (q (w 0x4bc188830f0039 0xb9417081f71852 0x9e0118015004e 0x1b2c0e682711411) (w 0x30a409785fb003a 0x1a3c17182e103ee 0x9e0118015004e 0x16625383af0a9d)))) (q (q (q (w 0x7dc0fa89a50621 0x8c00a84e105c2 0x214553406f804e 0x71c13880e10602) (w 0x26418a8311134a 0x20617282e103ee 0x155432e813b0299 0x230c16988ba810b)) (q (w 0x1bc0c980b90102 0x1be0138023002a 0x249c30f808111f5 0x1bc48c80070172) (w 0x9e0118015004e 0x9c037c2e10745 0x2e2013c0150046 0x2692048c0150046))) (q (q (w 0xc54188810701e6 0x208c17081f7025e 0x212c0cb8c8b10ca 0x253446689071606) (w 0x1cac0148091161e 0x2ee00a8023004e 0x214c42d809b10c5 0x38c0e9800900b6)) (q (w 0x124188801d134a 0xb840fb8c29025e 0x9c01180910052 0x9a004c0bb002a) (w 0x26c47c401d8e56 0x5405c80811236 0x138401380c10046 0x3040048923003a)))))) (q (q (q (q (q (w 0x1bc013872f004e 0x1f4004c0150046 0x8e0c988bc803b 0xe140fb850307ad) (w 0x7600e8015004f 0x242c00e8009012d 0x163c044401d8012 0x126395801c8053)) (q (w 0x24c04380df0281 0xaac40a81b301ce 0x197440388a90752 0x16e1a086251892) (w 0xaac1a9815f0f89 0x234486865d00b6 0x23dc0148049122e 0x740138099117a))) (q (q (w 0x540fb8009122a 0x740c581f0804f 0x1cbc0048027106a 0x14445e401d803a) (w 0xb840fb806f062a 0x26004801d002a 0x9041c5867d103d 0x1c9c2478bfe802b)) (q (w 0xe7a00ec3170626 0x76c2eb86d704be 0x19e438c856f0786 0x541ae801d134a) (w 0x5f2013c6df0dea 0x5a415284030d86 0x33ac35384a30be2 0xde41bd87270d02)))) (q (q (q (w 0xaa437a86ff06ee 0x13bc01580048053 0x13540f387eb0a8e 0x219c2f8866f0e32) (w 0x1a9c251849d0cb6 0x1ebc15486ff19d6 0x31741998331067a 0x1260f4802a800b)) (q (w 0x1e0c33c8d0f01b1 0x1a043428683103e 0xcf400283310666 0x1ebc37a802918ba) (w 0x2415480490dbe 0x38842218124800b 0xa40da82cc8053 0x1c8438c83310722))) (q (q (w 0x2162028c2a90dea 0x19dc02881850ade 0x142ca8593065a 0x1ebc49386df0092) (w 0x24bc47d812b0552 0x400581931252 0x36c0048abb028a 0x5600a801c800b)) (q (w 0x11e2908031008d 0xb4002819301b6 0x12401440058002 0x36c5c1804711f6) (w 0xaa40968c670682 0x24ac494892f1262 0x24002819311b6 0xa60d382f8800b))))) (q (q (q (q (w 0x384416c831d0fd6 0x37040308b13015a 0x1a0425387af0d4a 0x1bfc39687271176) (w 0x2c313844f0dea 0xa2023c3770002 0x2b443e82d9063a 0x5ec0308b1304ca)) (q (w 0x189c22788bb094e 0xdf43d0887c8053 0x8cc1188b1304ca 0x22ec01484a702f6) (w 0x113c02385770e5a 0x1a92014c0010016 0x1bd432d86791552 0x3ac2758d2c808f))) (q (q (w 0x904198881f05f2 0x1bd42a3822319ca 0x882028c8bb094e 0xbdc19381b30d7a) (w 0x1edc27a405b85b2 0x1a6c00e406f85f6 0x9a00ec12b0e4e 0x2940b28b8d001e)) (q (w 0x1bc073801d134a 0x16c19887190ad2 0xb6402885a102e6 0x4ac18286f50636) (w 0x203425380470dbe 0x189c3d788c300e2 0x3e00288bb0012 0xd1a00ec3d50eed)))) (q (q (q (w 0x3c42680fb066e 0x742538061089e 0x3e00480051176 0x110c09281870f35) (w 0x18400e800f0f06 0x113c37f88bb094e 0x1401480010016 0x2aa46e0400f8012)) (q (w 0x22ec00784a7049e 0x1431386f50e5a 0x6f4203400f8012 0x69c275801f0fd6) (w 0xb6409282f701de 0x7e00e84a70466 0x21f2013c2150e1d 0x370417f8683034e))) (q (q (w 0xcc400f8027036a 0x152436f867719ca 0x96c03085a11186 0x22ec42684a70f5e) (w 0x61c00884510e5a 0x3c2bb85950b26 0x189c22786ff000a 0x3e000800b0012)) (q (w 0x3c00fc72d087d 0xa2c70a400f800a 0x5b41b6835d103e 0x55c12d81d70152) (w 0xf8c4f88529109a 0x1b6c26883a504a6 0x2f5428c8d791816 0x4ac2908cff0dea)))))))) (q (q (q (q (q (q (q (w 0x1304183842a804f 0x203404a82350ef6 0x61c0c88011109a 0x4ac67f80270b2a) (w 0x1cb4004843f0a42 0x2312007c005001e 0x3e002800f0e5a 0x3c013c72d117d)) (q (w 0x142b280050002 0x15ec06c87bc8003 0x14144ab801d056e 0x3692007c555089e) (w 0x363428b80e709a2 0x3c45d8521046a 0x10fc0958191101a 0x22fc4668655109a))) (q (q (w 0x2c0008005118a 0xcea00ec009027a 0x1b3c0a080e713e6 0x208c43f807b05ae) (w 0xe14095842718d2 0x63449d884500e2 0x4f400587af001e 0x1b3c0ed40298012)) (q (w 0x4ac634887f18f2 0x214c4198813009a 0xe1432a818d0322 0xc14014890700d2) (w 0x7400486270002 0xc44dd88048053 0x6440c385210256 0x105c06440518052)))) (q (q (q (w 0x16e67f84150f2e 0x16c349808b1371 0x14a439387d519fa 0x317a02dc3850df2) (w 0xe140628cfd14e2 0x15420b8d7880c3 0x1a6045807f0406 0x4405384c100c1)) (q (w 0x2945bb405b80b6 0x125444080c50db6 0x12e4223843d070a 0x33f403a881e80c3) (w 0x2845ad80c50586 0x10f425c80610d26 0x1f5202dc06900b6 0x3140658a711296))) (q (q (w 0x29c410c80c680c3 0x1fc10182e90632 0x1861c280610116 0x1444037c5070779) (w 0x29c030c0610d26 0x164c2d080110932 0x200c02d85770b2a 0x15540c68191002e)) (q (w 0x40148051004a 0x1f546a04017803a 0x331416b82e70e6a 0x27244cb402998d2) (w 0xcc41a480ef16e2 0x6cc1b783c50e8a 0x11bc00d83bf010e 0x20dc0f988170052))))) (q (q (q (q (w 0x113c0c6800f0322 0x246c32a88570aaa 0x2409e86270436 0x2c000801709c2) (w 0x3e00e8009027a 0x23fc00a85770a09 0x4ac63480b50daa 0x24744a18449070a)) (q (w 0x4f4000801d001e 0x3bc580400f8012 0x11c401b8166802f 0x1f0429f81db07f2) (w 0x1342e980150bb2 0x21fc36a86cf05ce 0xe14095842718d2 0xff418288cb0eba))) (q (q (w 0x1c109865510c6 0x44a680ff1272 0x2adc00489410c2a 0xdca000c00f000a) (w 0x27440d88819014e 0xc405a896f060a 0x195410d8859124e 0x1cb40088a711262)) (q (w 0xb9c00a85950b26 0x31a443f86d50d9e 0x4b40c1812b0a06 0xe140048929125e) (w 0x3e00280011182 0x49407a84670291 0xb6c30a870514c6 0x740ea8a52803b)))) (q (q (q (w 0x7630a87490232 0x4405384c100c1 0x206402d85950b26 0x236c00e88fb0312) (w 0x87c41c88c11256 0x12cc498865510b2 0x24a4497812d001e 0x60008009000a)) (q (w 0x53c002c22f086d 0x219449d80711046 0xc1448381850f5e 0x311c0c28864801f) (w 0x3c4c88253006f 0x137439988cd0a3e 0xc3409586cd0dae 0x1cac4bd858f1a62))) (q (q (w 0x802007c0010012 0xf7c39383190516 0x424002880c809b 0xc1445d826b00e2) (w 0x55c42688c30826 0xddc1c489a51706 0x1b6c36b84dd009a 0xc3409586d30d9a)) (q (w 0x147c4bd858f1a62 0x86c32a80010e56 0x43998009001e 0x40618cb6800b) (w 0x6dc419400f800a 0x11dc67583d3093a 0x200c33081dd042a 0xdec0c5805302a6)))))) (q (q (q (q (q (w 0x284c154818f06f2 0x163c1a08c671706 0x14740318b8480a3 0x62400e880d1176) (w 0x3dc32a884d089e 0x163c0078051105a 0x2c22780090c2a 0x1600280010182)) (q (w 0x1600287330001 0x104c1c885751041 0xddc4d28341031e 0x1ccc02688631196) (w 0x1b4c36d84dd0caa 0x34c4186812b129a 0xc92007c58f0e56 0x3c2cc801d8652))) (q (q (w 0x160008009000a 0xddc5c1872b1285 0x1b6c399804d118a 0x34c4186812b0da6) (w 0x20f2007c9410b1e 0x24000800f0316 0x1400080ed000a 0x19b424e88f8800b)) (q (w 0x11dc34183d319d6 0xde403b815303ba 0x247c46b818f06f6 0x1ccc45f82a90c2a) (w 0x202c50980c11246 0xeec0f9400f8012 0x29c32d849d08ea 0x54c0ee8ceb0986)))) (q (q (q (w 0xdec1bc821500ee 0x7941e98451031e 0x1f14509800f0b22 0xd046338b831236) (w 0x1cac27088a50caa 0x202c30a891f11ae 0x248c39988bf0552 0x2400280010182)) (q (w 0x30439988bf1432 0x772000c0050002 0x151c1e9835308ee 0xde40c780770cda) (w 0x3712002cb8306f6 0xa640ee8a8f0672 0x19450b804b0422 0x1ef43f980d911ea))) (q (q (w 0x2c4c2bd81730f72 0x14144ab844f056e 0xc62007c627094e 0x339436686cf0606) (w 0x15a41ae804b8cb6 0x1a0434a86970d4e 0x6141bb885907c2 0x1cb437a862718ba)) (q (w 0x1a9a028c0090552 0x1bd41f086810096 0xfcc3cb404b8e5a 0x5ac2db810302ae) (w 0xe244d280a502de 0x592025c12b0096 0x16cc5c680dd0b6e 0xb4402a8389014a))))) (q (q (q (q (w 0x17fc1f683e1103e 0x33402585690d2a 0x144198833f10b2 0x4ac31380010326) (w 0x24154872d0dea 0x230c4fb88d88097 0xadc2bd804080a3 0x16d436f82230b42)) (q (w 0x10632d84a7089e 0x34e40f185ad00b1 0x10446181bb13ce 0xf8440f838b049e) (w 0x177c3ec86ad0d02 0x1cb446084a70dea 0x1a5c02086a480b3 0x129c37a85df0d02))) (q (q (w 0x15ec069896880b7 0x1a942d082b70d1a 0xf841c580410446 0x177c36f804700b6) (w 0x230425386f5089e 0xf452b40418e5a 0x103442685ad00ba 0x640dd8d390bfe)) (q (w 0x10446182d113ee 0xa4c14c86990546 0x24313800100b2 0x230425384f70016) (w 0x2514025872d1176 0x56200cc0010256 0xb5c17482f901ce 0xd742db816e807b)))) (q (q (q (w 0xf418c81fd03fe 0xddc42c80a70ad2 0x10662e8185019a 0xfcc0ff8ac7124d) (w 0x11e07385b7048a 0x11e0238c0f051d 0x1c74023896f0061 0xcc419f88590ad2)) (q (w 0x13dc00081930082 0x16542c980110256 0x1432018c0090032 0x2d64390822303fa) (w 0x16cc36f86770b42 0x1bd445d8051094e 0x7fc0eb40418aee 0x1042908d8d011e))) (q (q (w 0x1cb440680a7007a 0x16542c980110256 0x106396884c807b 0x7fc29f824312b5) (w 0x29c08181d702d6 0x1cb4198880d181e 0x61c0208569007a 0x2431380010322)) (q (w 0x16542c980110256 0x6600c80310b3e 0x80a018c385069d 0x109c6828c7903fe) (w 0x61c466882310ca 0x6449881930322 0x1cea00cc12b0002 0x3a01ec6ff071a))))))) (q (q (q (q (q (q (w 0x4ac018400f8aaa 0x22ec00788c08063 0x177c4a2803d0062 0x110c472403d8256) (w 0x1941e7840a8083 0x363447d8047893a 0x2634020803f0b6e 0x21641bd83791c42)) (q (w 0x149c50980cd0326 0x113c1a08c671706 0x195427b800b0c4e 0x23c0ff873c8097) (w 0x20340538521012a 0x1fc2028c84d1176 0x7fc538832b09c6 0x109c68287ab016a))) (q (q (w 0x168424c84ad00a2 0x16609585550a0a 0x2ac2db853f02c9 0x1eac0ff82e706ca) (w 0x21642138d0518d2 0x114402580591182 0x15dc2ca85930022 0x4ac00c8655007a)) (q (w 0x2427b80010016 0xce437785ee8033 0x7e00f8024807b 0x2fb2025c0190326) (w 0x80c19680a1023a 0x15603480550542 0x1a5c0ff8a710e3a 0x23b42df862f0d2a)))) (q (q (q (w 0x2094419812907ce 0x6340078035087e 0x189c00085df0326 0x195437f84f70016) (w 0x12e00c804b0012 0x384a02cc01907de 0x2fcc5de84ef093a 0x145400d83c909a2)) (q (w 0x1d2408988ef0a32 0x20e4227852b11f6 0x2ebc40c405b843e 0x78c0ff8a7100aa) (w 0x16fc31786950d2e 0x20e402d83e711da 0x31bc24e80ce80ab 0x383a02dc627177a))) (q (q (w 0x78c1d88a7317e6 0x145c268850d09e2 0x5c4088805b0792 0x1d2408981150232) (w 0x20e4227852b11f6 0x1762bb821f05b6 0x165402e871d11d9 0x36c460838500aa)) (q (w 0x189c27b800b0002 0xdd4493865510b2 0x6410f80591262 0x232a00cc04b0012) (w 0x64497819300ae 0x640c9892e8097 0x2ac0eb816480ab 0xd940ff80110a7e))))) (q (q (q (q (w 0x34142ca859305ce 0xc42138c690f56 0x409580551196 0x64025865510c6) (w 0x6600c892f0eba 0x33fc46680370021 0x163c2a5812b0062 0xd8c3fa40378a3e)) (q (w 0xc3436986db0097 0xdc2c78b8306ee 0x311c42640558012 0x4ac67f80110caa) (w 0xdc28f80550a96 0x1cac28f86290e66 0xde00c858f0002 0x211202ac72b0031))) (q (q (w 0xdc00c80550bc6 0x6dc023883280ab 0x1040ee847707a6 0x62c029880302a6) (w 0x284c1bd83791c42 0x149c326818f089e 0xd04154862718ce 0x642c7838d01a2)) (q (w 0x14e02a80370012 0x402ac73300d9 0xde02980370032 0x44623865510c5) (w 0x25342a5812b19fe 0x1cac2c7851f0c52 0x740008019006e 0x6600c8599006e)))) (q (q (q (w 0x6448c8193004d 0x358200ec009027a 0xf0437581ed0c5e 0x2e0c48d870d06ee) (w 0x15541548c9b0682 0xa4c24c81ec804f 0x345b88a590e7e 0x11bc1ab80b30142)) (q (w 0xa43bc83e51902 0x64447c88170c5e 0x247c2ef8385001e 0x16cc32a88570aaa) (w 0x9c45f81351236 0x2409e86271232 0x64000801d09c2 0x2409e8919051a))) (q (q (w 0x29c39e40018032 0x131c002809503ca 0x11dc01f804711f2 0x1dc0a981dd0082) (w 0x284c1bd83791c42 0x319c3e2864d031e 0x235c31386550a4e 0x13841a082a9123e)) (q (w 0x439988bf0e56 0x286400c8009027a 0x4f40008733117e 0x2ada000c0190012) (w 0x180c3158ad90782 0x3040038117125e 0x2400c80011246 0x7e2002c06b0003)))))) (q (q (q (q (q (w 0x1401988c1030e 0x6606d800f8002 0x167c00c800f003d 0x3c01240198032) (w 0x1cf2007c0191262 0x4341d240198286 0x312c0418d791816 0x42c009401d8a42)) (q (w 0x2a7c0c38201109a 0x4e01983350256 0x7e0c980090002 0x20ec0c38a891049) (w 0x6341708401010a 0x64c00f8025887e 0x6200fc001001e 0x168445d8499012a))) (q (q (w 0x203408580a70a0a 0xcc0c38191109a 0x54401285770aaa 0x40c9801f0b2a) (w 0x740274019801e 0x2aba00fc0330172 0x155459484f50d46 0x7a013c627094e)) (q (w 0x1354013401f8326 0x7a013c49f1b4a 0x7e00c800f0002 0x3c00f806b0049) (w 0xef408d401f8002 0xf9c29080950286 0x39c0c988bb101a 0x14142d084ad004e)))) (q (q (q (w 0x5442bb85550066 0x28540378400804b 0x15dc01a817507ce 0x36c21f818d02a2) (w 0x3c00c801f004a 0x230200cc0090002 0x216200fc03300d6 0x8040c089bd13d2)) (q (w 0x1ac46087251566 0x400f883905c2 0x1cea012c0190012 0x271409040278066) (w 0x6045b888590526 0x2acc1c181e30876 0x1ac46087250802 0x417080271072))) (q (q (w 0x3c37f80090c4e 0x592012c0250032 0x14fc05089e9020e 0x604123881910b2) (w 0x2acc1fa82010312 0x230417087250802 0x9e00f883901b6 0x26c40c83bd11f5)) (q (w 0x249c0c485110a0e 0x54405c8a150802 0x20e406d88c1004e 0x40078025003e) (w 0xe2007c0090032 0x66000800f0a3e 0x17d200fc2830451 0xf241e68d3d019e))))) (q (q (q (q (w 0x5e408a811100b6 0x41c52f803f02e2 0x16ea012c07301ce 0x272013c6e306ce) (w 0x9fc0fd8289184e 0x6cc1ac8309049a 0x16a4539820f0526 0x940138e1503c6)) (q (w 0x230c3718071101a 0x22ec6d882e100e6 0x13dc005882d118a 0x147403580bd0c4e) (w 0x3c39580090032 0xd600787330002 0xb843498a891185 0x2f446288bb1b62))) (q (q (w 0x3c395851d00d6 0x3c39980350002 0x27dc01389a4806b 0x22ec637804d004a) (w 0x4004882d118a 0x13dc005800f0b1e 0x1b6c39983c90032 0x163c57385190da6)) (q (w 0x1cac03580bd006a 0x25d2012c001001e 0xd642eb824d0162 0x3cc371867f0022) (w 0x43c32481d90fd2 0x36c4349880d1186 0x20b446288bb0312 0x2f40128733060a)))) (q (q (q (w 0x2400083f700d6 0xd4007872b0032 0x163c67f842e804b 0x85c00f80c4804f) (w 0x131c079808b0142 0x1a4c0838189101a 0x9c035882d1816 0x401a80250e66)) (q (w 0x64007858f0012 0x640358054803f 0x7e000800f003e 0x20b2012c18b0e45) (w 0x64000802500d6 0x3e00f800f0e66 0x2b9c56886d30099 0x1446540198b1e))) (q (q (w 0xcc3ae401f801e 0x3c000892f003e 0x3c0028324803f 0xa32002c01f0b32) (w 0x1ac09e89190492 0x3e00480050002 0x4f4399806b117d 0x1400780010012)) (q (w 0x7e6ee82fc801f 0x185456c80b91281 0x140078923000e 0x1e4000c0090002) (w 0xe140188014800b 0x3e0958c690daa 0x31e43ea8af502b9 0x30b40578033014e))))))))) (q (q (q (q (q (q (q (w 0x3c2bb81510b42 0xb9c06a88f7094e 0x109c281812b18d2 0x1cb448b8385122a) (w 0x448580970002 0x160008005117a 0x2e0c1bb804b0031 0x1b4c36d872b122e)) (q (w 0x4ac007830d117a 0x163c48a851f0072 0x400480051906 0x16002800103e2) (w 0x242c48b872d0045 0x42442a400f8002 0x149445383b5030e 0xe6a00ac90b122a))) (q (q (w 0x6c35e84db03c2 0x318c46484ff09fa 0x21a00cc9110226 0x18bc1df8a7b167a) (w 0x19746dd882a8037 0xa4c1ad402384f2 0x2434317801b0f3e 0x61c0f088550046)) (q (w 0x3448786bd0792 0x6446484ff09fa 0x234c488811318c6 0xa40c888150afe) (w 0x22f41c28427002a 0x64440a800f0326 0x2448589150c4e 0x400289090dce)))) (q (q (q (w 0x8e2006c00100ce 0x25c000800d0066 0x1cac006c0011216 0x402007c001122e) (w 0x1d6417c84db0372 0x31c44b184ff0596 0xd040bb817f06f6 0x24443738b8318ce)) (q (w 0x2454002890911a6 0x614004800f0002 0x62c000800d03e2 0x22f4399800c800b) (w 0x7c2002c001000a 0x2448a80050552 0x7c4035800d0002 0x28da000c00d0002))) (q (q (w 0x160dc80fd026e 0x3600081930085 0x34007c7750001 0x16dc6c688fa802b) (w 0x388200cc03f0092 0x1fd200dc37b0082 0x1df410682d703c6 0x78c20f4023836a)) (q (w 0x23ec032802b105e 0x642db89291b1a 0x4ac011801b007e 0x64c06d80cd10b2) (w 0xddc0008527089e 0x541a080090caa 0x249a00cc4f70016 0x24a400dc8fb108e))))) (q (q (q (q (w 0x6430a862b0c42 0x6600481930002 0x64c00c818b0145 0x1cc4462401980d6) (w 0x187415b811e8047 0x1c441e2845b036a 0x15542938ca91426 0xadc01580ce804b)) (q (w 0x369427a861d09aa 0x8340dc82f51652 0xd2419c80ad04ee 0x5c0c68195004a) (w 0xd2405640278aaa 0x2794593836f04ee 0x9e2aa80270376 0x1cc446188471175))) (q (q (w 0x1884018c0230053 0x2401386150c56 0x13dc00580010d3e 0xce3988000804f) (w 0xcc416812b0615 0xddc0138035831a 0x2b12013c0150032 0x9c109857f02ee)) (q (w 0xe9c00c80010d3e 0xa0200cc0010032 0x2074388402788b6 0x2ca201bc5551952) (w 0x13d201cc5550bda 0xfe2aa8b290c3a 0x1c34385855d0501 0x11e39780008087)))) (q (q (q (w 0xd0403540198032 0x641c8800d0093 0x116421c85ea8097 0x13bc27a86bd0d82) (w 0x8341088c3705ea 0x1401e89c9084a 0xd43728555002e 0x22dc003800b0012)) (q (w 0x1adc32d8bfa809b 0x2401087090c5a 0xd42aa86ff0002 0x2f8c36486eb1772) (w 0x134462868f178e 0x3c37f80011182 0x13600087310096 0xbd427a8405007d))) (q (q (w 0x10941068211004a 0x5c002803d1392 0x78c015403f8aaa 0x841f486b70e96) (w 0xff407f801f056e 0x126401f88c500a2 0x20b400b85a10322 0x155401a8655031a)) (q (w 0x1a7c00488c1116e 0x1bfc003800b0002 0x11442bb804b001e 0x1342c985950022) (w 0xe4200fc0010e62 0x19d411b403f8092 0xb1446180250366 0x2034212820d014a)))))) (q (q (q (q (q (w 0x1401e81911392 0x328c000869f118a 0x19544268555002e 0xbd447440058012) (w 0x940f1820d0056 0x8407f82b70d6e 0x4ac0028be11176 0x1a7c4d2818d01c6)) (q (w 0x1bfc003800b0002 0x160048ca30aaa 0x12010c065019d 0x27dc4904005870a) (w 0x7400980b91186 0x4e004818d01c6 0x4002801d8e62 0x5401f83a70e42))) (q (q (w 0x1600f80190002 0x1a7c002802d0425 0xf12002c0070002 0x6d400785550692) (w 0xe9c00040198012 0x7c00c8034803f 0x1c000869f0426 0x4a012c0050096)) (q (w 0x6401283810e42 0x14127801f001e 0x434f804b0426 0x241a002c047000e) (w 0x24ea00cc8470e52 0x18ac00080190e52 0x231200cc0090c42 0xc4000401f90be)))) (q (q (q (w 0x24310862b0c2a 0x18ac30a801e804b 0x7e000869f0012 0x1cc446083211185) (w 0x134c37380090c42 0x434f80250426 0x1cc42ac4025803e 0x1402580248057)) (q (w 0x8d468e4005808e 0x2e54013402d8256 0xd042aa83991952 0x8241e68408804f) (w 0x9f41b7845f023e 0x113c14f8d57172a 0xf1a018c3411426 0x1e0c02180410d76))) (q (q (w 0x113c14f82950062 0x112018c3410a4e 0x87c50e803d8aba 0x18e4264802d1072) (w 0x2164372803111f6 0x195401389291032 0xa5415385b50d3e 0x2c000800d053e)) (q (w 0xbc0048005000e 0x1f8c1c78036804f 0xb62aa8b950e8e 0x83a018c33916f5) (w 0x110c01189c900be 0xe401b80fd05ea 0x1e0c3a3878b0fc6 0x5c22780010d3e))))) (q (q (q (q (w 0x2401880051722 0xec01140318aaa 0x83a01bc5550e1a 0x2f2427682f50872) (w 0xec0ad86c11b4a 0x155400b86e50bd2 0xdc011827504e6 0x4018827304ea)) (q (w 0x24003800b000a 0x3c2da80350063 0x1c8400e4037804e 0x16d40008031006e) (w 0x9c1d38027001e 0x13ac17f401d8002 0x10c40dd8b27004f 0x64c01789270682))) (q (q (w 0x3600e8009001a 0x1b942d7836b0d8d 0x1d1438182f10046 0xc40dd8b31078a) (w 0x762aa80010012 0xd439083850025 0x3c1d3801d0027 0x2006c001001a)) (q (w 0x634001400f816e 0xa7c007802d0336 0x341098919052a 0x1a7c00480070016) (w 0x250a001c0050002 0xa5414f8729005a 0x188400f8929127a 0x1a7c00480030c2a)))) (q (q (q (w 0xb2001c0050002 0x362aa8b91052a 0x1b2437c87990021 0x4424c8350801f) (w 0x762bb85930b42 0x3c00886751a25 0x1de45e386f90e7e 0x7ac00e86ff0e62)) (q (w 0xc34785550c5a 0x3e00080050526 0x102c203857b0041 0x1acc15b84990b42) (w 0x3c4d280290cea 0x15543478293002e 0x540c982130016 0x1c34f8009000a))) (q (q (w 0x38141e4862d0b6a 0x16d401580010006 0x2e00081930006 0x20b2007c7311185) (w 0x1ecc39888bb013e 0xc00780ff0376 0x540c982130aaa 0x1c000869f0012)) (q (w 0x64c10980130016 0x5400380010d3e 0x1941b787a68017 0x3bc4d784090412) (w 0x3c01e8a52801f 0x6c1e483410a4e 0x16d43168e050172 0xa7c14a892b11b6))))))) (q (q (q (w 0x2362007c69f0356 0xd040dd8b27004e 0x14007892700d6 0x1a7c0d58009002a) (w 0x2c48c80030002 0x6405b4007800e 0x2e00380030002 0x1c30182050005)) (q (w 0x24d4006400f8016 0x1884000869f001e 0x2c0048005000e 0x672005c007004a) (w 0x28c216811701d2 0x1cc400d88c11232 0x18ac310820b0016 0x40048003000e))) (q (w 0xe000872f000a 0x6000872f00f2 0xc00080331179 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h28 h44 h58 h60 h64 h81 h91 h92 h106 h127 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3872,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z985 u81 81),Z1822,(R Z2646 u123 123)⟩,⟨⟨Z175,Z4017,Z175,Z175⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2806⟩,⟨⟨Z481,Z4108,Z481,Z481⟩,(R Z1335 u92 92),(R (R Z2194 u44 44) u171 171),Z3166⟩,⟨(R u16 (R u15 Z778 15) 16),(R u127 Z1583 127),(R u15 Z2391 15),Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,Z1861,(R u60 Z2662 60)⟩,⟨⟨Z284,Z4037,Z284,Z284⟩,Z1194,Z2022,Z2863⟩,⟨⟨(R u15 Z530 15),Z4128,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u21 Z1456 21),Z2258,(R u128 (R u127 Z3247 127) 128)⟩,⟨(R u16 Z794 16),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3935,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R Z2694 u124 124)⟩,⟨⟨Z395,Z4070,Z395,Z395⟩,Z1221,Z2050,(R u57 Z2926 57)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4150,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1513,(R u101 Z2320 101),Z3319⟩,⟨Z904,Z1757,Z2560,Z3668⟩⟩,⟨⟨⟨Z149,Z3956,Z149,Z149⟩,(R u85 Z1104 85),(R u37 Z1914 37),Z2767⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2109 121),(R u121 Z2979 121)⟩,⟨(R u16 Z687 16),Z1538,Z2348,Z3420⟩,⟨(R Z934 u81 81),Z1791,Z2606,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3900,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1001,(R (R Z1842 u44 44) u164 164),Z2650⟩,⟨⟨Z179,Z4022,Z179,Z179⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R Z2827 u63 63)⟩,⟨⟨Z496,(R Z4114 u106 106),Z496,Z496⟩,Z1339,Z2205,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u127 (R u91 Z1592 91) 127),Z2409,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3922,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,Z1868,Z2666⟩,⟨⟨Z291,Z4041,Z291,Z291⟩,Z1200,Z2029,(R Z2882 u184 184)⟩,⟨⟨Z547,Z4134,Z547,Z547⟩,(R u85 Z1475 85),(R (R Z2273 u106 106) u124 124),(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u16 Z803 16),Z1712,(R u128 Z2478 128),Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1068 85),(R u101 Z1896 101),Z2700⟩,⟨⟨(R Z404 u80 80),Z4074,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1226,Z2056,(R u121 Z2931 121)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4158,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1518,Z2330,Z3325⟩,⟨Z921,Z1765,(R (R Z2567 u58 58) u178 178),Z3691⟩⟩,⟨⟨⟨Z156,Z3983,Z156,Z156⟩,(R u85 Z1109 85),(R u101 Z1935 101),Z2774⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,(R u121 (R u91 Z1277 91) 121),Z2126,(R u57 Z3013 57)⟩,⟨(R Z720 u80 80),Z1544,Z2365,Z3489⟩,⟨Z946,Z1800,(R Z2616 u179 179),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1014 u28 28) u148 148),Z1847,Z2654⟩,⟨⟨Z183,Z4026,Z183,Z183⟩,(R u85 Z1171 85),(R u101 Z1997 101),Z2838⟩,⟨⟨(R Z509 u106 106),(R Z4118 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2214,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u127 Z2416 127),Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3927,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1044 21),(R u37 Z1875 37),Z2677⟩,⟨⟨Z336,Z4045,Z336,Z336⟩,Z1206,Z2034,(R u128 Z2903 128)⟩,⟨⟨(R Z560 u79 79),Z4139,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1500,(R u37 Z2285 37),(R u128 (R u127 Z3299 127) 128)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1727,Z2511,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),Z1905,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z411 1),Z4080,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1230,Z2064,(R u121 Z2939 121)⟩,⟨Z654,Z1524,Z2339,Z3352⟩,⟨Z925,Z1773,Z2587,Z3745⟩⟩,⟨⟨⟨Z160,(R Z3995 u106 106),Z160,Z160⟩,Z1129,(R u101 Z1939 101),Z2790⟩,⟨⟨Z471,Z4096,Z471,Z471⟩,Z1294,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1549,(R Z2376 u106 106),Z3496⟩,⟨Z968,Z1810,Z2626,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3909,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1021,Z1854,(R u60 Z2658 60)⟩,⟨⟨Z187,Z4030,Z187,Z187⟩,Z1189,Z2011,Z2851⟩,⟨⟨(R u15 Z517 15),Z4124,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R u91 Z1393 91) u123 123),(R Z2221 u123 123),Z3209⟩,⟨(R u16 Z790 16),(R u37 (R u1 Z1666 1) 37),Z2435,Z3601⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R u37 Z1885 37),Z2685⟩,⟨⟨(R u16 Z370 16),Z4066,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1216,Z2044,(R u57 Z2922 57)⟩,⟨⟨(R u16 Z570 16),Z4144,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1507,(R u101 Z2304 101),(R u128 Z3310 128)⟩,⟨Z897,Z1735,Z2548,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z429 u137 137),Z4084,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨Z671,Z1532,Z2343,Z3412⟩,⟨Z929,Z1784,Z2591,Z3756⟩⟩,⟨⟨⟨Z164,Z4003,Z164,Z164⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z2797⟩,⟨⟨Z477,Z4104,Z477,Z477⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2188,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u16 (R u15 Z731 15) 16),(R u15 Z1556 15),Z2383,Z3503⟩,⟨Z972,Z1815,(R Z2641 u123 123),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,Z1825,Z2647⟩,⟨⟨Z176,Z4019,Z176,Z176⟩,(R u85 Z1158 85),(R u37 Z1972 37),Z2812⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,(R Z1336 u92 92),(R (R Z2195 u44 44) u171 171),Z3167⟩,⟨(R u16 (R u15 Z779 15) 16),(R u91 Z1584 91),(R u15 Z2395 15),Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1034,Z1865,Z2663⟩,⟨⟨Z285,Z4038,Z285,Z285⟩,Z1195,Z2023,Z2875⟩,⟨⟨(R u91 Z541 91),Z4129,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u21 Z1458 21),Z2267,(R u127 Z3252 127)⟩,⟨(R u16 Z795 16),(R u101 (R u65 Z1698 65) 101),(R u128 Z2467 128),Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3936,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R Z2695 u124 124)⟩,⟨⟨(R Z400 u80 80),Z4071,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1222,Z2052,(R u57 Z2927 57)⟩,⟨⟨(R Z613 u80 80),Z4152,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1515,(R u101 Z2322 101),Z3321⟩,⟨Z906,(R Z1760 u106 106),(R (R Z2562 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨Z150,Z3957,Z150,Z150⟩,(R u85 Z1106 85),(R u101 Z1932 101),Z2768⟩,⟨⟨(R u65 Z450 65),Z4089,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R Z2112 u106 106),(R u121 Z2981 121)⟩,⟨Z705,Z1539,Z2353,Z3471⟩,⟨Z936,Z1796,Z2610,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,(R (R Z1843 u44 44) u164 164),Z2651⟩,⟨⟨Z180,(R Z4023 u106 106),Z180,Z180⟩,(R u85 Z1168 85),(R u101 Z1988 101),(R Z2830 u63 63)⟩,⟨⟨Z497,(R Z4115 u106 106),Z497,Z497⟩,(R Z1340 u92 92),Z2207,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u127 (R u91 Z1597 91) 127),(R u127 Z2411 127),Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u92 92),Z1869,(R u60 Z2667 60)⟩,⟨⟨Z293,Z4042,Z293,Z293⟩,Z1201,Z2030,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u91 Z548 91),Z4135,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1481 85),(R (R Z2275 u106 106) u124 124),(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1723,(R Z2483 u80 80),Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z405 u80 80),Z4075,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1227,Z2057,(R u121 Z2932 121)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4159,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1519,Z2332,Z3327⟩,⟨Z922,Z1770,Z2574,Z3694⟩⟩,⟨⟨⟨Z157,Z3987,Z157,Z157⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2776⟩,⟨⟨Z463,Z4093,Z463,Z463⟩,(R u121 Z1280 121),Z2135,Z3105⟩,⟨(R Z721 u80 80),Z1545,Z2370,Z3491⟩,⟨(R Z957 u27 27),Z1801,(R Z2618 u179 179),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1015 u28 28) u148 148),Z1848,(R u60 Z2655 60)⟩,⟨⟨Z184,Z4027,Z184,Z184⟩,Z1182,(R u101 Z1998 101),Z2839⟩,⟨⟨Z512,(R Z4119 u106 106),Z512,Z512⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2217 u123 123),Z3193⟩,⟨(R u16 (R u15 Z787 15) 16),(R u128 Z1647 128),(R u127 Z2420 127),Z3560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u37 Z1876 37),Z2679⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4046,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1213,Z2035,Z2908⟩,⟨⟨Z565,Z4141,Z565,Z565⟩,Z1501,(R u37 Z2287 37),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z883,Z1729,(R u121 Z2516 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z414 1),(R Z4081 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1231,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1525,Z2340,Z3353⟩,⟨Z926,Z1774,Z2588,Z3746⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z2791⟩,⟨⟨Z472,Z4099,Z472,Z472⟩,Z1296,(R (R Z2142 u58 58) u170 170),(R Z3129 u63 63)⟩,⟨(R u16 (R u15 Z728 15) 16),Z1550,(R Z2378 u106 106),Z3498⟩,⟨Z969,Z1811,Z2627,Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3911,Z35,Z35⟩,Z1022,Z1857,Z2659⟩,⟨⟨Z189,Z4032,Z189,Z189⟩,Z1190,Z2016,(R u127 Z2852 127)⟩,⟨⟨(R u15 Z519 15),Z4125,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1447,(R Z2222 u123 123),(R u128 (R u127 Z3241 127) 128)⟩,⟨(R u16 Z791 16),(R u37 (R u1 Z1672 1) 37),Z2437,Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3932,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1052 21),(R u37 (R Z1888 u5 5) 37),Z2686⟩,⟨⟨(R u16 Z371 16),Z4067,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1218,Z2046,(R u57 Z2923 57)⟩,⟨⟨(R u16 Z576 16),Z4146,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1510,(R u101 Z2311 101),(R u128 (R Z3316 u124 124) 128)⟩,⟨Z898,Z1750,Z2551,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z2753⟩,⟨⟨(R u65 Z434 65),Z4085,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨Z677,Z1533,Z2345,Z3415⟩,⟨(R Z930 u81 81),Z1785,Z2592,Z3765⟩⟩,⟨⟨⟨Z172,Z4006,Z172,Z172⟩,(R u21 Z1144 21),(R u37 Z1960 37),Z2798⟩,⟨⟨Z478,Z4105,Z478,Z478⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2191 u44 44) u171 171),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u16 (R u15 Z732 15) 16),(R u15 Z1561 15),(R u15 Z2386 15),Z3505⟩,⟨(R u91 Z979 91),Z1817,(R Z2642 u123 123),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3896,(R u1 Z6 1),(R u1 Z6 1)⟩,Z990,Z1831,Z2648⟩,⟨⟨Z177,Z4020,Z177,Z177⟩,(R u85 Z1159 85),(R Z1983 u167 167),Z2813⟩,⟨⟨Z488,Z4110,Z488,Z488⟩,(R Z1337 u92 92),Z2201,Z3168⟩,⟨(R u16 (R u15 Z780 15) 16),(R u127 (R u91 Z1586 91) 127),(R u15 Z2400 15),Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3918,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1036 u92 92),Z1866,(R u60 Z2664 60)⟩,⟨⟨Z287,(R Z4039 u106 106),Z287,Z287⟩,Z1197,Z2025,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,(R u21 Z1464 21),(R (R Z2270 u106 106) u124 124),(R u127 Z3257 127)⟩,⟨(R u16 Z796 16),(R u101 (R u65 Z1703 65) 101),(R u128 Z2473 128),Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R Z2698 u124 124)⟩,⟨⟨(R Z401 u80 80),Z4072,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1224,Z2054,(R u57 Z2928 57)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4154,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1516,Z2325,Z3322⟩,⟨Z908,(R Z1762 u106 106),(R (R Z2563 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨Z151,Z3959,Z151,Z151⟩,(R u85 Z1107 85),(R u101 Z1933 101),Z2770⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,(R u121 Z1271 121),Z2122,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z718 u80 80),Z1540,Z2354,Z3475⟩,⟨Z942,Z1797,Z2613,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3903,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u60 Z2652 60)⟩,⟨⟨Z181,Z4024,Z181,Z181⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R Z2832 u63 63)⟩,⟨⟨Z499,(R Z4116 u106 106),Z499,Z499⟩,(R u91 Z1381 91),Z2209,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u16 (R u15 Z784 15) 16),Z1606,Z2413,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u92 92),Z1870,Z2674⟩,⟨⟨(R Z296 u69 69),Z4043,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1202,Z2031,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u91 Z554 91),Z4136,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1482 85),(R u37 Z2278 37),(R u128 (R u127 Z3294 127) 128)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1724,Z2488,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3946,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,Z1228,Z2058,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z619 15),Z4163,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1520,Z2335,Z3328⟩,⟨Z923,Z1771,Z2583,Z3742⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2777⟩,⟨⟨Z466,Z4094,Z466,Z466⟩,Z1288,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z722,Z1546,Z2371,Z3493⟩,⟨(R Z962 u27 27),Z1808,(R Z2619 u179 179),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3907 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1016,Z1849,(R u60 Z2656 60)⟩,⟨⟨Z185,Z4028,Z185,Z185⟩,Z1187,(R u101 Z1999 101),(R u127 Z2849 127)⟩,⟨⟨(R u15 Z513 15),(R Z4120 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z2219 u123 123),(R u128 Z3197 128)⟩,⟨(R u16 Z788 16),(R (R Z1653 u80 80) u92 92),(R u127 Z2425 127),Z3598⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3929 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1048 21),(R u37 Z1879 37),Z2680⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,Z1214,Z2042,(R u57 Z2919 57)⟩,⟨⟨(R u16 Z566 16),Z4142,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1504,(R u37 Z2290 37),(R u128 Z3305 128)⟩,⟨Z894,Z1732,Z2541,Z3647⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3950 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z415 1),(R Z4082 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1232,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1527,Z2341,Z3359⟩,⟨Z927,Z1775,Z2589,Z3749⟩⟩,⟨⟨⟨Z162,Z3999,Z162,Z162⟩,(R u21 Z1133 21),Z1957,Z2792⟩,⟨⟨Z474,Z4100,Z474,Z474⟩,Z1305,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u16 (R u15 Z729 15) 16),Z1552,(R Z2381 u106 106),Z3500⟩,⟨(R u91 Z970 91),Z1813,Z2630,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3912,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1025,Z1858,Z2660⟩,⟨⟨Z191,Z4035,Z191,Z191⟩,Z1191,Z2017,Z2855⟩,⟨⟨Z521,Z4126,Z521,Z521⟩,(R u21 Z1449 21),Z2254,(R u128 (R u127 Z3245 127) 128)⟩,⟨(R u16 Z792 16),(R u37 (R u1 Z1677 1) 37),(R u16 Z2439 16),Z3604⟩⟩,⟨⟨⟨Z87,Z3933,Z87,Z87⟩,(R u21 Z1057 21),(R u101 Z1889 101),Z2689⟩,⟨⟨(R u16 Z373 16),(R Z4068 u106 106),(R u16 Z373 16),(R u16 Z373 16)⟩,Z1219,Z2048,(R u57 Z2924 57)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4148,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1511,(R u101 Z2313 101),Z3317⟩,⟨Z899,Z1751,Z2553,Z3665⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R Z1102 u150 150),(R u37 Z1912 37),Z2764⟩,⟨⟨(R u65 Z441 65),Z4086,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1254 57),(R u121 Z2102 121),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u16 Z683 16),Z1536,Z2346,Z3417⟩,⟨(R Z932 u81 81),Z1787,Z2593,Z3769⟩⟩,⟨⟨⟨Z173,Z4009,Z173,Z173⟩,(R Z1154 u151 151),(R u37 Z1961 37),Z2802⟩,⟨⟨Z479,Z4106,Z479,Z479⟩,(R (R Z1313 u58 58) u154 154),(R (R Z2192 u44 44) u171 171),(R u121 Z3150 121)⟩,⟨(R u16 (R u15 Z733 15) 16),(R (R Z1575 u27 27) u63 63),Z2387,Z3506⟩,⟨(R u91 Z980 91),Z1818,(R Z2644 u123 123),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,(R (R Z1839 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨Z178,Z4021,Z178,Z178⟩,(R u85 Z1166 85),(R u101 Z1985 101),Z2816⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,(R Z1338 u92 92),Z2203,Z3178⟩,⟨(R u16 (R u15 Z781 15) 16),(R u127 Z1588 127),(R Z2403 u63 63),Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),Z1867,(R u60 Z2665 60)⟩,⟨⟨Z288,Z4040,Z288,Z288⟩,Z1199,Z2028,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u91 Z546 91),Z4133,(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1470 u157 157),(R (R Z2272 u106 106) u124 124),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u16 Z797 16),(R u101 (R u65 Z1704 65) 101),(R u128 Z2475 128),Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R Z2699 u124 124)⟩,⟨⟨(R Z403 u80 80),Z4073,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1225,Z2055,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R Z615 u92 92),Z4155,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1517,Z2329,Z3323⟩,⟨Z920,(R Z1763 u106 106),(R (R Z2565 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨Z155,Z3981,Z155,Z155⟩,(R u85 Z1108 85),(R u101 Z1934 101),Z2771⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,(R u121 (R u91 Z1274 91) 121),Z2124,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z719 u80 80),Z1543,Z2359,Z3488⟩,⟨Z943,Z1799,(R Z2615 u179 179),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u148 148),Z1846,Z2653⟩,⟨⟨Z182,Z4025,Z182,Z182⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u127 Z2837 127)⟩,⟨⟨Z502,(R Z4117 u106 106),Z502,Z502⟩,(R u91 Z1384 91),Z2211,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u16 Z1620 16),(R u127 Z2414 127),Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1041 u92 92),(R u37 Z1873 37),Z2676⟩,⟨⟨(R u15 Z308 15),Z4044,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1203,Z2033,(R u128 Z2899 128)⟩,⟨⟨(R u91 Z558 91),Z4137,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1496,(R u37 Z2284 37),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1726,(R u57 Z2490 57),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z408 1),Z4079,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1229,Z2061,(R u121 Z2934 121)⟩,⟨Z650,Z1521,Z2336,Z3351⟩,⟨Z924,Z1772,Z2586,Z3743⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,Z1128,(R u101 Z1938 101),Z2778⟩,⟨⟨Z469,Z4095,Z469,Z469⟩,Z1293,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R Z723 u80 80),Z1548,Z2375,Z3495⟩,⟨(R u91 Z967 91),Z1809,(R Z2620 u179 179),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,Z1853,Z2657⟩,⟨⟨Z186,Z4029,Z186,Z186⟩,Z1188,(R u101 Z2000 101),(R u127 Z2850 127)⟩,⟨⟨Z516,(R Z4122 u106 106),Z516,Z516⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2220 u123 123),(R u128 Z3199 128)⟩,⟨(R u16 Z789 16),Z1659,(R Z2430 u79 79),Z3599⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1049 21),(R u37 Z1880 37),Z2683⟩,⟨⟨(R u16 Z364 16),Z4065,(R u16 Z364 16),(R u16 Z364 16)⟩,Z1215,Z2043,(R u57 Z2921 57)⟩,⟨⟨Z567,Z4143,Z567,Z567⟩,Z1506,(R Z2299 u173 173),(R u128 Z3306 128)⟩,⟨Z896,Z1734,Z2547,Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z420 1),Z4083,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1529,Z2342,Z3375⟩,⟨Z928,Z1782,Z2590,Z3752⟩⟩,⟨⟨⟨Z163,Z4001,Z163,Z163⟩,(R u21 Z1140 21),Z1958,Z2796⟩,⟨⟨Z475,(R Z4103 u106 106),Z475,Z475⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,(R u121 Z3137 121)⟩,⟨(R u16 (R u15 Z730 15) 16),Z1553,Z2382,Z3501⟩,⟨(R u91 Z971 91),Z1814,Z2639,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3913,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,Z1859,(R u60 Z2661 60)⟩,⟨⟨(R Z272 u5 5),Z4036,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1193,Z2019,Z2859⟩,⟨⟨(R u15 Z525 15),Z4127,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u21 Z1452 21),Z2256,(R u128 (R u127 Z3246 127) 128)⟩,⟨(R u16 Z793 16),(R u37 (R u1 Z1678 1) 37),(R u16 Z2444 16),Z3610⟩⟩,⟨⟨⟨Z88,Z3934,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2692⟩,⟨⟨(R Z376 u136 136),Z4069,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1220,Z2049,(R u57 Z2925 57)⟩,⟨⟨Z595,Z4149,Z595,Z595⟩,Z1512,(R u101 Z2317 101),Z3318⟩,⟨Z903,Z1754,Z2557,Z3666⟩⟩,⟨⟨⟨Z147,Z3955,Z147,Z147⟩,(R u85 Z1103 85),(R u37 Z1913 37),Z2765⟩,⟨⟨(R u65 Z443 65),Z4087,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1256 u27 27),(R u121 Z2106 121),(R u121 Z2977 121)⟩,⟨(R u16 Z684 16),Z1537,Z2347,Z3418⟩,⟨(R Z933 u81 81),Z1788,Z2594,Z3773⟩⟩,⟨⟨⟨Z174,Z4013,Z174,Z174⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2803⟩,⟨⟨Z480,Z4107,Z480,Z480⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2193 u44 44) u171 171),Z3158⟩,⟨(R u16 (R u15 Z734 15) 16),(R u91 Z1580 91),(R u15 Z2389 15),Z3517⟩,⟨(R u91 Z982 91),Z1819,(R Z2645 u123 123),Z3871⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
