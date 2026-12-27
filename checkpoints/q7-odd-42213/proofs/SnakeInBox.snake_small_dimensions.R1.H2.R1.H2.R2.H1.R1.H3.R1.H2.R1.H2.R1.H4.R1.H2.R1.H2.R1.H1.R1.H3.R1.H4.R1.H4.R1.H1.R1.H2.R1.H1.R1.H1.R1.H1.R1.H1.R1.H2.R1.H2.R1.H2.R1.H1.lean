import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 91882494649641645491191848) (lf 8191327264458147414166) (lf 1157563658807279808)) (node (lf 9731940485) (lf 499771) (lf 123710025179297) (lf 3178845)) (node (lf 120958896832652) (lf 55531042054213) (lf 68727060930661) (lf 109963377180726)) (node (lf 22542538801160) (lf 15906611405) (lf 2056403) (lf 22542538801160))) (node (node (lf 11074117765) (lf 132504104607913) (lf 14832853147) (lf 3227925)) (node (lf 7674566190327676371080) (lf 68723570810925) (lf 59930162520133) (lf 3252619)) (node (lf 55528088969221) (lf 1026932878649892996) (lf 1080994217999302828) (lf 138551351017536)) (node (lf 1532077) (lf 6510223377) (lf 17114833147) (lf 1532077))) (node (node (lf 10134610055) (lf 12550824083) (lf 14832853205) (lf 3260711)) (node (lf 434181) (lf 12685058221) (lf 61029808365639) (lf 1376296)) (node (lf 1026915284316102788) (lf 126457260597382) (lf 139654084812974) (lf 139652204838996)) (node (lf 15906218149) (lf 1728595) (lf 139105067180253) (lf 15906218149))) (node (node (lf 4899086345) (lf 30239925518358) (lf 8523604055) (lf 3277117)) (node (lf 100065692762246) (lf 1432213954629124142) (lf 132506789404901) (lf 109962437656616)) (node (lf 100616656707719) (lf 114912455598217) (lf 8892402629997261095088) (lf 131956831289446)) (node (lf 1071953480082833550) (lf 990910679573217476) (lf 1153061709118554334) (lf 1071953480082833550)))) (node (node (node (lf 1204357) (lf 97318524493969) (lf 9076798001593970114710) (lf 3227907)) (node (lf 13758734477) (lf 12685107355) (lf 9445746397716005191888) (lf 3293533)) (node (lf 6510092321) (lf 1459221260487139332) (lf 1639371844329701420) (lf 125356540198966)) (node (lf 128105521160329) (lf 778321) (lf 1728691) (lf 128105521160329))) (node (node (lf 2617319431) (lf 1466419) (lf 14698569883) (lf 3227927)) (node (lf 7674638256168252833928) (lf 106115557187765) (lf 59380406698052) (lf 92368640737296)) (node (lf 10773348927599370608644) (lf 6912811079) (lf 7584211047) (lf 123158724870216)) (node (lf 3288703013) (lf 62128917192721) (lf 17114816699) (lf 3288703013))) (node (node (lf 13355901063) (lf 4094074917) (lf 15101305045) (lf 3195179)) (node (lf 1243039680132431876) (lf 4362559543) (lf 60480052543526) (lf 1638472)) (node (lf 56628003282983) (lf 44535120453641) (lf 62129722499121) (lf 131955757547606)) (node (lf 3288719399) (lf 14430150867) (lf 1153060609606779068) (lf 3288719399))) (node (node (lf 92918464454791) (lf 1107986675685277846) (lf 140202699612375) (lf 3244351)) (node (lf 2214780937) (lf 4362477601) (lf 132506789404841) (lf 126455112319016)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 1007715) (lf 139654083887216)) (node (lf 62125695688745) (lf 120960776315076) (lf 141304359002337) (lf 62125695688745)))) (node (node (node (lf 2483101701) (lf 132503030849681) (lf 123709622493385) (lf 3318163)) (node (lf 11678122127) (lf 1126003273486450842) (lf 9445746397715736690848) (lf 3178861)) (node (lf 15100813457) (lf 125908377215173) (lf 132507057823949) (lf 139650191573046)) (node (lf 8560118005452542083208) (lf 581647) (lf 17114783927) (lf 8560118005452542083208))) (node (node (lf 2617434119) (lf 3959873587) (lf 68725987057749) (lf 3178789)) (node (lf 10403111059) (lf 139100906021045) (lf 128108474179749) (lf 116557896908816)) (node (lf 99517145063557) (lf 6912925767) (lf 8523735143) (lf 138551887888456)) (node (lf 7315234853) (lf 132506252353741) (lf 68727732019293) (lf 7315234853))) (node (node (lf 1140924423) (lf 846777897163571364) (lf 139103053717709) (lf 3326251)) (node (lf 3691175943) (lf 8523358255) (lf 131407277777063) (lf 1867876)) (node (lf 56628540203047) (lf 43985364615176) (lf 62129789599792) (lf 126458870415456)) (node (lf 7449468967) (lf 14430134419) (lf 8523833455) (lf 7449468967))) (node (node (lf 110512261111941) (lf 106115288719541) (lf 53332555735073) (lf 3178821)) (node (lf 14698111123) (lf 141300197695649) (lf 128108474212521) (lf 109963242962996)) (node (lf 1035923583082487942) (lf 8560262142083443753096) (lf 811059) (lf 1035923583082487942)) (node (lf 26941055115281) (lf 52232641372183) (lf 141304358772929) (lf 26941055115281)))) (node (node (node (lf 4630814725) (lf 106114751766673) (lf 123159866671304) (lf 3211529)) (node (lf 2951695233922430500872) (lf 68723570860085) (lf 194620404039779) (lf 3309933)) (node (lf 29140078370853) (lf 117111747289221) (lf 132507057627309) (lf 123158187999296)) (node (lf 483373) (lf 1712209) (lf 2056315) (lf 483373))) (node (node (lf 9597689991) (lf 12550840499) (lf 123709890978005) (lf 3326245)) (node (lf 945853788618670227) (lf 139101174472885) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 125906229502117) (lf 118210990497927) (lf 140203907735727) (lf 125358553464916)) (node (lf 11879686285) (lf 123709085524113) (lf 68727664902204) (lf 11879686285))) (node (node (lf 40134925950983) (lf 103366442524836) (lf 1826911) (lf 3260721)) (node (lf 47832446984199) (lf 11732696719620588355630) (lf 8781695141208057757862) (lf 2080894)) (node (lf 10847144912193109417990) (lf 128107668906183) (lf 132507192107185) (lf 126459138850916)) (node (lf 16040468655) (lf 6241820755) (lf 141304358887647) (lf 16040468655))) (node (node (lf 900812294115631238) (lf 105565532897460) (lf 53332622835744) (lf 3342661)) (node (lf 120957017735308) (lf 1153027620096835744) (lf 1049465172316979368) (lf 126455917625396)) (node (lf 22542605918217) (lf 15906513101) (lf 2023651) (lf 22542605918217)) (node (lf 62126769446953) (lf 51682885550102) (lf 141303419248833) (lf 62126769446953))))) (node (node (node (node (lf 155653) (lf 91882494582086001678942224) (lf 9076798002144061571222) (lf 3162371)) (node (lf 11611021453) (lf 8254890043) (lf 141302345474265) (lf 3195229)) (node (lf 1318945) (lf 55530236715013) (lf 62129722662957) (lf 116560447045686)) (node (lf 26391030841352) (lf 15906480269) (lf 2056371) (lf 26391030841352))) (node (node (lf 13221601413) (lf 132504104607889) (lf 14967070931) (lf 3277077)) (node (lf 7674638247921714299016) (lf 11658630518499585720364) (lf 59930162520101) (lf 3187075)) (node (lf 55528894341157) (lf 1026937276696404100) (lf 1135039063399170220) (lf 139650862661696)) (node (lf 1532079) (lf 62128917192777) (lf 16980599003) (lf 1532079))) (node (node (lf 11208351879) (lf 837769598330101906) (lf 16980353243) (lf 3309863)) (node (lf 696325) (lf 139100905971885) (lf 56631493189671) (lf 1474612)) (node (lf 1026919682631049348) (lf 126458200121478) (lf 139654017630382) (lf 123159664394326)) (node (lf 15906349229) (lf 5839167571) (lf 139105067180221) (lf 15906349229))) (node (node (lf 40134926016521) (lf 101717107859607) (lf 123710025195735) (lf 3309885)) (node (lf 117657878806662) (lf 1581121) (lf 128108608659657) (lf 117659019165736)) (node (lf 127005875314855) (lf 128107668906181) (lf 9445818464107209818288) (lf 138553901154406)) (node (lf 1450033) (lf 120960776315090) (lf 1153061708850118878) (lf 1450033)))) (node (node (node (lf 1204359) (lf 132503030849705) (lf 123709622509781) (lf 3252619)) (node (lf 918828891648401540) (lf 16845873339) (lf 8302034753247350751392) (lf 3342685)) (node (lf 53330676293649) (lf 117111747322053) (lf 1639378441600868396) (lf 126456051843126)) (node (lf 6789194545579406164104) (lf 909393) (lf 1126035161941164210) (lf 6789194545579406164104))) (node (node (lf 4764803079) (lf 3691421747) (lf 16846119067) (lf 3277079)) (node (lf 188435) (lf 12953559227) (lf 59380406698020) (lf 100065222246416)) (node (lf 99517413531813) (lf 56630687899719) (lf 62129856897071) (lf 125357748158536)) (node (lf 4094042157) (lf 123709085556937) (lf 16846119099) (lf 4094042157))) (node (node (lf 13356032135) (lf 32988906012708) (lf 139103322218701) (lf 3244331)) (node (lf 1237015) (lf 8523358267) (lf 56631426072614) (lf 1736788)) (node (lf 30239321546759) (lf 43985364631620) (lf 62129789829200) (lf 138552827412566)) (node (lf 401455) (lf 14698586323) (lf 1139548160517701820) (lf 401455))) (node (node (lf 110510650499207) (lf 9076626847213796245654) (lf 139652943790294) (lf 3277119)) (node (lf 270345) (lf 35738221944865) (lf 128108608430249) (lf 131952670539816)) (node (lf 127005338427527) (lf 8560226109437932765320) (lf 1007699) (lf 139654889193596)) (node (lf 62126769446959) (lf 1761367) (lf 141304359002305) (lf 62126769446959)))) (node (node (node (lf 4630585349) (lf 106114751766697) (lf 1008925627905638600) (lf 3326211)) (node (lf 11678113926) (lf 1548349) (lf 9445746396616225063072) (lf 3195245)) (node (lf 15101075617) (lf 117111478853765) (lf 132507057823917) (lf 109964048269376)) (node (lf 8560118009301034123400) (lf 909407) (lf 16577781975) (lf 8560118009301034123400))) (node (node (lf 4764917767) (lf 3691405331) (lf 191321466445908) (lf 3195173)) (node (lf 14161207443) (lf 16980091067) (lf 130307497435301) (lf 117657408552976)) (node (lf 125906229469349) (lf 56630687883271) (lf 13503584177088541540398) (lf 139651399532616)) (node (lf 7315365933) (lf 123709085556881) (lf 68727731888189) (lf 7315365933))) (node (node (lf 40133315338247) (lf 103366442524850) (lf 14832804045) (lf 3178801)) (node (lf 5838659591) (lf 8523309111) (lf 131407143297191) (lf 1884262)) (node (lf 56628540137479) (lf 114912455614661) (lf 62129655382064) (lf 131956428636256)) (node (lf 909359) (lf 14698569875) (lf 8523833439) (lf 909359))) (node (node (lf 110512261177481) (lf 101717107974313) (lf 53332622934096) (lf 3227973)) (node (lf 119859250946194) (lf 869298094524989600) (lf 132506789159081) (lf 116560312827956)) (node (lf 1035927981531652230) (lf 1794253) (lf 679987) (lf 1035927981531652230)) (node (lf 62125695672361) (lf 51682885648454) (lf 141304224686305) (lf 62125695672361)))) (node (node (node (lf 9463472261) (lf 132504104607917) (lf 14967087323) (lf 3260685)) (node (lf 2951695242168969035784) (lf 35738221977645) (lf 15504023779) (lf 3342701)) (node (lf 55528357437477) (lf 125907840311429) (lf 139104127590605) (lf 125357211287616)) (node (lf 483375) (lf 6510223433) (lf 8523849851) (lf 483375))) (node (node (lf 10134560903) (lf 12148170899) (lf 139103322218715) (lf 3162407)) (node (lf 434195) (lf 12953559213) (lf 1062975421309026468) (lf 131951059927056)) (node (lf 125905692565637) (lf 127007083520135) (lf 140203773452463) (lf 126458065109076)) (node (lf 15906250925) (lf 132506252353681) (lf 68727664771132) (lf 15906250925))) (node (node (lf 2751537157) (lf 1499191) (lf 6510338135) (lf 3162419)) (node (lf 10256777044238822162438) (lf 1432213955031810102) (lf 9076843046387410583718) (lf 98967321215016)) (node (lf 100617059377319) (lf 119310502125705) (lf 141303419314385) (lf 131956697071716)) (node (lf 11745419407) (lf 6241820741) (lf 9445881521099734106334) (lf 11745419407))) (node (node (lf 900812294115631236) (lf 101717040857256) (lf 53332488618016) (lf 3227975)) (node (lf 120958896832666) (lf 1153027619828400288) (lf 1080992019110232232) (lf 131953475846196)) (node (lf 26940786663433) (lf 14832738501) (lf 2023635) (lf 26940786663433)) (node (lf 62125695639569) (lf 122610110881991) (lf 1157564759124345056) (lf 62125695639569))))) (node (node (node (node (lf 141838207991812) (lf 91882494649641645491191824) (lf 9076770979996205891734) (lf 3187075)) (node (lf 13758505101) (lf 483379) (lf 141302345441489) (lf 3244381)) (node (lf 4362346513) (lf 1459212463588810756) (lf 68727060930605) (lf 117659958689846)) (node (lf 26391030824968) (lf 8707854109071898083468) (lf 1859795) (lf 26391030824968))) (node (node (lf 13221798021) (lf 8855301943827497320616) (lf 16846151899) (lf 3326229)) (node (lf 7674638256168252850316) (lf 11658900736126696767532) (lf 55531981545509) (lf 3219847)) (node (lf 10773132750418941878276) (lf 1630279) (lf 1957999) (lf 116561655005256)) (node (lf 12483674284) (lf 53331750363153) (lf 16980598971) (lf 12483674284))) (node (node (lf 13355835527) (lf 1482805) (lf 123709890928845) (lf 3326247)) (node (lf 696373) (lf 16980091061) (lf 61029808136231) (lf 1490998)) (node (lf 1368103) (lf 1646665) (lf 1974385) (lf 125358687682646)) (node (lf 15906218125) (lf 5839151123) (lf 1153060609606910172) (lf 15906218125))) (node (node (lf 4899282953) (lf 828762948696850582) (lf 140202833862875) (lf 3162431)) (node (lf 270359) (lf 4362575921) (lf 128108608659625) (lf 123156577386536)) (node (lf 127004935774343) (lf 119310502109321) (lf 9445818464106941382832) (lf 139653412798566)) (node (lf 35737416622121) (lf 118761551708356) (lf 1148555360443678942) (lf 35737416622121)))) (node (node (node (lf 9798992004) (lf 106114751783057) (lf 119311441764553) (lf 3260675)) (node (lf 1215997189231337478) (lf 12550824091) (lf 9445746397716005191840) (lf 3318163)) (node (lf 1297089473536073744) (lf 125907840344261) (lf 1639378441399468076) (lf 131953610063926)) (node (lf 8560118009301034123428) (lf 778311) (lf 17114783975) (lf 8560118009301034123428))) (node (node (lf 1543626759) (lf 3959857203) (lf 9224371956933029675162) (lf 3293463)) (node (lf 417811) (lf 139101174472891) (lf 55531914428452) (lf 105562780467216)) (node (lf 95119098552453) (lf 47833655336967) (lf 8523751535) (lf 126457259802696)) (node (lf 7315267629) (lf 132505178579145) (lf 1144052860663316666) (lf 7315267629))) (node (node (lf 7305658333200028598407) (lf 103916265447603) (lf 15101305037) (lf 3260715)) (node (lf 3691175955) (lf 4362526767) (lf 60480052314150) (lf 1753174)) (node (lf 56628540153895) (lf 40136872591368) (lf 62129789829168) (lf 139652339056726)) (node (lf 7449485359) (lf 14295916691) (lf 1153060608667254972) (lf 7449485359))) (node (node (lf 110512261111943) (lf 1107986675685179542) (lf 1843297) (lf 3309887)) (node (lf 2147663880) (lf 35738154827808) (lf 132506789388489) (lf 139649252048936)) (node (lf 127005875298439) (lf 8560262138234951729288) (lf 1007667) (lf 127005875298439)) (node (lf 62125695688721) (lf 52232641470535) (lf 141304358904033) (lf 62125695688721)))) (node (node (node (lf 303109) (lf 97318390276241) (lf 119311374647496) (lf 3350935)) (node (lf 26940249612297) (lf 35738222026805) (lf 1859683) (lf 3244397)) (node (lf 123708011454609) (lf 125907571875973) (lf 139104396091597) (lf 116561118134336)) (node (lf 8560118009301034107016) (lf 909327) (lf 16577781943) (lf 8560118009301034107016))) (node (node (lf 4765048839) (lf 11289668611578937106450) (lf 191323345518685) (lf 3227941)) (node (lf 12013756563) (lf 106115557138605) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 125905424130181) (lf 12027736550504451858438) (lf 140203907735783) (lf 117661971955796)) (node (lf 11879686309) (lf 132505178579089) (lf 68726792364093) (lf 11879686309))) (node (node (lf 2751537159) (lf 101167217918116) (lf 16980353237) (lf 3211569)) (node (lf 5838921751) (lf 8523276335) (lf 9076870068535266394310) (lf 1966192)) (node (lf 10846928735012546469894) (lf 119310502125765) (lf 141303419363565) (lf 138553498501216)) (node (lf 11879702695) (lf 981902380739747986) (lf 8523735135) (lf 11879702695))) (node (node (lf 900799099506311300) (lf 106115288719529) (lf 436900847076114464) (lf 3260741)) (node (lf 12684894363) (lf 1153027620096901296) (lf 1080992019110461640) (lf 117659824472116)) (node (lf 1384489) (lf 1786060) (lf 67076786634802) (lf 1384489)) (node (lf 62126769446957) (lf 51682885648406) (lf 141304224686273) (lf 62126769446957)))) (node (node (node (lf 11074084997) (lf 132503030833297) (lf 14832853203) (lf 3162383)) (node (lf 114910844559501) (lf 68723839311925) (lf 15436906723) (lf 3162479)) (node (lf 29139809902597) (lf 125908377182341) (lf 139104127590573) (lf 126456722931776)) (node (lf 163831125229612) (lf 7583965257) (lf 8389615675) (lf 163831125229612))) (node (node (lf 11208302727) (lf 12550856883) (lf 15101305051) (lf 3211559)) (node (lf 696339) (lf 139101174472877) (lf 1062977070777794724) (lf 138548129792016)) (node (lf 125906229436549) (lf 127008023044231) (lf 139654084813030) (lf 131955623329876)) (node (lf 12684992677) (lf 1080987069898653896) (lf 68726725247036) (lf 12684992677))) (node (node (lf 4899020805) (lf 3691405351) (lf 69825498701911) (lf 3178813)) (node (lf 118209782145171) (lf 1432213955031810094) (lf 9076870068535266164902) (lf 100066832859176)) (node (lf 96218610196615) (lf 128106595147913) (lf 9445818464107210014928) (lf 138553766936676)) (node (lf 16040452263) (lf 50583239802948) (lf 1153061709118619886) (lf 16040452263))) (node (node (lf 1155085) (lf 105565532897448) (lf 123710025212065) (lf 3162451)) (node (lf 990895282853200012) (lf 9445602263833815416992) (lf 1080992018976014504) (lf 139650057355316)) (node (lf 26940786647049) (lf 15906480325) (lf 2023603) (lf 26940786647049)) (node (lf 62126769446929) (lf 118211661586583) (lf 1157564759124345024) (lf 62126769446929))))) (node (node (node (node (lf 1106053) (lf 106114751783081) (lf 9076798002144061472918) (lf 3195139)) (node (lf 13758472325) (lf 1007675) (lf 123709622460577) (lf 3277149)) (node (lf 6509830161) (lf 1459221259681832964) (lf 68726792429613) (lf 123157516910646)) (node (lf 101716168319113) (lf 663623) (lf 1859763) (lf 101716168319113))) (node (node (lf 1543577607) (lf 8855234388183685070992) (lf 14967070875) (lf 3211543)) (node (lf 7674638256168252850312) (lf 11658900734477227950124) (lf 59930162274341) (lf 1179664)) (node (lf 10773348923201055662084) (lf 5839069255) (lf 69826572574823) (lf 117661166649416)) (node (lf 1417261) (lf 62127843385361) (lf 17114816731) (lf 1417261))) (node (node (lf 11208417415) (lf 3557187621) (lf 139103322218709) (lf 3162411)) (node (lf 5704687621) (lf 16980091053) (lf 60480052543558) (lf 1572928)) (node (lf 30239724216359) (lf 44535120453701) (lf 62129856946225) (lf 126458199326806)) (node (lf 8707709976289488437388) (lf 1522263958689046546) (lf 1153060609606910140) (lf 8707709976289488437388))) (node (node (lf 79791760605864921497911300) (lf 1107986675685277862) (lf 140202833862871) (lf 3211583)) (node (lf 188425) (lf 4362575905) (lf 132506789404873) (lf 125355600674856)) (node (lf 100617059360903) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 138554572243056)) (node (lf 26941189333009) (lf 120960574963908) (lf 141304359002353) (lf 26941189333009)))) (node (node (node (lf 73733) (lf 132504104607919) (lf 123709622509769) (lf 3293443)) (node (lf 96216999387271) (lf 16845856923) (lf 9445746397716005126304) (lf 3162467)) (node (lf 12953329809) (lf 112713432342661) (lf 139104396091621) (lf 138550679928886)) (node (lf 8560081976655523119240) (lf 909383) (lf 17114783959) (lf 8560081976655523119240))) (node (node (lf 2617368583) (lf 3557187603) (lf 1810525) (lf 3326241)) (node (lf 679955) (lf 12685107381) (lf 59380406452260) (lf 109960827043856)) (node (lf 125905692598437) (lf 56629748359175) (lf 69826572574767) (lf 131954818023496)) (node (lf 4094009381) (lf 114912724066449) (lf 2072701) (lf 4094009381))) (node (node (lf 1122313) (lf 103916265447589) (lf 16980386013) (lf 3309867)) (node (lf 5838659603) (lf 8523358263) (lf 131407277777095) (lf 1835104)) (node (lf 56627600613383) (lf 43985364631560) (lf 508967238280806448) (lf 125359358771296)) (node (lf 385063) (lf 14698602707) (lf 2089087) (lf 385063))) (node (node (lf 92918464454789) (lf 1107986125593821334) (lf 53332690051105) (lf 3350935)) (node (lf 12550627475) (lf 106115288670369) (lf 132506789388457) (lf 105565196386356)) (node (lf 819750800968704134) (lf 8560262142083443769480) (lf 811091) (lf 819750800968704134)) (node (lf 35737416605737) (lf 47834326425623) (lf 141304358904001) (lf 35737416605737)))) (node (node (node (lf 565253) (lf 132503030833321) (lf 123159866687688) (lf 3178761)) (node (lf 2951623176328392572936) (lf 68723839311931) (lf 6913040483) (lf 3260781)) (node (lf 1351717) (lf 125908377247941) (lf 139104396091565) (lf 117660629778496)) (node (lf 385069) (lf 495447641426542606) (lf 16577650871) (lf 385069))) (node (node (lf 2582715319200744800263) (lf 12282405043) (lf 191323345494100) (lf 3309861)) (node (lf 14161240211) (lf 12953559221) (lf 1062977070778040484) (lf 125353990062096)) (node (lf 99517413499013) (lf 127008023060679) (lf 132507192058031) (lf 123159530176596)) (node (lf 12685025453) (lf 132506252353737) (lf 68727664902236) (lf 12685025453))) (node (node (lf 4899020807) (lf 103366241173668) (lf 16980353229) (lf 3244337)) (node (lf 47832446984211) (lf 1432179869768663086) (lf 9076870068535266394278) (lf 2064508)) (node (lf 10847144907794660253702) (lf 119311039013063) (lf 132507192107217) (lf 139653010145376)) (node (lf 11879702671) (lf 1744981) (lf 69827176546398) (lf 11879702671))) (node (node (lf 900812293645844612) (lf 106115288703145) (lf 53332622934048) (lf 3293509)) (node (lf 103364831690892) (lf 1153027620096901280) (lf 1080992019110461608) (lf 123157382692916)) (node (lf 26940786663461) (lf 14027432133) (lf 2056439) (lf 26940786663461)) (node (lf 35737416572945) (lf 47834259308566) (lf 141304224555201) (lf 35737416572945)))) (node (node (node (lf 13221568645) (lf 106114751733905) (lf 16846135515) (lf 3178773)) (node (lf 6493974569610265067656) (lf 68723839311917) (lf 1876069) (lf 3285391)) (node (lf 55528894308389) (lf 954875284611965060) (lf 130307497500845) (lf 131954281152576)) (node (lf 1433773) (lf 7584096337) (lf 8523833403) (lf 1433773))) (node (node (lf 13355786375) (lf 12282388627) (lf 139103053766869) (lf 3227943)) (node (lf 5704687635) (lf 16980123837) (lf 1892455) (lf 139647641436176)) (node (lf 810742502202318980) (lf 117661167575174) (lf 131957436235950) (lf 138552693194836)) (node (lf 11611185293) (lf 1080987069898621072) (lf 141304224768237) (lf 11611185293))) (node (node (lf 2751602697) (lf 3691307031) (lf 8523620447) (lf 3244349)) (node (lf 118209782145159) (lf 1432213955031777326) (lf 9076870067985174806694) (lf 105564391079976)) (node (lf 127005338443943) (lf 119311039013061) (lf 9445818464107210014896) (lf 139653278580836)) (node (lf 16040452239) (lf 121510599237829) (lf 1153061709118619870) (lf 16040452239))) (node (node (lf 147337511018500) (lf 105565532881064) (lf 141302345490649) (lf 3227987)) (node (lf 120958896783500) (lf 1613893) (lf 1941613) (lf 105565330604086)) (node (lf 26391030841380) (lf 13758931085) (lf 2056419) (lf 26391030841380)) (node (lf 91880723694654925561987088) (lf 9076798002144061571270) (lf 1157564758318907584) (lf 91880723694654925561987088))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfca3b6c32b07e5 0x9b23b7c33108b6 0xdd2132c2650afa 0x8dc134426d88d2) (w 0x1dce09882588ee3 0xf723bac3c307e9 0x22a3bbc5b70ad6 0x15c4130477986fe)) (q (w 0xcac1fc477b8996 0x192c16a819c8efb 0x1dfe00286090c16 0x1e062be858709ad) (w 0x95c099812b0a41 0x3ca3c1c58906fa 0x1e1607c81010512 0xf8a3c3c57307e9))) (q (q (w 0x17123c4c5c50b02 0x163c201478b8b42 0x1e3e2cd85ba8f1b 0x1006200857b080d) (w 0x131a203c69f0c81 0x17ac2e44641892e 0x1a7c34b47918b42 0x1e4e2d085c88d2f)) (q (w 0x12b23cac2b90f21 0xcdc26d47978ade 0x1b342cb82688f33 0xcdc202479b8d8a) (w 0x1e7e2cd85d68f3b 0xfcc3d0c56b0bad 0x1e9618583e08f47 0x10023d3c5a10b8d)))) (q (q (q (w 0x1e4a3d4c4670672 0x15f412947ab8bd2 0x1ebe10981a48f5b 0xbf23d8c30b07d1) (w 0x13fc2e547b38442 0x143c2e647b5885e 0x1846308862c8f6f 0x94a316c16104d5)) (q (w 0xe543d147b98476 0xce400643918722 0x1ef615c85c88f77 0x19460ce86150ca1) (w 0x12b23dfc3c907c5 0xb142e447c18ae2 0x1f162d281a48f87 0xf8a314c6a10c51))) (q (q (w 0x14542e647c788aa 0x114c1f447c988ae 0x16843e147cb8616 0x1f3e11f800c8f9b) (w 0xf9a3e8c2c504a5 0x17323e9c2570b12 0x17d417e47d589fe 0x143c2ae47d78442)) (q (w 0x15ec2c4826a8fb3 0x1f762d1842c8fb7 0x64a327c64f0339 0x1f0a3efc4eb02ca) (w 0x3c421647e1889e 0x149c26347e387a6 0x165c13547e5892e 0x1f4611b87d08fcf))))) (q (q (q (q (w 0x1fa627982210325 0xbb23f5c10305d9 0xc4425c47ed83fa 0x1fc62d5858a8fdf) (w 0x1432586a10c11 0x12e40e085228fe7 0xb0c0d247f5896a 0x1fe621783e68fef)) (q (w 0x92a3fbc2b10fed 0x15a425547fb8456 0x1ffe22e83f28ffb 0x12da400c51b0969) (w 0x16942c548038a36 0x21405042418482 0xacc16381a4900b 0x20262d187e2900f))) (q (q (w 0x184a405c11f0959 0x8ec05c46138c2a 0xf742b784a88173 0x203611e858a8c2b) (w 0x692407c11f02fd 0x166c2db4811847a 0x20562d1858a9027 0x205e38d83010e25)) (q (w 0x206638485010e19 0xdd240dc3a308f5 0x157240ec55f0a32 0x69240fc5650376) (w 0xa7417648218b52 0x209606a83f89047 0x3b2413c5050b71 0xe6423d48298196)))) (q (q (q (w 0x182c30480049057 0x182e02f80ec8c13 0xd323f8c3cf0fe1 0xc04380482d80ca) (w 0x2044134482f8e12 0x94191481182d2 0x20ce11b82509063 0xd3a41ac15f0349)) (q (w 0x20e603288378746 0x67241dc21f05e5 0x192c0ce47f38fe6 0x20f62b484a88c97) (w 0x69241fc2a90349 0x16ea420c2c1055e 0x21161ee88438ad6 0x95a423c3010695))) (q (q (w 0x7e440748498b06 0x21360de82529097 0x40205ac0b50485 0x18435442438102) (w 0x147425b46a980ca 0x18143018004909f 0x181606583f88c07 0x3b2428c45908ed)) (q (w 0x16842ee485381a2 0x215e115826090ab 0x98242cc42f07c5 0x12e242dc3f70ae6) (w 0x14042db485d863a 0x218608f818090bf 0x2182431c56d0b75 0x8fc2c5486580ca)))))) (q (q (q (q (q (w 0x58c36f4867879a 0x2141de48698dfe 0x100a435c09f014e 0xa342c5486d8792) (w 0xa842dc486f851e 0x7dc17648718a0a 0x21d60fe86a690e7 0x20fa43bc3a30da9)) (q (w 0x40c247483f856a 0xbfc1f44879885e 0x21f61e483e490f7 0x157a43fc5710955) (w 0x24a440c56506f2 0x1940c1488383b6 0x221e2b784c6910b 0xadc17b488987ee))) (q (q (w 0x160c0da82509117 0x175a446c1bb0b8e 0x1c071488f8a4e 0x14ec0d248918012) (w 0x7640db82269127 0x69244ac2fb05ee 0xbec17b81b70556 0xf3c23183fe912f)) (q (w 0x3741e884049133 0x119c2ef489b8b2e 0x17c357489d8b2e 0xaec0d2489f80ca) (w 0x125c26442ab8556 0x228e08b82589143 0x135a452c56f0995 0x83c44b48a78936)))) (q (q (q (w 0x15a4263489785f6 0x22ae1d584929153 0x22b6231843d0919 0x137a457c5010b71) (w 0x12ba458c525064a 0x10bc1f448b38a02 0x22de1d38350916b 0x75417d48b980c6)) (q (w 0x17242c182529177 0x22fe19284da917b 0x132a460c16904cd 0xfda461c4970656) (w 0x14942eb48a5914a 0x231e217878e918b 0x21b2464c59104cd 0xbfc256486d8816))) (q (q (w 0x22762f8889c9197 0xfda466c50f0b8d 0x17dc3f048cf8656 0x234e01f84da91a3) (w 0x177246ac5270f3d 0x235e2c684df0afe 0xd4246cc58704a1 0x161c12a48db85fe)) (q (w 0x184e309800491bb 0x136a46fc4670801 0x126c27088e18b26 0x23960dd84ba91c7) (w 0x20fa473c06306a1 0xe9c2a948e9841e 0x22ee45d826691d7 0x29a476c16d04d5))))) (q (q (q (q (w 0x4f412a48ef8772 0x23ce0ee826691e3 0x23d62c885a10bba 0x1dc2460c5951181) (w 0xc941f948f78b2a 0x2136426825491f3 0x9923c6c4670f19 0x149c2a648fb828a)) (q (w 0x228e14988a291fb 0x23fe0fc81f70d75 0x132a480c0210201 0x16642e54903892e) (w 0x16443b8490589fe 0x8dc47a87f6920f 0x242641085dc91eb 0x1d9a485c3110281))) (q (q (w 0x1cf2486c6bd03f6 0x27a358c6b103f6 0xf8a487c03d0086 0xc3425a4911888e) (w 0xab40d249138a22 0x7ec38f4915857a 0x14e441049178d5a 0xbda48cc5e30bbe)) (q (w 0x12ea474c2fb11d2 0xae417b491b8afe 0x17842bb85e2923b 0x1cc4180875c8bc3) (w 0x840df81408bc7 0x1de60118778923f 0x2d2441c0431105 0x9c448340b5851a)))) (q (q (q (w 0x1ea620787a8851b 0x22323efc06d0fbd 0x1654408488d8586 0xe4623083909023) (w 0x12307c60f0009 0x183400246078c0e 0x1836323819c800b 0x672323c6490339)) (q (w 0x196c11a419d8c9a 0x192633f83c6846b 0x12621e3c67d078d 0x1a8c33244998d1e) (w 0x1876351861c8c9b 0x1a7231dc6a30c75 0x1a8c306465b8d46 0x8d635182348c1b))) (q (q (w 0x12621e3c6a3078d 0x1a9431944998d46 0x199635286828c67 0x181a33ec6a50d25) (w 0x1a9432346078d4a 0x188635086208c8f 0x18fa31ac6a10c69 0x1a84339463f8d42)) (q (w 0x19ee350867a8ce7 0x19d2324c6a10c91 0x1a7c30d46758d3e 0x196634f86588c37) (w 0x672002c69f0009 0x1a3433b419d8d3e 0x19fe34686888cef 0x18e2307c68d0c1d))))))) (q (q (q (q (q (q (w 0x19bc32246398cde 0x189633786248c8b 0x992317c66f0c5d 0x13fc25d466f9022) (w 0xf9421785850b7a 0x47c257468387d2 0x47c3e0824a8d13 0xf34189800c8d1b)) (q (w 0x1a3e22383e307d2 0x13b41db831506e1 0x1a762ca84da8d27 0xec42ae469f82c6) (w 0x11941ba46a18a22 0x1a960e185c88d47 0xdf42c087c18a42 0x20463c483e307d2))) (q (q (w 0x6d40a14921888e 0x59427587df0322 0x1bc419586f88323 0x248e2d085de8fbf) (w 0xfe41e2832d0c11 0x149c37c492587ea 0x4c412a46f98df6 0x1f042e24927846e)) (q (w 0x24a602f81848f83 0x47c125492b83f6 0x24be17f83e6925b 0x24c6457856d1259) (w 0x16da499c1091035 0xd4249ac4ab0ad2 0x45c25649378746 0x24e61ee856f04b2)))) (q (q (q (w 0x24ee1c081c10a41 0x17342e481bb0f89 0x5240a787f28f8b 0x45c0a2817e927b) (w 0x24fe11b883304ce 0x6924a0c23904a5 0x182210cc219041a 0x17442ba4943819a)) (q (w 0xe7c2a985510946 0xb4c327860f015e 0x52c0a382570452 0x60c08b811b0242) (w 0x172a4a2c0eb030a 0x21412b85210b06 0x251e080891f0106 0x25261cf845f08e5))) (q (q (w 0x36a4a5c14d1141 0x154a4a6c0050c56 0xb823dac47b0f6a 0x60a4a7c6470cce) (w 0x11e24a8c0ed04be 0x25562a889538baa 0x1b424abc1f905d9 0x2f43f94945928a)) (q (w 0x60c08d81210296 0x25143624959830a 0x864355495b84e2 0x25742cb893e92bb) (w 0x256c4a082f3128a 0x255249fc103020e 0x24fe49f8941873e 0x2532315c0050c55))))) (q (q (q (q (w 0x60c06180bd0062 0x9c4362495581da 0x1aaa4aec2f312b7 0x17ac36c495f821e) (w 0x184a49fc93f12c3 0x3b406180bd01a2 0x16c02a861292c7 0x11e24b1c0bd12c6)) (q (w 0x1b324b2c39f08be 0x25144a0493f927e 0x40c4ad82f6928b 0x25a605e860892cf) (w 0x24fc4a289671281 0x13fc3d386d89283 0x248a4a2c39f0aa6 0x10bc3ea496b8b1e))) (q (q (w 0xb7a3eac47b0aa6 0x1f5216dc2db0336 0xe7c2a942df873e 0x25b613888328fab) (w 0x24fe49f89411289 0x1b1a4a0c3810a41 0xe7c3da49458212 0x24fc4a285a112df)) (q (w 0x17fc4a282de92e3 0x24fc2a2846d12e2 0x24fe2d285c885bf 0xa9c4b8c19d0cc1) (w 0x1a9c22a894692e7 0x12ac090830492eb 0x9c412949778952 0x941904979846e)))) (q (q (q (w 0x160c206837d04ae 0x17242e683e307ce 0x95a4bdc3c908aa 0xe042e4497d846e) (w 0x260622887a492ff 0x252216fc2c505bd 0x24142eb498388e2 0x11bc29689058a96)) (q (w 0x25264c18949085e 0x260e032830106a1 0xbe24c2c14b04c1 0x261e36c86c70bd6) (w 0x261a4c4c5eb1245 0x261e08181f903c6 0x261a4c5c4ff0a95 0x9c413449499292))) (q (q (w 0x263613887d0930f 0x2526162894905bd 0x1b624c7c10f0d4d 0x11ec21789918f22) (w 0x152a4b2c965073e 0x259436349938726 0xb144a482df03f2 0x250e068894285bf)) (q (w 0x8cc064494984c2 0x18840c081211292 0x265603280ec92cb 0x12a24cbc40d0f8d) (w 0x40c17c49998a02 0x2676218847a9337 0xa8a4cfc59b115d 0xa0c4d0c60d0cba)))))) (q (q (q (q (q (w 0x10c4141c5bd0b6e 0x1c3c38489a38a02 0x91408182f304e2 0x10c41cf847a934b) (w 0x24d24d4c70f134f 0x24324d5c5010862 0x15242db490d821e 0x2434218859d08f6)) (q (w 0x15405e86090c96 0x7a42a280ed00b6 0x32c3cd490d83e6 0x26a41388237121a) (w 0x26944d4827105e6 0x78c0fc81e903e6 0x43c179479b85be 0x1ac43818271121b))) (q (q (w 0xadc0f185450f36 0x15b407282608d63 0x26ac28081770b6e 0x30c4b4479b8862) (w 0x1674130864b0296 0xa044d049698ada 0x1b424b4c9690b76 0x1b5a3cdc6d70f36)) (q (w 0x192a3cdc79b134e 0x12ac0be817712ca 0x1b2a4d2c5690b3a 0x1ac616f86b10f36) (w 0x1c8438d89a30e29 0x7e40f481f30d62 0x1f52358c2df048a 0x674335479b8a02)))) (q (q (q (w 0xa043eac2dd033b 0x26a63cd86d09347 0x1ac416f89ad8dae 0xa4c4be87008d63) (w 0x45c0be88af06a2 0xbfc25484af0ad2 0xf241f183e7081a 0x8c190497d8a02)) (q (w 0x26be08083e706fe 0x40c1e487bf081a 0xf5c4d288af0526 0xa0c217847112fa) (w 0x7e40f481f30a02 0xf8a4bec6d7048a 0xf2438989b1881a 0x14044c984789367))) (q (q (w 0x1b4436b897d073e 0xc12358c6b105be 0x25f60c284af00b6 0x18da4c9c59d0b75) (w 0x163c2f249b58c1e 0xb7c35889ac936f 0xd9404780a68d63 0xf9c0d2800d06be)) (q (w 0x8e411d89af07c6 0x20404182570b12 0xadc0878101123e 0xa0c21784310e6a) (w 0x7a40f986b30e2e 0x9140f181fb03f2 0x1e6c3a2850102ea 0xb7c35887450e96))))) (q (q (q (q (w 0x1954169864685bf 0x1ac60d6835f840a 0x1e9a3cdc5f50da9 0x17d417c49ad8bd6) (w 0x1b1c16281030daa 0x8dc13e49b98212 0x6024ddc25904ae 0x26f602a80ed0062)) (q (w 0x26fe23d838908ed 0x1b5c16f81e31372 0x142c33e86549383 0x60233ec1ad040a) (w 0x17d44bd49c380b6 0x5d415c86cb12ea 0x194a4bac1070206 0x2716102897b8c1a))) (q (q (w 0xffa4e3c017095d 0x142a4e4c593066e 0x184c33c450b835a 0x265a4e5c017060a) (w 0x187c06449978792 0x103420149cd8c06 0x5ec13049cf8792 0x4844e349d181da)) (q (w 0x274e1c4847a938f 0x25aa4eac1690fed 0xc0c31549d78bce 0x2ac4de84af01b6) (w 0x1d92315c06501da 0x7743fb49d593aa 0x276e2c785de93b3 0x277630782c90c9d)))) (q (q (q (w 0x9c417a82b51231 0x37400649df8bde 0xadc4ae49e181be 0x42408186c712bb) (w 0x3940e5896893c7 0x72c1414969835a 0x278c4b485bd0356 0x25a608481e3048a)) (q (w 0x26924f2c1ad1345 0x16f42db81ab0396 0x16744f285ba934b 0x72c4f2c1ad138a) (w 0x25a422f89e3134a 0x78c1228109020e 0x36c00080c892d3 0x279e0d585bc934b))) (q (q (w 0xa5c4c949e98a0e 0x27b6251857493d7 0x270416f896913a5 0x72c14089c492d3) (w 0x279414149d38f1e 0x41c08481cb13d2 0x11dc084810713a6 0x9144e089e912d2)) (q (w 0xcc265496985be 0x7340e488a09383 0x274e24b84aa839b 0xe344f2c393098d) (w 0x3b4055861293d3 0x27024f7c17d0242 0x182432b49c18062 0x8140cc82dc93e3)))))))) (q (q (q (q (q (q (q (w 0x19a60e586690cae 0x2386273833711c1 0x270a4f9c5350ac9 0x1a4434d860313de) (w 0x27be3fb82569387 0x27d613882b91065 0x106e20d838106e9 0x1c3c37f85f50e19)) (q (w 0x27e605e843693ef 0x2be1ec80af078d 0xdc1ecc0bd0c05 0xde1ca838f086e) (w 0x1dc41cac2710d8d 0x19942eb80370196 0x271432a86530b3e 0x5f40bb8121040a))) (q (q (w 0xde0e585970352 0x8dc2cb839504cd 0x5140758180872b 0xb7c0838037072a) (w 0x19961c585d6806f 0x72c0d489c50b3e 0x12ac2b4866493f7 0x72c33e89fb13fb)) (q (w 0xf244d849fb88f2 0x27fe16289ba9363 0x5d43b882710e42 0x17c07680cb0b2e) (w 0x280e0a2826e9403 0x32c50081170302 0xdc4fd805f01da 0x27dc2cb823708be)))) (q (q (q (w 0x181a500c2df12d2 0x1954502c0d1019a 0x5f4090820501da 0x1ac42544a078352) (w 0x9844b2857107b6 0x81432b817702fa 0x81432a8a050352 0xc12358c1a90242)) (q (w 0x10dc1a786870cea 0x5ec4e383db071e 0x97c0c0496584c2 0x175c4b280e9138f) (w 0x12ac25785710ad2 0x41c23886b10cfa 0x281c4fe46b18396 0x12a233ec1cb0cfa))) (q (q (w 0x19f24b2c97707b6 0x117c35884790742 0x25a416f82451402 0x1bfc15c89668cfb) (w 0x91435880370e1e 0x25a4237867d05be 0x95c2c185c8806f 0x27ea358c2b90cfb)) (q (w 0xb7c22f84790742 0x194434d4037806e 0x15a42eb49678a16 0x19e41cd838b12ca) (w 0x79416589670ca2 0x117c084847903de 0xde01b896905be 0x25de2f385eb0e3d))))) (q (q (q (q (w 0x25dc39185f50ed1 0x27ee1ed89ca92ef 0x8c432a8a0504c1 0x1daa4fec9c5040a) (w 0x25dc3b387210bde 0x26ce4d9871492ef 0x280613882b704b1 0x10da502c5350bc1)) (q (w 0xf6c18286730d0a 0x1944fd84ac940f 0x274407685710466 0xae44c849d1937a) (w 0xdc363842f0dae 0xcdc26a499192d2 0x282e2f386d49413 0x1c32506c4971381))) (q (q (w 0x2752507c7110bce 0x165c11b826f1416 0x282e17189bb141e 0x2152507c3c907cd) (w 0x19f413789d513b2 0x1b142cb86d7046e 0x2756065894d141a 0x25345068a0b0dad)) (q (w 0x5d44ea80ab0196 0xdc4b4842f05be 0x3b40558121022e 0xde4c8810902fa) (w 0x1a644e1867f13f1 0x5ec50384af0a16 0x26f4076806500b6 0x270e4e9815882f7)))) (q (q (q (w 0x181c34d863d0a16 0x39c0c080ab0c26 0x4240f2817b137a 0x1a4431d815893ab) (w 0x12bc256850b092e 0x275402d80170302 0x25a416f8037137a 0xde4c881e50212)) (q (w 0x27724eac2c90c95 0x48407680cd01a2 0x27760f781e502fa 0x142c25783db1399) (w 0x10da4fcc6130d36 0x142c34c8a0b8cfe 0x27e40618017095e 0x27744de817b019a))) (q (q (w 0x25a416f8245006e 0x171201bc9910212 0xe8404b417b89fe 0xe864ae89b2812f) (w 0xe844c8c065069d 0x11c423785d7071e 0x10c421781e30206 0x184406d43a18b36)) (q (w 0x12b424b81590c86 0x2ac4e680170c23 0x117c33284789367 0x141c0d585b88ccb) (w 0x41c1af83a093bb 0x166c4ee86650396 0xe86084866486bf 0x27f21afc59b06be)))))) (q (q (q (q (q (w 0x78c08389e30396 0x27e609081770352 0x16e22d8c5b113d9 0x8dc4c3483d907a) (w 0xc142d8883c930f 0x27b61cd834e8b63 0x66c11a82a30b62 0x197c03f8097040a)) (q (w 0xf1c33a861b0cb2 0x18840688033005a 0x3244e6861f0c46 0x9144fc80ed0156) (w 0x4840be81a90862 0x1b244d886ca805b 0x66e2178431012f 0x2ac4e6803313da))) (q (q (w 0x484016810901da 0xb6218824502fa 0x3211ac0ab1399 0x16d425745b1804a) (w 0x5c30881808c3f 0x91411a800300b6 0xe08489bd0862 0xc07680650335)) (q (w 0x16c4e340038212 0xc0cdc9d1046a 0x91408481e5137a 0x25a401b802d0862) (w 0x19404b400385be 0x188e12282348c23 0x564102863f0cad 0x12bc0e48497035a)))) (q (q (q (w 0x16c00b8181095a 0x26cc0c046238c46 0x914311805f03ce 0x188c30880ec8c47) (w 0x188e0f189e3137a 0x66a32bc3a506a1 0x66e2188245137a 0x19d628387fd13b9)) (q (w 0xe5c25083510669 0x23429985750b72 0x3ac0a5814d1346 0x98430e865b015e) (w 0x19ec2ce82310ca6 0x72c33489c5040a 0x11c4237867501ca 0xc311819b020e))) (q (q (w 0xdc218835f005a 0xe16f8969085e 0x214a016c16904dd 0xc368403780aa) (w 0x23600a81808007 0xb82057c1ad13cd 0x191c333819b8cca 0x1802102c2ed0502)) (q (w 0xb862ef85e50a6a 0x8140e786110305 0x10bc2d982ed053e 0x26f44e1420585da) (w 0x101c08d81b302fe 0xcd6333866b0c8e 0xd7e176828112e5 0x25f40ac86450cf1))))) (q (q (q (q (w 0x5fc4de862b13a6 0xbb41af811b0366 0x48402d818486bf 0xa9c50586628243) (w 0xf24206879c8943 0x9140cb84a08a67 0x8141af82ed0502 0x5e41304205848a)) (q (w 0x183c4be8233019a 0x484306864f0ce2 0x5e62da829f00ca 0x46c0d98a07095d) (w 0x1940bc84a10242 0x81401b8951059a 0x5e61768281048a 0x6cc25585690335))) (q (q (w 0xa0419a89730236 0xf620cdc2450862 0xa9c4aa865d00aa 0xa04122819b032e) (w 0x5e4218812105da 0xf6c257419b8006 0x1984153811b0366 0x66c05e8037000a)) (q (w 0xa0409081790862 0x16001824505da 0x60c07680310469 0x10bc12281210c22) (w 0x5e62cb89868243 0x4820cdc1170309 0x17bc17c41218006 0x25dc3e68722840b)))) (q (q (q (w 0x88c17c43358e42 0x1c344fb86ab12be 0xadc02f8979056e 0x27dc33e870e86bf) (w 0xd7c0cd82b71402 0xc16f86c7085e 0xd7e0908431000a 0x172c1cd84ff12c9)) (q (w 0x117c2cc856908f2 0xb1419a86710cca 0xdc21787210c06 0x3fc00480f2866b) (w 0x128648f814107b3 0x1ac428b85a50b46 0x16ce2fa85cd0f86 0x16cc35d810f128d))) (q (q (w 0x187610781a48b67 0x1b5c02f81750b65 0x2f419a8951056e 0x484218835f0186) (w 0x10bc00182df000a 0xbfc50786ca800b 0x11c4308809706a2 0xbe2090c005085e)) (q (w 0x145c2d2861d056e 0xadc2fa85cd0f86 0x251436b81030daa 0x10bc00281210862) (w 0x4864df800585be 0xa0c253839b06a1 0x46c0c18109028e 0x1aaa19ac065030a))))))) (q (q (q (q (q (q (w 0xe541afc70d0446 0x91419a895d072b 0x51408381090206 0x26ba19ac0650306) (w 0xadc4ba873f0792 0x25c1a283350206 0xc0028121128a 0xa044ac409785be)) (q (w 0xadc4b686c4866b 0x129c19a88448b67 0x46c0c181470506 0xe544f14335830a) (w 0x24e21cac1070212 0xe52308c4a712b6 0x3ac0c18145066a 0x188e0848245072b))) (q (q (w 0x18ae35f82230ed1 0x51c31582d312b1 0x6140c181170b66 0x1b5c4dc879101d6) (w 0x25140838623056e 0xc16f8121012e 0x106c4d64097800a 0x69220dc2b912d6)) (q (w 0x251409045b38422 0x110422983748c47 0x9141ca86cb0c57 0x42404b800505be) (w 0xe5600186230242 0x25dc36b841b0db1 0x42404b82df072a 0x6121cac6230242)))) (q (q (q (w 0x1b2c07583350c22 0x166c2db8109048a 0x88c4dc4335856e 0x41c36b86d50d4e) (w 0x188c1ca862b066a 0xb7c00280970242 0x179c3c940038006 0x25e0658a02800b)) (q (w 0x1fca001c0030da1 0x10c423b4121853e 0x7940f7864e85bf 0x14dc0b484d6866b) (w 0xe00186cc872b 0x16444ef821b1231 0x24c051441b8bde 0x188e2bf85e48c23))) (q (q (w 0x165c19c80df0809 0x16842f385de8673 0x194e1e484088c8b 0x242232dc5ef1231) (w 0x19762f7821b041e 0x132a334c2b712f1 0x53424b894b071e 0x10341e489c88cf7)) (q (w 0x242619284008f9b 0x136c26a81dd0349 0x172428b857f0b4a 0xcdc1b749558b9a) (w 0xdec190495989ce 0x257600483e307ca 0x13724afc5a50b8d 0x12407049658a6e))))) (q (q (q (q (w 0x13524b4c40307fe 0xb1433e496b8afe 0x25d6280855292db 0x11e230ec21b0c39) (w 0x160c12a497d874a 0x32c19284089367 0x24e414988449373 0x10c42808614937b)) (q (w 0x271611182fc9387 0x271e12b891f01ed 0xbb24e4c2110149 0x7c1b349d1853e) (w 0x107c2d649dd86de 0x1454228878a883f 0x278e420825293bf 0x279e48f858904ad))) (q (q (w 0x11e232bc0610cad 0x27de1cd834b071a 0xc824fcc32913c9 0x27a423c49fd86fa) (w 0xc1c33b869893d3 0x54c1304a018a12 0x193c325860f1286 0xe2c1c384c6940f)) (q (w 0x2924f4c9e91417 0x99a00dc0a70036 0x11a41ff4a1182b6 0x285614e85b89427) (w 0x285e222843906e9 0x2c40794a1987c2 0x183434885089437 0x25f6083897c943b)))) (q (q (q (w 0x215248ec5f71239 0x17cc2e24a1f8b22 0x288e22383e89443 0x26f2512c50f0b89) (w 0x165447649bd8602 0x289e280883c91db 0x14d432e4a298602 0xc041a6465d8b1a)) (q (w 0x28b601f83409457 0x159a469c03d11a5 0xa745134a2f8a22 0xbd42ac89ac944f) (w 0x156642a8539122a 0x11e2518c5eb10a9 0xea423d4a338746 0x28de11d800c946b))) (q (q (w 0x28e62948329098d 0x242a428c10310a1 0x19c4183490b8626 0x4e425b43078c06) (w 0x126c25b46718a26 0x28f61e083f49477 0x5c2485c90b07d1 0x11543c84a3f808e)) (q (w 0x14b42eb4a41857e 0x33c06986129487 0xe461c88396948b 0xbf21cbc52d064e) (w 0x208210cc10f0432 0x291e2f085df11e6 0xf82524c3010959 0x242a525c4110622)))))) (q (q (q (q (q (w 0x102c3df490b8822 0x22de03088b68f7f 0x5c2526c90b04a9 0x111c2e64a4f83aa) (w 0x294e06a83f694a3 0x162a3d9c2770f65 0x8ec2d84a558936 0x295e1f3825904a6)) (q (w 0x14e42f04a59856e 0xedc207848894b7 0x297e18983e894bb 0x17cc530c3bb091d) (w 0x163429a85da94c7 0x299e043878494cb 0x1732534c5931411 0x164c3ce4a6b857e))) (q (q (w 0x29b615f85c88f3b 0x172a537c31107c9 0xaf42e34a7188aa 0x12f215ec51d0b42) (w 0x42423b4a738622 0xf8c1bd83e494eb 0xffc024840294ef 0x29ee1be852094f3)) (q (w 0x122253ec50f096d 0x3b253fc39908b2 0x10344c04a8180c2 0x2143c249818792) (w 0x15dc2c08a789507 0x2a1e1d5848a950b 0xf8a544c31107d1 0x143c4af4a8b879a)))) (q (q (q (w 0x2a360e2852292bf 0x1f72547c49b0971 0x17dc3de47dd88c6 0x11942d3842c9523) (w 0x164c19b84dc9527 0x209e14f8826952b 0x2a5e0fe83a70aa1 0x29e254cc1c30a45)) (q (w 0x7e42a84a9b879e 0x2a7e14e824a953b 0x1eda550c0850151 0xb144664aa3858a) (w 0x5d427c4aa58b42 0x2a9e1a083fe89f3 0x1eda554c3cf0805 0x165c1374aab8be6))) (q (q (w 0x143c2f385c4955b 0x17a43c54aaf8b42 0x58c1354ab1888e 0x2ad611b82549567) (w 0x4fa55bc63f02b1 0x9cc1294ab9837e 0x9cc0998ab49577 0x2afe3c38260957b)) (q (w 0x2b06226808501f1 0x98416480ab0fe5 0x8e41284ac3859a 0x81c3d74ac58266) (w 0x14dc105855e8f5f 0x99a2afc5cd100e 0xf0c1fb4ac78b2a 0xdc401f83429593))))) (q (q (q (q (w 0x163426a434386ce 0x14ce2c985329597 0x1372406c5951019 0x4fa566c5350b1a) (w 0x7440aa4acf804a 0x1a7a568c4c70996 0x10c44224ad38936 0x2b5e1e680b895ab)) (q (w 0x1f7621d83cf0fb9 0x1cf256cc3ab06e9 0x284a56dc0c508aa 0x12ea509c58f079e) (w 0x13945694add8a3e 0x161422287a495a7 0x3644c281268f4b 0x193c325860f0c6a))) (q (q (w 0x2b860d885bc95bf 0x92a571c1df0a7d 0x22ea570c2a115c2 0xd41fb4ae58b06) (w 0x1582573c0d904c2 0x37c3164ae986ee 0x249e13989268c5b 0xfd2453c169114d)) (q (w 0x17c0c047a18f42 0x2bb62c4825495d7 0x112e22585210b8d 0x29ba577c139109d) (w 0x2152578c3c9081a 0x172a579c5350b1a 0xbb421784ff0526 0xea4085847b0aa6)))) (q (q (q (w 0x126c504410b83fa 0x149422c85e09413 0x2bde2c0840895eb 0x259257cc5090b71) (w 0xaa4562496582be 0x14942a54ac584ee 0x2bf607283f895f7 0x12d257fc31107cd)) (q (w 0x7142904b0186f2 0x16041f34b038706 0x2c1e22a85c8960b 0x1ffa53ac45d14e9) (w 0x2c2633283870ad6 0x1e82453c595114d 0x32c2c383f91162 0x22c62ca826504ce))) (q (q (w 0x4241764b0b88ba 0x14541d88566961b 0xf242058910961f 0x2c4e15f87c89623) (w 0xc8258ac5990bbd 0x11241f14b1786fe 0x2a361c18a8c9633 0x2bca15ec5eb0579)) (q (w 0x10443d24af38bce 0x2c4e2fa8b128f4b 0x2a92316c5970c59 0x4445604aa58bce) (w 0x259627489649583 0x23a2347c4110d1d 0x1c0c84b1b84e2 0x19162c886448323))))))))) (q (q (q (q (q (q (q (q (w 0x19d2474c5ef11d1 0x11841cb46758352 0x291e2c88a46872f 0x1562170c58d05c1) (w 0x213452645598bde 0x157e274855e949b 0x1e603c800700f5 0x1ee26c857909b9)) (q (w 0x64226cc3cd12b9 0xe741cb419180da 0x137624b880a872f 0xdd24aec44f1545) (w 0x168c1f38aa386fa 0xb143e185cd0b02 0x2c0c0804b1d88aa 0x1fca590c5cd163f))) (q (q (w 0x72c14080ab1382 0x8ac130817f0496 0x6ac1254b23829a 0x5341158b2302fe) (w 0x125c0a68181001e 0x1540c04b23823e 0x17b45304b25829e 0x2c9e0a6826094c3)) (q (w 0x2ca62d184430f85 0x124a595c37d0b99 0x33c1fb4b2d8772 0x2cc61958b2f878a) (w 0x29dc01284b10641 0x29de19584c6804b 0xf044974b33892e 0x2cde1f9834b166b)))) (q (q (q (w 0x2ce62d085910b15 0x2cee28b82c30b99 0x2cf61db84110911 0x112459fc1130925) (w 0x2d062fc83b70822 0xf8a5a1c33107e5 0x2d1e1f38b4586aa 0x2d262c783cf0811)) (q (w 0x2d2e06b823304c1 0xf742dd80170241 0x2d360d481288243 0x1b625a7c0d5157d) (w 0x1eba5a8c6cd08ba 0x28cc36a4b538552 0x2d5e29d807a96ab 0x137a3fec7fd115d))) (q (q (w 0x172a449c58d1126 0x119c2044b59889e 0x11342474b5b8b1e 0x15ac5214b5d8762) (w 0x2aee11b8aba9487 0x2d7e023804b0801 0x2d862c983371131 0xf9a5b1c3b306e9)) (q (w 0x14c43b04b658b0a 0x190c0ab4b678a5a 0x138c5044b698c1e 0x2dae19784ca9413) (w 0x126c0b184e509ad 0x2dbe07980fe96db 0x185e03386030c2d 0x5524dac9b5024d))))) (q (q (q (q (w 0x15425b8c64b0c7e 0x110c1ba4b738746 0xb2419a4b7588ae 0xe6c193834a96ef) (w 0x2dee08782f896f3 0x53413085710991 0x165c06e840296fb 0xdec5954b7f87a2)) (q (w 0x64c00e818c9657 0x7140e181009703 0x92c00a89b4838b 0x175c1c4854a936b) (w 0xc9c1f94b838a5a 0x48c1254b8588c2 0x2e261398832970f 0x2db2559c5951565))) (q (q (w 0xfc19f4b6d8b2a 0x2e3627084d69717 0x230a5c7c11f0309 0x5340c14b91829a) (w 0x28d60838a349727 0x28fe1338a3f04d1 0x17725cac05f0305 0xc943024b978b1a)) (q (w 0x165426f860584de 0x2e6e06a885a9733 0x2b3e25b8acf0969 0x28c206bc0d707e9) (w 0x11242474a318b1a 0x2e1e14d8b86973b 0x232c1f34b9f96e2 0x2e8611b82669197)))) (q (q (q (w 0x12aa5d1c0150249 0x22925d2c1af0366 0x192a452c33301b2 0x2ea60928ba78c6a) (w 0x5fa5d5c0650309 0x12c1a04bad927a 0x2ec612482ec975f 0x2ece280811f13a5)) (q (w 0x190a5dac59b0b71 0x11ca321cad10c1e 0xd025dbc3a308ba 0x2ec5034bb9808a) (w 0x20925dec0c11777 0x8b4125482588ba 0x2f0629885d6977f 0x5c11a4bc388be))) (q (q (w 0x184c33c8308978b 0x2f26506860e978f 0x61233ac6750fe5 0x240a5e5c11b03de) (w 0x27c25e6c14f0666 0x27c6101805d00ae 0x290e1c38a4307e5 0xd425cac1cf1729)) (q (w 0xee42454bcf80ca 0x2f460e781828773 0x2f4e325814b0c11 0x11e25eac0d50ee9) (w 0xa642dc4bd7873e 0x9cc3b84bd98b3a 0x125c180899897b7 0x2f7e0d6854a97bb)))))) (q (q (q (q (q (w 0xa442d4be18aa2 0x18f25f1c0d50056 0x193a5f2c1570c8e 0x29aa5f3c2d10596) (w 0x2eda5f4c5f7089e 0x15a42644bb7885e 0x29a5f5c527111e 0x74c2a8455b8ab6)) (q (w 0x22960a988a497db 0x2fbe0e781d30991 0x183a5b5c14f16d5 0x6cc2a94bf18296) (w 0x1e5e180879697e7 0x15425fac0c70c11 0xfda5fbc3930712 0x17a44914bf9871a))) (q (q (w 0xa040d7864e97f7 0x60c0c2860f039e 0x39407380d305da 0x2ff45fb877497fb) (w 0x2ffe0fc80bd0186 0x2914309833307ed 0x300e5fc87749803 0x2f406183c317fa)) (q (w 0x1d5c3228754980b 0x22841c78902980f 0x1a6c28589d302ee 0x113c4b6450b9802) (w 0xa142ba49038be6 0xf0c307864f0b3a 0x2792142c0bd0186 0x25b61e18b430662)))) (q (q (q (w 0xfcc4f2c38f0f3d 0x5fa600c4611687 0x301c3834c09839e 0x794142850a980f) (w 0x2f3460281f903de 0x2f406183c3092e 0x60c0e781588a17 0x240c36b4c0b81ce)) (q (w 0x60408b86cf181b 0x301a607c77501ce 0x39c0c08117181a 0x303c22c8be717f2) (w 0x181c307863d02b2 0x7bc05e80c30786 0xba40764c0783ca 0x301460380d300aa))) (q (q (w 0x128c14b85b8980f 0xa1432581810ad2 0x1824303863d02b2 0x2f406180e701a6) (w 0x301c60181e503de 0x1b52142cc050786 0x1dd45fe84a383f2 0x302a601c0bd0186)) (q (w 0x34c303863d0946 0x2f406183c317f2 0xa1628582851806 0xf0c23c838707e5) (w 0x1b04142810908b6 0x142e28385b8850b 0x1dd41e1838d14a5 0xa161428c0381aa))))) (q (q (q (q (w 0x1c7a4b6c49712d9 0x168400285cb1316 0x16544c340058e46 0x143c887650e22) (w 0x72c5e84005858a 0x167c16b80e917a3 0x10d400285d708f2 0x162d7842f0196)) (q (w 0xa344c385950ec9 0x1e7c36380e98d8a 0x6140e48158930f 0xe3c0024c058302) (w 0x1dd41e183f3070e 0xe1c23a40058d16 0x160c4688707000a 0xb1412b89bb13ea))) (q (q (w 0x291407283f3050a 0x301408b83c30cce 0x33c06186070c7a 0x1dd4069896d01ce) (w 0x11d62268374800b 0xe3c4c348d1887a 0x32c4b680050dae 0xa141e1877507e6)) (q (w 0xfdc06580e8800b 0x261e01a818081d3 0x3a2142c2850d8d 0xa141e18461071a) (w 0x1b04601800512da 0xae42fb88bc800b 0xa162cc85d681d3 0x2be245ec5f312b9)))) (q (q (q (w 0x16742dc495d8b3a 0x60c0cb815892db 0x5666028b4d0252 0x1c1a4fac5f70d9d) (w 0xbcc36c85f104e2 0x56257cc2b705f2 0x183c31e86370662 0x34c06180e70c0e)) (q (w 0x1dd41f980d5019e 0x56600282450786 0x33c18383891321 0xa5c4ae430787e2) (w 0x2ffc5fe833503de 0x1a6422d84350d8e 0x2f430786030d02 0xcd24aec0d30186))) (q (q (w 0x25740ac4bfd8596 0x34c183495d800a 0x141e1895d07ba 0x1b3a4aec0c302b2) (w 0x9c41af4bff8226 0x4a40d882590a9e 0x1f40c2809b022e 0x2ffc57c810103c6)) (q (w 0xe241c98461056e 0xf7203ec245085e 0xf0c22d807d060e 0xbe203ec0d301aa) (w 0x1f44ae409b83c6 0x564002860f0c6e 0x39406980bd0186 0xb3c363400581ce))))))) (q (q (q (q (q (q (w 0xc1e57d85e480fb 0xd7e0c08b4d0305 0xf0c0ac800517f1 0x65c16e40058d82) (w 0x183c33386630546 0x25c415241598c0e 0x1b0a2a7c1ab054b 0x160028663818a)) (q (w 0x142a4aec5a306e9 0x13b42b3450b853e 0xb143d549718a1e 0xa5c4b64af98db2) (w 0xae42fb82fc92db 0x2ade55b864a85fb 0x136a47dc8fb17d5 0x15dc1344afb82da))) (q (q (w 0x236007808c969b 0x2fe600780150309 0x168438385e90fc1 0x301e2c8826e9807) (w 0x3012605c4e71599 0xe3c2a54c0d8c7a 0x79c3254c0f870e 0x30460d6818483cf)) (q (w 0x1dfa609c53709bd 0x126c565477f8232 0x1bfa565c4e10a6a 0x7c40f34c15857e) (w 0x143c27684bc83cf 0xa6c14a8bac83e3 0x2efe14c8bbe975b 0x192a60bc1cb0305)))) (q (q (q (w 0x302c3b14c19859a 0x1c342c889229837 0x1d4a60ec5a1144a 0x261a60fc5e90bce) (w 0x9c0c049878056 0x261e4c383f70062 0x2ae2610c5910bbd 0x17a436c40218042)) (q (w 0x308e2c889889573 0x30965a885eb0d8d 0x2624613c5910d89 0x14d45cb49898d8e) (w 0x126c29a8b8c9853 0x14242de4b8d8b1a 0x30b60a684cc9857 0x30be0a381cb02fd))) (q (q (w 0x12d2618c57f0969 0x7e42a94c3389c2 0x30de29285e0986b 0x126c6194c39985a) (w 0x30ee3ca86c29867 0x28fa12ec25d0ae9 0x22ee11b85911176 0x193a51fc5f91635)) (q (w 0x228c2de4c3d859a 0x31062808935187f 0x1d4a60cc6091831 0xbda621c5f10bde) (w 0xaaa5a9c2fb16a6 0x311617d82f7040e 0x8ac5734c478be2 0x7b60f6864e9893))))) (q (q (q (q (w 0x2462029c053069d 0x9dc3614c4b8b22 0xab43d782fa989b 0x169422542ad85ee) (w 0x22343d787c5158a 0xae417e87b3040e 0x112e2be892285fb 0x16f23d9cabb0d89)) (q (w 0x15b41254abb853a 0x313e1398004958b 0xf0c1c68a530d89 0x314e166860c98a3) (w 0x193a547c4e5151d 0x94a62ac2950536 0x31437b4c578526 0x316656285ba8def))) (q (q (w 0x146c1ba4c5b894e 0x36419683f698bb 0x113c403879298bf 0x4cc54747938bd2) (w 0x51426686d298c3 0x2b24065826b1566 0x142c8838d0726 0x1b0c6288237189e)) (q (w 0x14602880ec98a3 0x318e10582170349 0x3144331c2450cc5 0x319608986c698a3) (w 0x2b425c4c1331711 0x314436c4c67892e 0x31a614686c698a3 0x319a635c38708f1)))) (q (q (q (w 0x14e42b14c678c7a 0x31be21886d698db 0x31a636180cb18d1 0x1b12638c37906d5) (w 0x31443ba80cb120e 0x313c36249078d86 0x2f5448386c3189f 0x241e36c80c518a2)) (q (w 0x2aca628c52b0aa1 0x73c0ab4ab3846e 0x11740728c6a82af 0x1ffc22e877518d7) (w 0x12aa639c3c3120e 0x11844834c7589fe 0xbf62fb82fc98ef 0x2636383898d0ea9))) (q (q (w 0x241a48ec91d0dad 0x24725a1c3c31686 0x2f544c6827717fe 0x1463b8c731686) (w 0x2f5614881a4923b 0x2476361891d0d8d 0x184a639c2cf120d 0x1d8a63cc0bd0186)) (q (w 0x210412b4c7b8fa2 0x2acc1988c7a98fb 0x31e4345843498f7 0xf0c1ee83f30066) (w 0x31ac63b8b430eea 0xf0c63b83f30eea 0xf6c0904435920e 0xb2c2cd82d10156)))))) (q (q (q (q (q (w 0x1dd41e183f30066 0x1b12090c907123a 0xfcc62780cb18f6 0x48400287750786) (w 0x24746398c77086a 0x6c412540058d86 0x166c4388be68243 0x225e2fc8896886b)) (q (w 0x1b24483c3970da9 0x163318004923b 0x2894277850f1861 0x199e33382d69687) (w 0x150426b4c318c8e 0x31ce069860e989f 0x31de0078017126d 0xf0c3ba8c6b07e5))) (q (q (w 0xeac18783688787 0x1dd60d989a08757 0x135a427c12f109d 0x5740c94c6b8a6e) (w 0x17cc5124c798416 0x31fe28e81a498f7 0x2152640c37b063d 0xdcc2354c838bd2)) (q (w 0x14ac0a884c8990b 0x3226292898a990f 0x1532377c2bf0ddd 0x95a645c5530716) (w 0x4145404c8d8582 0x31160898c44991f 0x1f92648c52500f5 0x78c2a84c938656)))) (q (q (q (w 0x325e5468100992b 0x98464cc1cf1345 0x1fb608287ec9937 0x159a64ec3b10925) (w 0x9d46224c9f875a 0x311e0898c46988b 0x1fca650cbff05ed 0xc946484ca382a6)) (q (w 0x2e9e5d381269923 0x3062652c60f17cd 0xb2461e4c198592 0x329e10387c4987b) (w 0xd3a654c3b106e9 0x201c4aa4cab874a 0xccc444495592ca 0x201c2e4496581a6))) (q (q (w 0x1dfe08e877e995b 0x32be2e684ff0d11 0x23ee1fa80cb11f5 0x2122305c1070c15) (w 0x6f409f4cb1923e 0xc5409e84b89967 0x1ebe3d78192996b 0x135a518c53b1461)) (q (w 0x28c448a4cb78a76 0x32e62b4888e9463 0xbe24b8c3b712e1 0x3543624ca7994e) (w 0x9d45ff82ac9977 0x32f64af861c855b 0x16340d28835196d 0x20061868800996f))))) (q (q (q (q (w 0x69265fc4430b91 0x14e450f4cc18a2e 0x110c2e54cc3900e 0x51464844438b46) (w 0x16941ca81a49923 0x138451d4cc58afe 0xa1614285c89477 0x212a663c53b143d)) (q (w 0x169463f4cc9828e 0x332e02a80ec98ff 0x29a666c3790f81 0x31fc2e64ccf8222) (w 0x171263fc8070b92 0x16441b4ccd999a 0x33462278c7e906f 0xe12453c53b114d))) (q (q (w 0xc3422b83af010a 0x46412544578a36 0x2eb61248bac99a7 0xf52213c42701e5) (w 0xa44214c0b70852 0x60a148c23d101a 0x103c5b0405980b2 0x2d262348b4896c3)) (q (w 0x2aca504c5931411 0x17cc5874ab384e6 0x25c62f98970961f 0x259a1cac5950729) (w 0x16442f24967835a 0x2d4e13b8b5299ab 0x225a17ec27705f9 0x179c66148978226)))) (q (q (q (w 0x22ee13888ba9987 0x290a5a6c5831699 0xa040ac4a438712 0x2556274895482b3) (w 0x1ee25d6cbf91759 0x31e42904cd7858a 0xdf4190836506c6 0x50411c81a507c6)) (q (w 0x12cc52b80070382 0x160c2e5858907ce 0xb1412c845504a6 0x17342d28cc094af) (w 0x9ba63cc8070b92 0x1532660c5770b06 0x25fc3d34cd98366 0x212c5f88c5492ff))) (q (q (w 0xb144a3484b9992 0x16940e084a0928f 0x1f0c59485cd0cfa 0x2d6233ec2c5089e) (w 0x113c58f81011962 0x19f633e85f3058a 0xc7a1e1c45d0785 0x136a1a9c35306ee)) (q (w 0x6f456747c391f2 0x32da47cc49b1476 0x9ba567cc63103a 0xc9406584db0b0e) (w 0x11742ca87ff07ea 0x78c41585668fff 0x24fc0d2482b85da 0x15fc2e4493f8fee)))))))) (q (q (q (q (q (q (q (w 0x66414a89b496b3 0xc442088a2297e3 0x143c47c8aaa9963 0x11441ba48f989c2) (w 0x11545354cc9887e 0x28c6518879094d7 0x1f1617c820d0f89 0x1e2a66dc0050d95)) (q (w 0x2f5a352c5a10d4a 0x83c17c4cdd88ba 0x11e266fc2bf18f2 0x5a40d24ce19612) (w 0x17cc2f3875699c7 0x339e0b48c7e99cb 0x1fba596c4111659 0x12ea674c49b09c6))) (q (q (w 0x154a675c51b062e 0x50a676c1b10352 0x50e0c68b810382 0x2f9a677c5a1160d) (w 0x6ec0c74cf183ea 0x4d442e4cf38382 0x1e043024cf58936 0x15ac2eb852500f6)) (q (w 0x18162ca845d0ffe 0x1ffe2f48cc70f25 0xc82678ccf105d9 0x65c62a432186ee) (w 0x33c63078be719e2 0x2b1a67bc23d04dd 0xc9429284df0b0e 0x33e62ca83f90f42)))) (q (q (q (w 0x29b267dc3c516d1 0x17dc2238a4b0b02 0xfd416a8cfa99fb 0xfe267dc0d5157e) (w 0x3641308cff806a 0x32b622a8cac9a03 0xf9c681c37706e9 0x123c66685810b46)) (q (w 0x341e0af8c789a0b 0x168c1ba8c63161d 0x232a587c4e90b4a 0x111c6824d098b02) (w 0x248420886c89a0b 0x343618b83749a17 0x343e2c085a307ce 0x44417688750da9))) (q (q (w 0x2a262088a8890eb 0x342e2238d0b0d92 0x2e62408c4551021 0x15fc2c18599118a) (w 0x1b5445b86a6918b 0x34141f3811105fe 0x3192682c4470b02 0xa4c247810310ea)) (q (w 0x111c68285c9199a 0x341646286c490eb 0x20d46828c850f81 0x120459082c70566) (w 0x111c2e783eb10ea 0x1e8a163cd0b1242 0x2b4c5b683250a4a 0x343a163c2c70d8a))))) (q (q (q (q (w 0xe6459b47a3888e 0x318c29b83250aca 0x1b142ca880712aa 0x172436482b309d2) (w 0x11aa159c447161e 0x104459e87c70796 0xfac2e782b3088e 0xf043e142b3858e)) (q (w 0x105c1f38b6509d6 0xfac3e0881106fa 0x1b3a163c4550b8a 0x1b02159c4610566) (w 0x319408882ed11fe 0x3334149848f0206 0x1a24360446b8b92 0x1b023e1ca5109fe))) (q (q (w 0x1b443e182930d1a 0x11ac2c083e705fe 0x22e4353446b888e 0x44436086d50d92) (w 0x1b045e786c88f87 0x1f0c24788118732 0x111c2c083e705fe 0x7e42ea854c8f87)) (q (w 0x13fc36086d50d8e 0x116422387c30b8a 0x11ae22c846b1962 0x6123e1c11114c5) (w 0x1a9c08f889f03ee 0x23e436086d10d8e 0x11ac22387c3167a 0x394176446b88b2)))) (q (q (q (w 0x2eaa43ac24919f2 0x1b2436381f9023e 0x104436086d50da2 0x5a443a48b99242) (w 0x7e40328cd1030a 0x1b5436486c50d8e 0x21d645c8cb10d82 0x5a419a8c7319f1)) (q (w 0x1941658c79030a 0x1b2436286c7023e 0x2ec06086c10da2 0x31e245cc44711f2) (w 0xe5463c48f982d2 0x139c3e385850d8a 0x21d422388b90822 0x33c2235c27f08d6))) (q (q (w 0x2ec06080eb00aa 0xacc23586ce90eb 0xb1a159c0050d96 0x58c462860509ca) (w 0xb1e22e846d0b2a 0x1bfc386810917ad 0x1812235c45d058e 0x82c0a148b982c6)) (q (w 0x157c63c8d070a1e 0x22e4274827908aa 0x50e159846b09d2 0x42423c839f0da9) (w 0x157e363845d08d7 0x1c2247cc8f91615 0xbfc27f850f0d12 0x1e2620b83e90f12)))))) (q (q (q (q (q (w 0x1c24355811f1251 0x159428781e30422 0xe643c484e70aba 0x31e408484790a6e) (w 0x115447c86ff0dba 0x157c22e846d07d6 0x50e159814304fe 0x1b2a108c4e91171)) (q (w 0x33c20a1c0050286 0x2ec06080d301ca 0x157e59a834c8567 0xfe43c4c38f0f41) (w 0xcec2c2869e9173 0x1044275868f0f8e 0x23e61cb86c88d3f 0x1a3a34fc69f1239))) (q (q (w 0x1b120c8ca890322 0x50c2e785ff0d3e 0x22140a28cf88d1f 0x1b5436481f90566) (w 0x1a7e23086c70d82 0xc2c48ec3cb06e9 0x10441f489111253 0x173c2ff844f0d3e)) (q (w 0x1184492469f84fe 0xb2c658864b0e02 0x47c08c870905a2 0xacc0fc8875030a) (w 0x1a7c37f870d0dba 0x50c2e785ff0182 0x1b3a159ccdb0d1e 0xace0a182b30be6)))) (q (q (q (w 0x1a3e22e80e71171 0x3b4522868b086d 0x844362469f8d1e 0x21d62e7846d0bfe) (w 0xf041fa80cb04d1 0xfac20b87c70b12 0x1b42492c45d08da 0x1b0427f850f0d12)) (q (w 0x34c5a689fb0b96 0x42453a80ed0196 0x1b1c403868f0176 0x139c302816908aa) (w 0x17fc2ca8925068a 0x29d2492c5cf08da 0x249437f81090d3e 0x21d406080050b5e))) (q (q (w 0xacc43a827f0d96 0x2c820a1c0050286 0xace08985c90f46 0xab43838c1508aa) (w 0x343459042ad85c6 0xf9c3e384170226 0x11542e485810b46 0x248234fc3eb057e)) (q (w 0x1d3a3d1c4111962 0xf9c57f82ff0d12 0x29ac2e484ff0b02 0x1e8c37282bf08aa) (w 0xab60a182ad0d3e 0x172234fc6071819 0xafc22a8b1312ba 0x1352156c143055a))))) (q (q (q (q (w 0x149427586e586aa 0xf9c3e385d7082e 0x17242bb85810b32 0x21d660a845516b2) (w 0xfac43a8211058d 0x84622e846d05c6 0x1b92163c0e519b9 0x175c20b852506c6)) (q (w 0x16042cc83e70f8e 0xafc22a8b590b92 0x117423683eb0b2a 0x249608180ec90eb) (w 0x9ec17b868f058e 0xb8c43a870d182a 0x8460a182ad0422 0x105c29284e70dc9))) (q (q (w 0x16641f387c70bae 0x2d642e485770b02 0x117410882bf08aa 0x50c1f582ad08da) (w 0x1de2108c0050d96 0xafc08081c50f8a 0x50c4fa8210838b 0xf0416383f4855b)) (q (w 0x11741f584170f8e 0xd8c4b585ca8dcb 0xf9c3e38aff163e 0xf0419285250206) (w 0xfd41fc87a101da 0x117437282c70d1e 0x17dc2ca86d508aa 0x1b2c36282bf0bea)))) (q (q (q (w 0x50c1088005055a 0x8460698cca8287 0x2c120a1c1430d85 0x44c5f485c9038a) (w 0x71622a82bf0bee 0x329a156c07d0285 0x1b3c22785f7057e 0xd407688250206)) (q (w 0x9840ba8b690052 0xb1e16a822b01aa 0xd8e08f811915bd 0x1b3c23685f71941) (w 0x11743c488248d1f 0xb1c13d82bf0d1e 0x2ec060825b01aa 0xafc2fb82b2858f))) (q (q (w 0x12fc16342b388aa 0x33ea0a1c143055a 0xab606a8abf19fe 0x6120a1c1430d85) (w 0x22fc1fb42c79762 0xbb2347c3c10b0a 0x1ffc36c46e597fa 0x1de636281430d9e)) (q (w 0x21d652081c50ead 0x157a1b1c22b06c5 0xd8c5b48c49065a 0x30407582e70496) (w 0x8ac06a82610176 0x2da21b1c2cd0592 0xd8c076806500ae 0x3043918261059a))))))) (q (q (q (q (q (q (w 0x157e11580d50176 0x17a442a853b0f25 0x12fc22a855f0b1a 0xb340328b688abf) (w 0xf0462f826101da 0x105c38c87c706c6 0x12fc1f584550abe 0xd1405d80c10286)) (q (w 0x1d5a1b1c22b01aa 0x1de41b18a410566 0xace00286cb0286 0x50c3998ab90f45) (w 0x1e8c3ff870086c7 0xacc36783630bd2 0x16846638cac86c7 0x1de63f183748abf))) (q (q (w 0x1bb417f884b0d19 0x2a240c883e90ebe 0x64639187330822 0x11540c885e91a15) (w 0xd8c12d82790d9e 0x50c15980bb0182 0x1cbc60f87a28323 0x21d40c887690ea6)) (q (w 0x1436582b30286 0x299428a86a28323 0x1b6213cc5a11562 0x339413c82b38286) (w 0x9e636781430322 0x1d021b1ccc30f91 0x140c8827915e6 0xbfc5bc41918286)))) (q (q (q (w 0xfac1a2841707d2 0x9e60c8845508da 0x183c1248c0918a9 0x14560fc805505da) (w 0x14823c9c45b07e9 0x2d5c4038a7119e6 0x1f1c57f83550616 0x13ac22a85a107ce)) (q (w 0x1b24275868f0f47 0x163408480ed009e 0x1e8a347ca410d8e 0x11541f387c706ca) (w 0x1e8c2c48c068f47 0x1a3c0b180cb0d92 0x1454360468f82c6 0x2ec060810901da))) (q (q (w 0x7e416345158d8e 0x39c07286c70d82 0x1a3c36a85158a2a 0xacc0c88a4104f2) (w 0x1b745f186168d1f 0xbb4149896e8c2f 0x424085861703f2 0x1bac405875a8c2f)) (q (w 0xbfc20b8aff0c2e 0xf042b783e70f8e 0x11b41f580ed0f26 0x1b1230bc10908aa) (w 0xf043d1814504c2 0x1e4e65d87930ae6 0x1e4c30b85150e3d 0x3043478cbb0d92))))) (q (q (q (q (w 0x64452085a10176 0x1436582790566 0x50c57986d88323 0x2820a1c6c30322) (w 0x14a0c8c023003e 0xf1406b4053874e 0x13fc1cc8c3481af 0x261213cc5c50926)) (q (w 0xb4c3bf42b381b2 0x185e149868c8a2b 0x47c347c87f1259 0x1e8e497868c8f27) (w 0x1a323ffc5731709 0x339c462480790f6 0x202e22e84550b92 0x272a425c22b1259))) (q (q (w 0xf2c1f04875845e 0x8ac593487b887e 0x22fe52086c690ff 0x232a462c92f0d11) (w 0x1b0a465c3c10ade 0x9dc17a492f8572 0x15dc60949558442 0x1ef459d8b59127e)) (q (w 0x35430545778572 0x25ae00489fc8c17 0x34324b7c45514d9 0x26165128b430b46) (w 0x1a224fac0611955 0x13fc462468985fe 0x31d451049fb8b02 0x1e8c49685810ae2)))) (q (q (q (w 0x1722510c11f088e 0x28841498a5113f6 0x16041f049fb888e 0x29462328a649443) (w 0x692531c4111221 0x1194549828914b6 0x1eac35283750796 0x1a96223828993be)) (q (w 0x111c3d58cc30d89 0x5345cd4a758db2 0x5341958b9a9573 0x4cc2c18250957f) (w 0x1ef615c82770f7a 0x222256fc113194d 0x32da585c0d5186e 0x227c0c24b0f89ca))) (q (q (w 0x2cec49f4b2191fe 0x2c2c22c83f8927f 0x27e43b64b0b81aa 0x24b42b980ad1396) (w 0x274c27f87a70526 0x1408f8bcd09ba 0x2b636886c1092e 0x1db64968293160d)) (q (w 0x1db436047a78dd2 0x8ac36885a10edb 0x8a448e8b38960f 0x168424e87a70e16) (w 0x261c30747a793be 0x8b41178017066a 0x47c496868d0ae6 0x2c1c57987a6923b)))))) (q (q (q (q (q (w 0x157c38447a7815a 0x2b458387a70eb2 0x157e58e86c2815b 0x50c36940ad815a) (w 0x2cca579c2450f4f 0x1b643648b078a62 0x2b636880ad15e6 0x2c9e5068573173d)) (q (w 0x32ba056c0ad0abd 0x1423b89cb085e 0x2d0e45f86d8966b 0x1e2c14984ff0d1d) (w 0x1a3e2d0811f0b92 0x2ac59a89cb0c2d 0x10bc46583f5130e 0x185e08f800508ee))) (q (q (w 0x47c46580e507e9 0xd1422e861708aa 0x2b45a186c10abe 0x1a3a465c6cf0da2) (w 0x272e36086d908aa 0x157a59ac49713d1 0x42430b49cb9396 0x185e22e83450d82)) (q (w 0xbb44b3824713a5 0x272c30b855e848f 0x1b3c36888cb015a 0x11546878a24815b) (w 0xafc38d40ad815a 0xa4c3c986d08c2f 0x232e27f86c10d86 0x1d7c37687a30df9)))) (q (q (q (w 0x223c0a186e892cf 0x1e8c30b49cb8dd6 0x50c37c46178526 0x175c4e586170df3) (w 0x16042cc896708ba 0xa4c465878b0b8a 0x185c15c86c68c2f 0x3943c34617815a)) (q (w 0x115430b48cb925a 0x231458e86fc8c2f 0x1d7c27f85811397 0x11543c885cd0b92) (w 0x1d623c8c6c70d82 0x11743ad888f0286 0x1be25a6c5c90b32 0x173427f8b4d118a))) (q (q (w 0x166422e85d70b02 0x2cac1f346f98b92 0x2c7437c48c58a42 0x2b430b87910d82) (w 0x247437d461788aa 0x1da237cc1f90eb6 0x1a3e3ad86fb0d1e 0x21543af87930df9)) (q (w 0xdf429283e70af6 0x13fc0e185210a9a 0x259a37dc68f0526 0x1bec3c585c50b02) (w 0x1b0458e82930df2 0x1be622a80ad0c2e 0x1b4237dc45d19c1 0x1e4622e855f1196))))) (q (q (q (q (w 0x1be414986c10df6 0x16844e5875e8df3 0x17342e484ff0b02 0x1bec465c6c108aa) (w 0x24741738790923b 0x185c37c86c11196 0x1be605686d48c2f 0x1bba3c8c2bf0d8d)) (q (w 0x1e4467746ef858a 0xa1c16b48cb8db2 0x16640bd4287911e 0x223c2b588fa85af) (w 0x2bfc20b83e291f7 0x11dc21785c90b02 0x232c3c8845d07d6 0x28842e4491d8c2e))) (q (q (w 0x41c3e286b892cf 0x40c2e48599111e 0x1f1622e814308aa 0x1f124e5c14d17d5) (w 0x232c05686d5163a 0x2b6363891d0f22 0xa4c05689570d81 0x309c42a47918df2)) (q (w 0x1e2c27f854d0a4a 0x2b408487908f8b 0x232e0e9894e8f23 0x11542e485a10db1) (w 0x202c369491d8f22 0xa1429382cf0d8a 0x1be448e845508ba 0x1b3c30b80ad0f22)))) (q (q (q (w 0x223c16b88fc815b 0x1e4c2c0817a850b 0x149c5be417b8f46 0x247c4248a7085af) (w 0x295c1788101163e 0xbb40fa8c3c85e3 0x1be62fa86c68c2f 0x4023c8c46d015a)) (q (w 0x1a323c9c9af13ce 0x3092346c92d10ea 0x2c7c53847a387d6 0xcc4320480b88aa) (w 0x2b243ac5291093 0x251a48ec46d12c2 0x2d9c424494788aa 0x1aec4a381430ec2))) (q (q (w 0x24746708103020e 0x115417848498f22 0x183434042f1857e 0x10dc0f481f30b3e) (w 0x14b423985510bae 0x1b0400285af073e 0x21263638849123a 0x1d64293839f1209)) (q (w 0xafc178875f0286 0x1d6c38d85eb08aa 0x11b405687911092 0xbc623680ad0f46) (w 0x179c23c8b090db1 0xbc4084846d015a 0x47c4ff86fc8f23 0x116c3c847a3822e)))))))))) (q (q (q (q (q (w 0x1e4423582f08f23 0x73c14342f188b6 0x19a4380428797d6 0x11ae396814301aa) (w 0x11cc2178327166d 0x126c27d47918746 0x13fc08b84bb097a 0x239c2a9818505fe)) (q (w 0x18e1a281fb00c6 0x11b405687910f35 0x2b41f585eb16a2 0x1dba27dc6c708da) (w 0x1e4622e888f0ad6 0x11ac1fa83c10f8d 0x1cbc20b845d0f22 0x17d42f583eb0e66))) (q (q (w 0x2b2235c46d015a 0xfd23cdc46d0f36 0x19a41f383c11976 0x247418887910f4e) (w 0xbc427d846b0f36 0xfac2f58b5108aa 0x11ae363846d015a 0x1b2227dc39b08f1)) (q (w 0x16c60247919466 0x354522811713d2 0xc440f8856f01a6 0x18ec39983f307f2) (w 0x1a2c670839b070e 0x142d784370d02 0x1b542f3847708f2 0xbc423680ad0d82)))) (q (q (q (w 0x42422d8479073e 0x295c361405b88d6 0x7c655e8700815b 0x233421782931055) (w 0xd2c009830885e3 0xcac5854013869e 0x30405d861288d7 0x1f1c3c183e88c77)) (q (w 0x10dc23b478388aa 0x2f8c301868108b6 0x35407680c10176 0x22fc08480050b5e) (w 0x1b542f38b1c8f37 0x1ed23d3c79b0d86 0x1864323839f03ea 0x1e0c20b834500ce))) (q (q (w 0xfac36182c514e2 0xb242a2817508da 0x42c4e68b4b039e 0x3b45f1800f0f4e) (w 0x168402d800501aa 0x22fc084879b117e 0xfe43c486d880cf 0xfac5a8806701aa)) (q (w 0xfb4263406780ce 0x9cc52b43ed8ade 0x1e0e03386c48c33 0x1dbe3b7856f13d1) (w 0x1f4a3c4c1430da6 0x274c254811705fe 0x12a624b85cb09fe 0x1e0a3cdc4f10fdd))))) (q (q (q (q (w 0x1e2602d87890c32 0x1e9e3c48109117d 0x9d415f87d70da9 0x42402d86c70206) (w 0x1afa3dac7830f12 0xafc47d86bf9076 0x101c0aa47d384ea 0x1e840e5866b0062)) (q (w 0x149c142828717d6 0x1f4c39185ff08aa 0x11b43d387b50a8a 0x40c033805b02ea) (w 0x1e0c3c481070212 0xafc13a86be80cf 0x40c22e88bf0e46 0xa1c03386d2850f))) (q (q (w 0x41c084805b0286 0x1e0c30c87830f12 0xbc4557405b80b6 0x12d2033c5a10a1e) (w 0x50a143c37906ee 0x2c72178cce90266 0x28f453143798be6 0x101e2238b3d08b2)) (q (w 0x1b0c2f989fb0da1 0x354203466b8d82 0x2afc36944078be6 0x1e0e195882c8d7f) (w 0x34223c4c05b0d9d 0x125c4dd84a9022e 0x1e9e33587888953 0x1b4c17f87830d91)))) (q (q (w 0x31ec2c086c107ce 0x1e9e3c484470f4e 0x2f2c18182cb1279 0x2c743d343039186) (w 0xd0a3d3c7890be6 0x19aa1a1c31109da 0x10441db8343163a 0xfac3c485f30f4e)) (q (w 0x1e240e286c68687 0x1b74115876c838b 0x1bb429285a1143e 0x1bac3738c931666) (w 0x19ae1a186e10db6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,712789),(9,11953940565911384170566),(13,7674638256168252850309),(16,98967322140813),(18,70427898945374174727151781),(22,9076838516396282732694),(27,30239321489415),(40,17593662578695),(41,508946894765039623),(44,328789163828887559),(45,139102515896407),(49,594280436058770428981498159121),(51,5192928284428313638700532328046624),(60,109962438246537),(61,1071984270166769830),(62,12885942327),(70,2751774725),(75,1107986125592780823),(77,1153027620096704561),(86,139102516609076),(87,68725651152941),(90,100067639189659),(92,945855437886111891),(107,51682885427219),(116,9335065932172424052917),(133,9335178463332792803345),(144,490925348289396781),(161,139103724535895),(171,1324114368224616454),(172,38083524775850419605782532),(188,968380035039142038),(189,633901772789732040725848563753),(200,7674732831760427630725),(205,90712930852872),(206,175375997321260),(226,139102515814464),(230,56631627227183),(243,1783457341564592145),(246,14905478150204336472081),(248,8449509605201593040950),(258,9408924951217557602464),(264,47831507533831),(268,9445602263833949700241),(282,378330957544996868),(288,9335160511064274591891),(289,990895282853126277),(291,168798665274064739411370598331585566982176),(302,549493036112338983),(306,101167352037526),(310,140202699579596),(316,42540427933785061643122802844414517289),(321,37782916774043436552929324),(322,633901772789344737757850484784),(323,1044961022799651021),(324,77380661434357071029698773),(326,1148524020133961878),(328,619039843447665090482226553015),(338,4575080794195117850668),(341,12953559214),(342,38387158331941710465400836),(345,391843407506776071),(350,1148557008569901229),(355,2398315446753523138568),(363,4685981958108659130390),(365,174830805057590),(367,563003286044188704),(368,77078319285472674971369664),(376,76473081517828775259480151),(382,9335065917328211648672),(385,21103583771364900370160456235768496136),(387,77078245480477026371338320),(400,1026935627428962436),(410,1819489987478298665),(412,7969961829224622252167),(417,9335137995265362165847),(425,954878033323925636),(431,88255274414892394825711620),(433,9445881522748665733303),(444,1139543211977121973),(456,4685968442364122497094),(458,8892375605650314944687),(459,69826572378185),(464,69827176439873),(469,68010047270111171421732997),(476,68010268698602296885641361),(481,69825498636373),(483,1751947539684941842),(492,8117549280517545885829),(502,495452590235639891),(512,999917878962077846),(515,76473450434695850940358711),(525,9408924967160811806901),(527,1144052860663341242),(531,122608030015634),(532,117661972979867),(538,14905541237437054328885),(545,139104060399804),(549,1153061709319749811),(555,1139536613565079697),(565,9445881440274957803575),(570,15101305050),(588,213861857525859),(592,564567156877839405092045127845),(593,131945757810729),(596,5131994387723542475559165234045029),(620,1026939476592099475),(622,463926291520200745),(636,1049465172316979241),(637,53332622778400),(645,563017030409134125),(650,38385424153325907069779974),(665,1040449725718405270),(679,4575080794195117875246),(684,9408979023553701093560),(685,636374026570292702559656329352),(687,140754468642868),(699,5192923329041010049393839501123750),(728,108312969494662),(729,1085469776657350801),(752,140754603065566),(753,9298185943824139460677),(769,213856219611140),(770,70126220757660545743331415),(771,216055242866692),(772,218254266122244),(773,436896996302069777),(774,213858904293420),(775,222652312633348),(776,62870636657580721998725254),(777,224851335888900),(778,486444291267928132),(779,14905478154053365456928),(780,1139527815995498665),(781,3285261),(782,132504104681649),(783,4612140933121606918180),(784,3252501),(785,1148553160883462366),(786,3350805),(788,3252503),(789,1810645),(790,7932928714643804070023),(791,3350817),(793,3219749),(794,3252517),(796,3350821),(797,27447959558),(799,3252519),(800,60480052568134),(801,255045269358156281734655688708),(802,1148557009375445175),(803,216057927548972),(804,1787976336703905810),(805,217707194990636),(806,3187007),(807,222105241501740),(808,224854020571180),(809,9076798001594171441302),(811,53331213451281),(812,3285297),(813,9408947495606255362220),(814,1148550411634352305),(817,696373),(818,69827176439840),(819,1765446242194079790),(820,12953510069),(821,348491185227926458431453914670420000956456),(823,1040432681274671254),(824,8892375604550803300525),(825,3252549),(826,309515537338333352333466976260),(827,3318085),(829,56631627276329),(830,9335079445719279796384),(831,3318109),(833,69218973125751846554542140),(836,887268506998317097),(838,30528476322565931942617094),(839,5192923328738667914015839848628265),(841,72846230253995843654844549),(843,3285357),(846,8560329705973257527462),(847,252556090025577527100190015492),(848,77380144857964065217847501),(849,140202833862860),(850,9445881522748665897173),(852,92368641007625),(856,9445872497404247711908),(863,1035875747950420009),(882,14905541204448148529184),(887,139100905013300),(891,123157382692949),(892,141304224686144),(893,69825498636320),(951,56631359103008),(952,1107986675685302422),(953,846777897163497605),(954,4021678471983831351342),(955,563009333223923780),(956,1126021967398928531),(957,463909248217432086),(958,463922444504735766),(959,314454301432251563378183651334),(960,1071984270166614182),(961,463918595274473513),(962,990911775527551116),(963,51682885394454),(964,139103255044183),(965,1153061709319864540),(966,9408852906269715611798),(967,69827377725500),(968,900782054391398432),(969,564567156693426008650593665184),(970,1148557007965921461),(971,454910297179234340),(972,74357498236005668642955430),(973,8449626716386238996644),(974,8523368657784919367830),(975,69827377872990),(976,572017632124526614),(977,628950011599370203261932216357),(978,1022440824767094985),(980,9408852905719019782279),(981,1148557008301686972),(982,135802304004277),(983,70124818818631641123307656),(984,990910679573176521),(985,103366241099830),(987,9445872508951536042172),(988,103366442524819),(989,968384434159108228),(990,77380587539282838114705577),(991,123709823836373),(992,77380587633869427754893516),(993,9335137992517187502225),(994,77380661434345518640054320),(995,139102718173394),(996,1153060609002676412),(997,118761551667401),(998,1040453574143418569),(999,100617327526020),(1000,139100570443957),(1002,567488741313462316),(1004,77380587593335931865440464),(1005,950360688727212182),(1006,1139534415481462938),(1007,8486403092793753395252),(1008,1153060609606820021),(1009,1126021967399051411),(1010,572019281996062790),(1011,7932928714643804045462),(1012,72845197092194933510815880),(1013,88515048603696),(1014,62126769537041),(1016,9076816018191838306482),(1017,2140029502323630850052),(1018,76171182117838041390874820),(1019,139100905971886),(1020,117112082825309),(1021,32989040255012),(1022,4612194984565687156772),(1023,69824827433011),(1024,9335097462319832735945),(1025,9335097462319832735908),(1026,7674768860557446594696),(1027,66498890031566697129222185),(1028,1139532766281162899),(1029,76473782543651419266187424),(1030,9224412492627606724791),(1031,454892702644117542),(1032,114912388251716),(1033,69827377856604),(1034,9335160511064878760114),(1035,8412616123095850721344),(1036,8855464076159572877366),(1037,508960090381426720),(1038,77380144857964064479248557),(1039,9445818464106941382829),(1040,140204578291884),(1041,562985691106377760),(1042,572010484829044791),(1043,563017031214440493),(1044,10133700616),(1046,40136872591401),(1047,8412616117598292582454),(1048,1026937276696404133),(1049,846777897297813668),(1050,1040433780048076967),(1051,4169401049959085973511),(1052,508960089106333737),(1054,563009333827764284),(1055,106115557138606),(1056,12685058222),(1057,68725651431484),(1058,563000536661000252),(1059,454910296977907782),(1061,454896551404675113),(1062,101167217918125),(1063,9335097462319832473769),(1064,122606351818844),(1065,30238717313031),(1066,1153061709319946478),(1067,30240126844950),(1068,118761551708253),(1069,391851654179504150),(1070,8560320698775009263749),(1071,563017031214735452),(1072,454892702174330888),(1073,68725651243059),(1074,454903698095939622),(1075,9224480046622218576019),(1076,8523260544995784310824),(1077,594278926082371302174263197832),(1078,9076811516241478590614),(1079,1108009767241474203),(1080,563017031214342189),(1081,292766963879641105),(1082,62129320009815),(1083,131947905556553),(1084,9445746397715198877729),(1085,1139531116745236676),(1086,118761685950660),(1087,463901001746030614),(1088,9445818464106941358256),(1089,1368207),(1090,40135395975206),(1091,60480052420678),(1092,495452589698629654),(1093,1153027619828441248),(1094,9445872477612233072813),(1096,14362534021),(1097,77077544414117043620905126),(1098,633897844481704541626427506832),(1099,132506252222648),(1100,9076811514592278274246),(1101,972895730301067411),(1102,9408965501208202059959),(1103,109960826789897),(1104,60480052568102),(1105,101167216959525),(1106,56630687752199),(1107,9408884439714383716527),(1108,67627347927110),(1109,77379554481080115515695264),(1110,9445746396066469306528),(1111,563017031214735420),(1112,69822255308813959751778391),(1113,563012082606833700),(1114,118761551593565),(1115,62127306473489),(1116,69825297309718),(1117,633902377621486702610177392800),(1118,1139543212245655733),(1119,140204712828992),(1120,1040432681274720431),(1122,42540427909029887930039989955387162796),(1123,121504558719036),(1124,1148519072331612326),(1125,567514579836780588),(1127,463918595878494230),(1128,1843421),(1129,9076843046387410083975),(1130,572025879736934494),(1131,9445881514501657378982),(1132,1022420481855627428),(1133,108307264643080),(1134,124806919266468),(1135,9408852906269715513494),(1136,8892371099301170454694),(1137,8892371100950437871782),(1138,8449626707038779580580),(1140,9408924951217289207968),(1141,508966136420106257),(1142,8523224525002509566087),(1143,68009493737162027396350088),(1144,1031425481885761669),(1145,9076874545743393079471),(1146,77380661434328480975610037),(1147,1040432681274744982),(1148,109959686529111),(1149,55617339782623201728381015),(1150,572019282331623472),(1151,1080943079768596521),(1152,990895283188793477),(1153,1139543211976859812),(1155,131949918871625),(1156,999917878961684551),(1157,68010194880092556372541605),(1158,869298094524989585),(1159,6494006103054195196039),(1160,1139534415280120018),(1161,8892375604550803497161),(1162,139101174472878),(1163,8855301925678172479529),(1164,9445881518900375175340),(1165,1130533264211607716),(1167,125355601207437),(1168,77380587588826834210062549),(1169,1153061709319946462),(1170,10804707336),(1171,100617462030469),(1172,117112149975237),(1173,62125158727697),(1174,454896551270432809),(1175,139101174472756),(1176,4612194980714644938793),(1177,508960090381426753),(1178,563009333827960868),(1179,508960089106317320),(1180,56826302738913760392159300),(1181,1080994217999442085),(1182,31131979875570177766735876),(1183,9445872508950931742894),(1184,1080994217999442092),(1185,218256749289476),(1186,12885696545),(1188,1787959291991605252),(1189,495452590638030889),(1190,3173083187703512612868),(1191,567485442510143532),(1192,247724370536169480),(1193,572018182081609760),(1194,9445818439364976746665),(1195,508942496047636512),(1196,72846304000439192561197192),(1197,106115288703030),(1198,16980598988),(1199,9445872508951535780027),(1201,1842018980530036768),(1202,60480052453383),(1203,77380587498748243787415740),(1204,74357129233564152391712914),(1205,1067478469435760787),(1206,68726725025851),(1207,1153060609606721729),(1208,9335137994716411928752),(1209,4575067281746565644332),(1210,563012082606932016),(1211,1157494381789184064),(1212,106115490046133),(1213,167679415926828),(1214,53332622778385),(1215,9445881522749269713084),(1216,1139528917520589001),(1217,454910296977907753),(1218,77380587593330983257677993),(1219,391858250309730311),(1220,1148557008099082294),(1221,130299712094288),(1222,8265010639264086229046),(1223,12953329680),(1224,43985364631593),(1225,68725651243067),(1226,40134926139414),(1227,139102651064521),(1228,563012082607079492),(1229,1153027620096835617),(1230,563003285440167968),(1231,572025879736918076),(1232,2361457992901419450412),(1233,567488741514788908),(1234,688378080897443154994013593618),(1235,563012082338537504),(1236,1026889442101305392),(1237,4612194980717128228900),(1238,1148557009039663292),(1239,68916889244808477935108256),(1240,120960709206217),(1241,138001058799780),(1242,247606143699950350403966746630),(1243,1148555359906676951),(1244,9076798001593969074199),(1245,864794494696226980),(1246,55617265986633109827395657),(1247,6510313504),(1248,56631425687559),(1249,4612194980717128228932),(1250,77380144655277889709932689),(1251,68915708509054978114191514),(1252,72845455265533976401526924),(1253,4685981958111276490793),(1254,378330957209452548),(1255,9076798001594171465878),(1256,562985690770808864),(1257,59380540940324),(1258,1783461190257983532),(1259,1148557009375445207),(1260,1139542110049312935),(1261,1153061709118423255),(1262,8560262142083443769477),(1263,9445881522748665798861),(1264,118209782145156),(1265,101167217918126),(1266,69827377741895),(1268,56631426293792),(1269,68725651284027),(1270,53331213467656),(1271,1139510223473852580),(1272,2271810629665761341916591130017801),(1273,77380661380308928101482672),(1274,53331213467665),(1275,53331213451296),(1276,56631426277449),(1278,1067478469435760772),(1280,33853944789817235360546820),(1281,1107986125593690151),(1282,1153061708514517214),(1283,255033179546539802133392408580),(1284,1071983720276877513),(1285,6913015889),(1286,56631627014151),(1287,120960709206212),(1288,9076626847213796319401),(1289,1148538315999994054),(1290,563017030878896181),(1291,15101305045),(1292,1013428677710069956),(1293,119859250946199),(1294,4132561619849797025836),(1295,1153061709319880887),(1297,1139534415280120004),(1298,9445872513900143747292),(1299,4612194980715181908021),(1300,4612194980716322824252),(1301,454910296508121096),(1302,126457260597385),(1303,77380144830940816776732848),(1304,1148557008704340161),(1305,508960090515644448),(1306,62128917282833),(1307,99517815898244),(1308,62129319985225),(1309,1085497268072390820),(1311,8892344059559316725920),(1312,140204712829121),(1313,69826572378193),(1314,224855966539780),(1315,77380661294714143680905388),(1316,454917444139032612),(1317,8449622216635707965641),(1318,557139516457718228401803116712),(1319,1035925232349929606),(1320,77380661420846272550281435),(1321,47834259308599),(1322,9224480049372071608498),(1323,139102516609205),(1324,66498779337642041847226502),(1325,1153061708514443439),(1326,77380144799411771899830473),(1327,990910679573143685),(1328,77077913344508114605703313),(1330,9445881521099398504670),(1331,8117549289861649940613),(1332,8781695141208057897161),(1333,1153060608667197633),(1334,1153060609606779073),(1335,1031443076219551945),(1336,1139548160517644476),(1337,8707908163812835532964),(1338,9335137992516582752310),(1339,495452590436966473),(1340,9076798002144061571207),(1341,1080994217999245484),(1342,9335137996365948010660),(1343,9445746396616224137297),(1344,40134322077713),(1345,8117549289861649940625),(1346,1130525566757953671),(1347,68010268698602297154412704),(1348,1031448024491663561),(1349,120960776315027),(1350,138554573168781),(1351,1040457421158686884),(1352,9335178524913699397813),(1353,9408852908469007302810),(1354,8781695141207319584934),(1355,508967235931873297),(1356,1135039063399170237),(1357,9076798003793396162695),(1358,508967236401635369),(1359,562985691106394148),(1360,7674768869354546274440),(1361,15906586821),(1362,1148557009375502517),(1363,609136020754362200886062153862),(1364,9076798003793396162710),(1365,9335137994716412084412),(1366,968374537145335958),(1367,1148557009375502556),(1368,1148557009039925461),(1369,1040432131384615062),(1370,101167352160420),(1371,30829748465705265861550086),(1372,463918595073040425),(1373,563009333223759925),(1374,125906363785385),(1375,463918595274367017),(1376,123708816703633),(1377,19647073935790005314174980),(1378,67623992074276),(1379,1040432681274720422),(1380,47834460635158),(1381,1148550411634647238),(1382,9408924972660920205478),(1383,42540468476325277691030001389921583273),(1384,88859848212345678522023942),(1385,1040457421293019305),(1386,563003285440069692),(1387,959366236768223379),(1388,123709689569481),(1389,1139542661952045109),(1390,8449626711987856973988),(1391,77380587521268439605280937),(1392,563000534513369133),(1393,131957436235919),(1394,633901169285962898889598427296),(1395,391858251249369095),(1396,72846562344937562689806512),(1397,22542538801169),(1398,116010826244260),(1399,9335097462319832539309),(1400,125908511531209),(1401,139095066730549),(1402,140754602025055),(1403,9261373532570748764310),(1404,1139534415548293246),(1405,74357498236005667501957255),(1406,51682885550113),(1407,1031445275242807497),(1408,8560320698774741164228),(1409,131957302001805),(1410,138003474981060),(1411,572013784303591497),(1413,9445881440274957778999),(1414,53330676514864),(1415,77077544427643235665805481),(1416,139103322169557),(1417,139104395829441),(1418,1153061708849987707),(1419,1026930679424852100),(1420,123709555384530),(1421,9445818439364641202336),(1422,140754468642997),(1424,8855337954475258486820),(1425,463926290647785513),(1426,56627600588807),(1427,140213118358474378349418364937538652921879),(1428,140754468692149),(1430,77379554481078465979482257),(1431,5839044627),(1432,56630687899667),(1434,56631627620384),(1436,9408979012556504359090),(1437,9445872508950931742893),(1438,77380144799411771899814089),(1439,9445746396616225063105),(1440,1085491219550249153),(1441,139102516133952),(1442,8117526774615044055237),(1443,990909030104375495),(1444,1148538315932745878),(1445,47832447107091),(1447,51682885427238),(1448,139652338819167),(1449,1153027619627016352),(1450,1080917243191697440),(1452,1153060608063275196),(1453,9408852905719624155286),(1454,9445818456959444689056),(1455,999917878961823879),(1456,1040455223679312073),(1457,123709689569425),(1458,124809335447748),(1460,30829305680793252013326340),(1461,463924642588205063),(1463,8117549280517545934988),(1464,17531416839961858464342022),(1465,508967237542551600),(1466,2072797),(1467,1819489987276972073),(1469,1153027620096835729),(1470,495452587550908438),(1471,999917878961954963),(1472,8560118009301034123397),(1473,69827176570988),(1475,454899300049502253),(1476,1031427681043259561),(1477,117661167575177),(1478,1148550411634647206),(1479,454892702644117512),(1480,3800484190580187258921),(1481,463901001410486280),(1482,26391433519121),(1483,1153061709118554343),(1484,589329282504676333603024257111),(1486,9445746397715535364256),(1487,16782821947026167265237107175562993670),(1488,1107986675685302438),(1489,1315079681447624741),(1490,55531914371117),(1491,30225285519868054475153412),(1492,17531343052985563626119172),(1493,40135395975204),(1494,31132238206555001039691794),(1495,126457260597415),(1497,4612194981816908029993),(1498,69827377856572),(1499,8154032899861215109193),(1500,126457260597391),(1501,255033179546553315131432206340),(1502,31131979925116371476004908),(1503,68723436593188),(1504,69827176489054),(1505,69827176489057),(1506,378340305340129286),(1507,3689727155044968611844),(1508,14942326625993236824068),(1511,43985364615209),(1512,3154452488),(1513,143617668984422448746939432964),(1514,9224218811452934684826),(1515,62128917299232),(1516,68726724976693),(1517,1107986125795172502),(1518,4612194981816908292169),(1519,508967236401504301),(1520,62129789599789),(1521,47832446869511),(1522,30829748429675369062522886),(1523,222109872169004),(1524,139104060448961),(1526,62127776071727),(1527,6913015855),(1528,247607655078599311672366743558),(1529,508950742452011053),(1530,1787975784867184646),(1531,7584079920),(1532,3221561349),(1533,1148557009711014110),(1535,12953329760),(1536,69827377684562),(1537,9408978988365301678134),(1539,1148518522240155798),(1541,9408924972109151125670),(1543,7584186439),(1544,490917101146767368),(1547,25841275027464),(1548,2398324451752210907140),(1549,631425591254415637752457429094),(1550,633902378470199081030495633462),(1552,1153061709118423223),(1553,1148557008100139191),(1556,1153061709118578919),(1557,110016861775407822307557420),(1558,495452588557656105),(1559,30239724216356),(1560,288262265613172780),(1561,1085497268072390852),(1562,508966136890007593),(1564,77380661294669605875671081),(1565,1148557007965921332),(1566,222105711337516),(1567,6789217039384394301477),(1568,6789217039384729919580),(1569,1157565304919687264),(1570,1153045212618481833),(1571,1148541612991119529),(1572,391858251249393671),(1573,9445881516150320717996),(1574,106115288604724),(1575,628947897750361596845895303334),(1576,508963388110798895),(1577,1751935993067790380),(1578,1819489987679658030),(1579,101167217918013),(1580,563000534983155748),(1581,37782953708079374922121269),(1582,139104127590618),(1583,391858252457369607),(1584,1040457421158785193),(1586,15100813376),(1587,118478530806414892184436742),(1588,1148518514588811287),(1589,74357830281905344559308966),(1590,77380661380311125580972207),(1591,138544975421525),(1592,71637415024765417651994760),(1595,62128917127173),(1596,1153060609002799278),(1598,99517749117092),(1599,1153060608197492910),(1600,995412079304810628),(1601,1148557009711120609),(1603,508963389318815791),(1604,131407545245776),(1605,7584186416),(1606,99517749108900),(1607,40136536670225),(1608,1044962114592628775),(1609,4685981958111746515017),(1610,97314363261008),(1611,9298240007367076315296),(1612,567488741514772519),(1613,38083524775852071021019158),(1614,77380144799410672119685280),(1615,77380144848956864352297136),(1617,255033179546521786635035754500),(1618,4685765752888469012484),(1620,132506252427473),(1621,436889300727111688),(1624,1139536614907355337),(1625,851279296895164548),(1626,8560320698774204096645),(1628,572019281996046430),(1629,12214525975),(1630,77380587593330981445533873),(1631,1153060609606770876),(1632,138000991568022),(1633,1148557009375174839),(1634,626473529050466816413817823404),(1636,16980353237),(1639,8301971678658546483336),(1641,270245118056177705),(1642,1148555359906676919),(1643,139100570427539),(1644,508967235126427693),(1645,1736791),(1647,9445872508950931841184),(1649,1040433780786299047),(1652,1040457422299799716),(1653,9335083949870810767524),(1654,62127776047141),(1658,8560329707623531487365),(1659,1107988324952621206),(1662,9335083949321054920897),(1664,423386197420032007),(1665,14631444677),(1670,125908712857797),(1671,1139548709803753685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6e39788750e55 0xc0e3ad83030d1d 0x19e4184811f0d85 0x6140a780190c26) (w 0x1e0c18181f90306 0xc0e00280651662 0x7e40bd80bb1759 0xc0c39786f10e56)) (q (w 0x1e2422383430cd6 0x1faa0bdcb1d038a 0x16843d582790526 0x4745e3427983f2) (w 0x22140c286c3029e 0x1943c186d503f2 0x127c0028b310d82 0x1b241a181c502f6))) (q (q (w 0xc0e522867882f7 0x1bb20bdcb1d02f5 0x19ae37586e70fca 0x1a3e3ad8b070ed1) (w 0x19e41848c930f45 0x6140a780190c26 0x1e0c34781f9110a 0xcac3358b3100ca)) (q (w 0x17a40e282e3000a 0x1b6c3c4834302f6 0xcc43f2466b8686 0x1bac1cb86ec8d1f) (w 0x53c00c8bc68db7 0x1943c18885030a 0x143b481f91662 0x17a436d8907093e)))) (q (q (q (w 0x149c5218a9c829f 0x1b8439787330db7 0x5ec2f4866b029e 0x1b4c0e287890686) (w 0x1e242088920829f 0xdc20bdc343029e 0xbfc027887b15b2 0x104408f84dd030a)) (q (w 0x19ae34786fc89bb 0x149c1428a7f0aa1 0x1c7c43a871a850b 0x1e241a1817b0bee) (w 0x9e414286d882f7 0x104422386d503f2 0xa161a186d484f3 0x19ac17182c50951))) (q (q (w 0x9e42f4844709ba 0x1e241a1814f09ee 0x1b040bd828503f2 0x12a436d875e8953) (w 0x5ec13c85e9050a 0x1e243608343029e 0xc4443d837482f7 0x16042e2851b0822)) (q (w 0x32c40bd42799496 0x53e369814f0f12 0x16242bd8a111229 0xafc56f417b92ce) (w 0x1f7c5854285888e 0x1e242fb82848687 0x9762e9825c850b 0x15d431e822f0c0d))))) (q (q (q (q (w 0x8be5f785d302aa 0xa163638285029d 0x2e7a254c1a911f9 0x19042eb83330ada) (w 0x137616882cb1142 0x13141fc8b2707e5 0xccc060822e89ef 0x1754450864107da)) (q (w 0x1a94399422f892e 0x30450345c58be6 0x8ac5c385c51662 0x17161428789080e) (w 0x17141bc83430df9 0x1e242f984070592 0x29d4142849717de 0xa243af43438f12))) (q (q (w 0x1e242f984470686 0xf145c38ca48513 0x91a1a1c3f50f0e 0x183c2ba8c5501ca) (w 0xccc1a180cf07de 0x13742e884f70996 0xb441658497059e 0x1514167822f0182)) (q (w 0x5c1a6422f8b5e 0x8bc2f9855e848f 0xa143c4828902ea 0x190a117c6d1029e) (w 0xee2142c32b1662 0x21d436a42898222 0x2612117c22f0da2 0x97c2664333888e)))) (q (q (q (w 0x17cc199425f9112 0xd0e2fb87bc8667 0xee652585850f35 0x3543be85d51111) (w 0x241c5a143ef8656 0x1cca203c7890666 0x137645f872319fa 0x97227bc3330da9)) (q (w 0x97c3d084c307da 0x8ac13084f70a4e 0x1e2420384dd01aa 0xc440bd8a4a84bb) (w 0x1b1413a86c90822 0x97436384470bee 0x1b0a0bdc789080e 0x1e2422386c70686))) (q (q (w 0x4cc1dc417b82f6 0x53c0bd822e84bb 0x1df41c9888882f7 0x1a8a1a1c32b01aa) (w 0x2ac42f48c1d0a36 0x26d21dcc4470ed2 0x29dc4b281f50ae2 0x1b1450f85250f8a)) (q (w 0x111c2f487ab0526 0x2fc21f6cb31093e 0xfb436c4407845a 0x1e2419983430772) (w 0x9e436443b982ea 0x5ec1dc84470bd2 0x1b64117814f0f12 0xee6198888884f3)))))) (q (q (q (q (q (w 0xcc426384611971 0xccc13c86d50a4e 0x9e60a7822f0f12 0x1b0c30c8c030e21) (w 0x1b0a02dc05b0686 0x7c437843ed8266 0x97436441f19512 0x1e24223805b0d86)) (q (w 0x1b541cb81f080b7 0x111c13c805b059e 0x53c11787890666 0x50c02dc6d302f6) (w 0x53e3c483790287 0x17340e085811189 0x17dc15c86b11522 0x9f452b417b888e))) (q (q (w 0x53c3c4814302f6 0x256c07441f184b6 0x50c22381f10d8e 0x7e45d540e98f12) (w 0x2c84088867c83e3 0x1b0416289bb022e 0xb8c0a787890286 0x24a451140e981d2)) (q (w 0x3a40a7c4111222 0x68c49f40e98f12 0x2e0401f8074845f 0x8843d78577022a) (w 0x20d4363827705fa 0x13a42f98b3b045e 0x50c3c4844700b6 0x5ec363407581d2)))) (q (q (q (w 0x53c03a81430f12 0x111c57c40758f12 0x1d416781430f12 0x9cc2ca8ba080eb) (w 0x1d416287b2829f 0x53a03ac0e90286 0x12cc12b40e982c6 0xc7425d414f8b96)) (q (w 0xb140a1417b827a 0x194251818484bb 0x2aac4dd81170d82 0xb8c0a1844704ba) (w 0x1b2403a8789038a 0x1e040ec818e838b 0x3441a81a511a6 0x9762be823b0472))) (q (q (w 0x111c68782c5029d 0x4cc630825d0f12 0x139467a884f0286 0x16c03a849b038a) (w 0x1e24223890a8287 0x138c25a82f10a3a 0x126c0a18ce90622 0xffa02dc05b00ea)) (q (w 0x69203ac467081e 0x169c2d48395103a 0x14d432e8b970afe 0x44424741438bde) (w 0x71621885ba829f 0x9761e4840b07fd 0x2f4a13bc0c10c11 0x15bc1f94279828e))))) (q (q (q (q (w 0x1532178ca0b0712 0x9e44a442fd8a02 0xcce11580bb0182 0x135c26a804b02dd) (w 0xe5600286cc86f3 0xe5e07689b9069d 0x1a9a223c05b0d95 0x12ce36384a3820a)) (q (w 0x29b226ec04b04dd 0x10ee21d85f70b46 0x3082223c005088d 0x226c00644f788ca) (w 0x4041c183748aef 0xe0e15f8be90226 0x19443081c90309 0x113c1c145c5823e))) (q (q (w 0x174658886cc8707 0xe0a2e9c93d0305 0x338c26f43838876 0x163c03a443b8936) (w 0x17de00380e080eb 0x2fea007c00f01d9 0x17fa30cc58f08ce 0x190e2e685cb0b42)) (q (w 0x2e3208ac115014d 0x334a335cacb0096 0x237442e468f8542 0x13fc2de46a5827a) (w 0xa401584ca8d63 0xffa015ca0d01da 0x1c0a2bec57d0b12 0x18a36dc705000a)))) (q (q (q (w 0x1a6c2864063874e 0x41443946518ca2 0x1402d8736820b 0x274c0d6817e8dbb) (w 0x143c51d411b8236 0x14042a480128dcf 0x1bb60fc82fc8a93 0x129c1f4842f0b79)) (q (w 0xca41a546f185fe 0x113454346fd9416 0x1e0605f8bf48edb 0x1e260a9832f0999) (w 0x22aa3cdc3410811 0x236c50747a3888a 0x25ec0ff47a781d6 0x1ebe07084088f57))) (q (q (w 0x12323d9c46710d9 0x1efa3dac4630872 0x19fc21947bd8892 0x19fc06284328f8b) (w 0x1f4e11b8b388cff 0x1f5e05e80c30c1d 0x21c415081231589 0x6d60da88e48fbf)) (q (w 0x2b3a3f2c46314f1 0x13a42bf85a70b52 0x1fae2f68a650a6a 0x2a623f7c56b07ed) (w 0x9c44dd84b909c2 0x23c418e813d02f6 0x207624d8abd046e 0x20ae56b83cd10dd))))))) (q (q (q (q (q (q (w 0x1e7a41acb010fe9 0x232241dcbf70a5a 0x8dc138828d008e 0x212605d8606851b) (w 0x24b2427c49717dd 0x1e5c1ee486190c6 0x17402b82848f2f 0x218e0fc8b72850b)) (q (w 0xaaa012c02507c9 0x116c1fc420d841a 0xc16339830490db 0x3b2339c22b153d) (w 0x9da439c0570062 0x1941cb42778176 0x223e2228c9c90f7 0x1ed644787b506e9))) (q (q (w 0x223e0d981ad05d9 0x1a72429c05710a5 0x2c407b48ab8936 0x108621080f2917f) (w 0x9e21f2c3cd07c9 0x2ec06088c38532 0x8ac13087fb0d1e 0x34c0288202918b)) (q (w 0x193c323860f0caa 0x2a22466c2ed0396 0x104424548db8892 0x23962318aa891bb) (w 0x2372473c44107c5 0xae454c48dd8892 0x241e2f689f2920b 0x299a485c519193d)))) (q (q (q (w 0x24a226c373089a 0x22542ee41df83be 0x244608789c4912b 0x150a3dac40b0f69) (w 0x26822aec55d041e 0x159a48ec2d305aa 0x7cc2a9455d8aba 0xbec10682f68aa7)) (q (w 0x162c21585ac841b 0xeb4517492190de 0x83c48a8cbc875b 0x24562888c32841f) (w 0x24a65098a9b0681 0x24fe02e80570c11 0x1bce37a80050de5 0x19ae565866b067d))) (q (q (w 0x1bd6130863d02ad 0x172248ec2cf1239 0x83a4a3c5cb0aaa 0x17ac4ed420f8bea) (w 0x138c0ee84da9293 0x15042c983370936 0x21c1c2453d8a7a 0x88c5bd4087861e)) (q (w 0x256e00a8128861f 0xe6c2eb838f0695 0xe6c239438f88be 0x17bc2a1496188be) (w 0x196a4b2c5610ace 0x37413549678b1e 0x2ea2135c597047e 0x6bc257497b974a))))) (q (q (q (q (w 0x26160838a80895f 0x283a4d0c5a70bbd 0x17bc50249c5863a 0x279e004878493b7) (w 0x14ca4efc5e713bd 0x1132189c31313c2 0xac3f9444d8012 0xc7a0e6c497039a)) (q (w 0x21221bfc02306fe 0x160c13348498182 0xbc24f9c5910bca 0xd7451642f1870e) (w 0x1124596435d880a 0xcec57d49fb8222 0x98c05c49ff8b2a 0xb205cc23704a6))) (q (q (w 0x2a8c25b4a0d8b2a 0xa4447b824f0972 0xf441e685810936 0xcfa148c3d30166) (w 0x150406e83751226 0x2c34e84d704de 0xa442c588210b56 0x68c2ca849b046e)) (q (w 0x21bc14580b90342 0x126c2ca82910b16 0x70c12b40b9846e 0x694148c139096e) (w 0x2e411b849b02d2 0x16ae400895c87a7 0x2d443cf83f90e99 0x2b243a5474d8d9e)))) (q (q (q (w 0x12243a6c74d0e7e 0x2d1c3fa835306aa 0x16b420f8373084a 0xcfc2c585ab0bfa) (w 0x9c406580dd0166 0x229c63588f3141a 0xc942928291034a 0x2e41e9869d09ae)) (q (w 0x126c2ca80090016 0x32d419f40b9846e 0x320425a4355800e 0x1fdc2878cc5128e) (w 0x135c0248a0d0a82 0x16544ff816d0d3a 0x3424d8aef046e 0x28344f743d38172))) (q (q (w 0x8dc1e9813d1122 0x16540b6826e87a7 0x16ae06582370a83 0x21be006813d18f9) (w 0x1d340658a0d0b56 0x16ae1e980b9046e 0x136c0b4816d10dd 0x126c2ca85ab064a)) (q (w 0x322d5c0b9046e 0x13540b6835586aa 0x2e424d859509ae 0x10a43fb8bd48e9b) (w 0xf4c59c85a10a76 0x1d3411b849b15de 0x16c44ff831e87a7 0x148c3fa84b7027a)))))) (q (q (q (q (q (w 0x20842c583d506e6 0x2e411b849b0b2a 0xf563a6853507a6 0xa4611b849b0521) (w 0x5b434e804904dd 0x8dc24d85950853 0x12222d8c0b9001a 0x162c1ba8423083a)) (q (w 0x148c14585550aae 0xc6c12b85ab082a 0x4f465a84b9096e 0x16540d283d50b62) (w 0x1d3429282370936 0xd521e9c29107a6 0x5a4506869d0092 0x2e411b849b07a6))) (q (q (w 0xf4e09e800c86ab 0x3409e885d0019 0x8dc24d842907ab 0xd562ca83550172) (w 0x10762ca833d15f5 0x148a211c31b06e9 0x162c0b48c6b0b86 0xdd43f883cf034a)) (q (w 0x12e425b831b04ae 0x1654148800d027a 0x126c20e80b9046e 0x138436a40b986aa) (w 0xf3c40a42918172 0x10a61d98cce86ab 0x1c4a2aac1391919 0x3b435486e112ae)))) (q (q (q (w 0x9ae135800c8aaf 0x1c9a2d5c39d1321 0x16c600286e31756 0x138c36085ab0d91) (w 0x2e4148832509ca 0xc5c22983e68b87 0x2b5c21583750792 0x8dc1e4858b01ba)) (q (w 0x2a6234ec5950936 0x5ec12b85c10702 0x2ab22e0c9c5027a 0x32354c0df02da) (w 0x162c35485c10d3a 0x8dc24d85950792 0x6922e0c0b909c2 0x1a7611b8595005a))) (q (q (w 0x1bac38f81050d75 0x20ac2aa869c820b 0x1aa624d8595046e 0x41625985570209) (w 0x20fc2abc8f30875 0x9c44bc884d0552 0xaa62e182370b2a 0x213414585570349)) (q (w 0x219c2e182370f72 0x1cba2abc49b0b2a 0x2e741cc8a9d179e 0x2a2c17f84170222) (w 0x107c2fe842507ce 0x1b8614583cd0b5a 0x168c371cceb06e9 0x1b1c37086c08dd7))))) (q (q (q (q (w 0x137c29288930dd6 0xaa408285c304c6 0x13942e086a90196 0xa2c05c84e309c2) (w 0x93c24d859510ce 0x105a2abc2c10aae 0x12c401283e70892 0x8dc2ab802584ae)) (q (w 0x2e427183cd0b82 0x155c14980248aaf 0x138c1e685c1046e 0x16a444943cd8172) (w 0x155611b85548aaf 0x41408888111739 0x12c420b82570526 0x10941f383e305fe))) (q (q (w 0x1a742d6841f0196 0x162c2e084e509c6 0x17f42ca849b046e 0x9220fc0b909c2) (w 0x138c2ab841f0516 0x162c2e085c30172 0x962ca849b046e 0x10ec14583d304ad)) (q (w 0x155401284d102da 0x162c1e685c30172 0x962ca849b046e 0x34341ba845107cd) (w 0x8dc2c580250b46 0x412012c5950936 0xfa420b8a1b1582 0xa4c0658a9908a6)))) (q (q (q (w 0x343412784bb0dc6 0x11442e541058796 0x1b540f886c8849f 0x95c08b86c10d8e) (w 0x1a740d288f3020a 0x8dc24d85950876 0x2e427084e509c6 0x9601285c10b86)) (q (w 0x7e40c2811718f9 0x1b1c36a86c900ca 0x138c11b81058d82 0x68c05c84e509c2) (w 0x4e456e41f1804a 0x126c18b81f10517 0x68c01241f18552 0x13942708105033e))) (q (q (w 0x99c13880b909c6 0x41611b859502da 0x95c28e82b10049 0x4f40bd881d0552) (w 0x126c0f88105001a 0x23b2012c3cd046e 0x280c442410581be 0x5ee0fc82370b2a)) (q (w 0x140bd80dd0d99 0x37c2d8417b8522 0x9544788117001a 0x37c36641f1846e) (w 0x77c0c884b2879b 0x12ec14989570206 0xf34006813d04ae 0x2a742a6839909fe)))))))) (q (q (q (q (q (q (q (w 0x7c413184df0a4a 0x138c11b849b0b2a 0x7e400282a90b86 0x5ec05c84e50522) (w 0x45c501817e82f7 0x1a720c8c2370b2a 0x64412b82af0582 0xa440fc823702f6)) (q (w 0x2e427186c882f7 0x2e427286c102f6 0x2e401286ca8173 0x9415486c6804b) (w 0x2e61ca86ca804b 0x5ee2e384830b95 0x60c0c8c8ff122d 0x93c20941f1913e))) (q (q (w 0x320c209417b82f6 0x126c25b8ceb099e 0x16840bd424f8a36 0x32cc0de8b0e82f7) (w 0xcf419d824f02f6 0x146c012849b0b2a 0xaf413f826482f7 0x8f40bd8ad31126)) (q (w 0x5b4012849b0a82 0x2ac420b417b86ea 0x37c26d84e3082a 0x165428d817b0092) (w 0x5ee1ba816d0936 0x6842438a1b01f9 0x32cc010813f070a 0x105c68684450976)))) (q (q (q (w 0xdd401280df082a 0x165426d84e315a6 0x1320dec16d0936 0xe141d980790122) (w 0x43c1df404d888a 0x9fc17c8453070a 0xf2420485d904ca 0x136c271804d082e)) (q (w 0x5b42ca84df0a76 0x9424d84bb0042 0x32cc09f81b515a6 0xdd40128d0d0976) (w 0x340de849b15a6 0x10545ad84188043 0x136c271826f0b12 0x340b6849b0b2a))) (q (q (w 0x8600681bd0042 0x17c461084810f09 0x99c06f827f082e 0x6942ab823d04de) (w 0x84546851f0702 0x2b4c26f84e30a76 0x9424d859509b6 0x340bd837502da)) (q (w 0x147c68684b48043 0x133c29d81a5082a 0x330413785dd047a 0x13624d85950be2) (w 0x229c0978cf70349 0x1e62ca84e5151e 0x1e413f87db07cd 0x9420a8d0d088a))))) (q (q (q (q (w 0xcf419d8049009a 0x34010816d06ea 0x8419d833d082e 0x3143654021801a) (w 0xcf401286f3009b 0x114c1f04079801a 0x1e4686826f0b12 0x841ba816d0b2a)) (q (w 0x1852010c00d0092 0xa043ba40798602 0x28dc12940918b76 0x317a09fc259027a) (w 0x1fac36f417b8ae6 0x53a0dac7190e3e 0x444530414f8776 0x93e2c787b2837b))) (q (q (w 0x18da0abc15704c1 0x1e7a13fc0570fae 0x113c3e1429183a6 0xaf62d384f68553) (w 0xeb21dfc3cf0fc9 0xe0c36b43ad89da 0xf4e2bf8556879b 0x1e5a1f0c32710d9)) (q (w 0x17d466f44138602 0xa160328284882b 0x24a031c17500c5 0x24e05480a103ae) (w 0xde20ebc3b7120d 0xde62b084d703aa 0x107e2f685a714a1 0x15fc41081d509ad)))) (q (q (q (w 0x6c43fd44258b1a 0x1ce221dc2a1176a 0x14641c24481800a 0x3743cd44838112) (w 0x402243c5970016 0x99a258c44f058a 0xc5425c44f784e2 0x138c3cc431589c6)) (q (w 0x29e22a0c5930936 0xde22aac58f08ce 0x135409e813306a6 0x30cc51d849b0b26) (w 0xe341fa413389c2 0xde61dd89c886a7 0x1e7a1fac38d13c9 0x13322abc38b0712))) (q (q (w 0xd32266c1cf03a6 0x14ec41045b18612 0x170e2248a5e8b83 0xdd22ecc14d0ef5) (w 0x10e452546158eda 0x13143d0469d8796 0x22545728226898b 0x89e17d82f7036e)) (q (w 0x5ac03d804503c1 0x2b644ee404589c2 0x12d20f0cb6102d7 0x1f9a17bc30d18e2) (w 0x115450746a9846e 0x1b860f789d08dbf 0x2262371c45b17ad 0x17b459e46eb8682)))))) (q (q (q (q (q (w 0x1ce617f882c8de7 0x22ca3a6c1091339 0xc9c4f6477585fe 0x16ce10e85b28ef7) (w 0x1e5e29f88210bc9 0x2462cd80911025 0xaf23ccccc10bc9 0x1a841ba42bd8be2)) (q (w 0x1a8629a841f0bda 0x1e6e0d288211019 0x134e20484d30bc9 0x132c29281450f31) (w 0x2923ccc591098e 0x83411347a1810a 0x154a106c5f1188e 0x2540ff42278a0a))) (q (q (w 0x154e2888560812b 0x5ca2b0c45b08e5 0x103c30a4173807a 0x55e11981568f67) (w 0x152c2a881ad0f55 0x1eae2f987d8835b 0x25ba3e1c83f0d85 0x16c36b47d9960a)) (q (w 0x1f9607381808fb7 0x19c23f3c08d1399 0x26823f5c49b09c2 0x5ec159480d8b1a) (w 0x18d416689d482f7 0x16c24042b3824e 0xc4e189836c8903 0x1f92408c4691341)))) (q (q (q (w 0xb4c06680d10efe 0x1eea3bfc14d10fe 0x1f962d384690fc6 0x264a40ac33107f1) (w 0x47c462481d8532 0x20fe21788609057 0x10bc2da868907d1 0x9840e78ca28d13)) (q (w 0x11a455448618456 0x11143d848678b1e 0x1e5449d82588f63 0x1b0a15cc2b9135a) (w 0xf41b4479584e2 0x119c625404b8096 0x22b423a849290df 0xedc20785f90226))) (q (q (w 0x226610d890a912b 0x1d022e1c4110b85 0x170c05c48ad800a 0x1b0a44ac6d5112a) (w 0x2d0405c48c59636 0xdd247bc6d511db 0x165c20780dd11ca 0x103c1df837491cb)) (q (w 0x239400648ff8b2e 0x239644a88f711fe 0xdf424982ef0ac5 0x59c025854306f6) (w 0xedc2fc8aad04d2 0x162406f87a90b2e 0x162a025c40f0672 0x68c1d685ad093a))))) (q (q (q (q (w 0xdcc1c18171149e 0xf44207878d155a 0x3411f80dd0bf2 0x9d42cb84bf0096) (w 0x3411f80dd04d2 0xbbe2cb84bf0096 0x1ae219cc5f91889 0x293c0ed811515d6)) (q (w 0xd74556814502e2 0x47c006823f07a2 0x139c3ac804b0dd2 0x165c20783b709da) (w 0xce444b82710d86 0x15741c08b3e8097 0x2264437840f076e 0x2ab2025c5f90096))) (q (q (w 0x226c2c4800d007a 0x12c19b879d12b2 0xbbc4f0840f076e 0x45620887b08097) (w 0x23b2138c41b0d85 0x1b5444a88e50096 0x1084080404b8d92 0xce615d82ef81ee)) (q (w 0xf621aec6690d85 0x168c28789fd0046 0x2dba1d6c7d90b4a 0x10ac14783e712d6) (w 0x293a147c0ff0b02 0xf6617a89550cba 0x1d0a20dc05b0d99 0x12043a245438dba)))) (q (q (q (w 0xb4462a86e48903 0x169605d89b48abb 0x24d22d6c4651019 0x832334c11f0d12) (w 0x31438a420d8226 0x1b7641f88068d13 0xa3a001c0030d85 0x11544b78a6b1606)) (q (w 0x14043fe428f857e 0x3de21080f68dcb 0x108629a857f172d 0x1a7a374c8410201) (w 0x27843ce478d90e6 0x1ea611d82568f3b 0x36606c832d07f1 0xdb61b68d0306dd))) (q (q (w 0xdbe12582a11185 0x239a3d8c9390d85 0x1bc437247d98796 0x26aa378c501107a) (w 0x1ff62188501187e 0xdb2403c0d50d99 0x228c459436d8076 0x28c2406c3011452)) (q (w 0x284c1ba483f9992 0x8ac1b78260912b 0x22660a28acc86df 0x51c199c3330c95) (w 0x51e11580d504c2 0x16e2451c3b3091d 0x51a090c2a10242 0xcca0a3c22b0d1e))))))) (q (q (q (q (q (q (w 0x2dc2199c22b0d1e 0x7262a680350392 0x230e38687ed0d55 0x2682472c2c918a5) (w 0x10fc1f148e78b1e 0xade15b86c2887f 0x2a82476c1d90035 0x2fb247bc10f0446)) (q (w 0x94c36148ff8396 0x242e2738a9484a7 0x1542489c4610f3d 0x1da48bc52f0396) (w 0x27a00dc0a70036 0x27e5dc8083145a 0x17720ebc4e703ad 0x116c27d45398a72))) (q (q (w 0x24a62348928926b 0x2b1211dc23b0d85 0x223c1768a150352 0xb0436149398536) (w 0x4de09b86c28583 0x1b0a095c12b0d85 0x954361425184a2 0x1dc63b886c284ab)) (q (w 0x1b0a15ac2b50d85 0x964361425784ae 0x1dce3b986c284b3 0x1b0a098c1310d85) (w 0x8dc361427384e6 0x93612686c2846f 0x1b0a11cc2390d85 0xac436142af855e)))) (q (q (q (w 0x4e609c86c28563 0x9ea09ec13d0d85 0xb14361427b848a 0xb0e16186c2858b) (w 0x1b0a419c8330d85 0x1f4436148419082 0x2d612280b48fa3 0x1b0a446c88d0d85)) (q (w 0x1fdc361484d909a 0x23d647a86c28fef 0x1b0a478c8f10d85 0x249c36148d991b2) (w 0x5e60bc86c2924f 0x1b0a49dc9bb0d85 0x2764361494792f2 0x25664f186c292ab))) (q (q (w 0x1b0a3f0c7e10d85 0x271c361488b9116 0x23a647486c292bb 0x1b0a4b5ca4d0d85) (w 0x2a94361497994b2 0x26d655a86c2933b 0x1b0a45ec8bd0d85 0x26f436149bb9652)) (q (w 0x271e5ed86c2937b 0x1b0a481c9030d85 0x263436149c99882 0x91612286f6931b) (w 0x1b0a37bc8bb0d85 0x2e2436148bb9566 0x27565a986c293a3 0x1b0a4ecca3f0d85))))) (q (q (q (q (w 0x1ee436147ad8f5a 0x19f633e86c28f73 0x1b0a4f1ccd70d85 0x3a436149e5996a) (w 0x1e4e3c986c281d3 0x1b0a117c22f0d85 0x1a9436149ed98ae 0x241648286c28d4b)) (q (w 0x1b0a146c28d0d85 0xf5436147d38fa6 0xa2e14586c287ab 0x1b0a338c6710d85) (w 0x94361413f827e 0x13de27b86c2804b 0x1b0a099c1330d85 0x1aa436144b18962))) (q (q (w 0x26ce4d986c28d53 0x1b0a4f7caed0d85 0xf6436147a98f52 0x1fae3f586c287b3) (w 0x1b0a15cc2b90d85 0x203436147fd8ffa 0x1b0e37486c2901b 0x2e0a18ac49b0629)) (q (w 0xd3a374c59b0a02 0x18a4fec55707ea 0x109c4d040638a8a 0x166c5c1442781e6) (w 0x1bb41c58c3493ff 0xabc12b438b8a02 0x239c56c4a038472 0x29ba473c4670922)))) (q (q (q (w 0xdc401f83d50b0a 0x194a1b3c3e506ce 0x13444ee43718b1e 0x16045af800d0bca) (w 0xcdc2c983ff07a2 0x119421e81bc87cb 0x67c0dd861087ff 0xf2420783e289a3)) (q (w 0x11a42ed46538892 0xa222edc58f0b4e 0xe0c36349dd885e 0x1b5c508c6cf141b) (w 0x940014a1f85a2 0x288e00480e09443 0x3229ec53d1411 0x68419c4a2d883a))) (q (q (w 0x101423f84088673 0x6e1dd801a880b 0x104a23fc1191821 0x12d2209c3010c3e) (w 0x1446186851109da 0x13ea30fc5091429 0x1540c24a2f88be 0x28de114825480ab)) (q (w 0x5fa51ec1171491 0x7a45f64a3f85d6 0x291611c88929487 0x2efc5ec811f0a11) (w 0x169c1ba4a498332 0x29360f48c509497 0x29461e5851106e9 0x1f2c52bc7d906e9)))))) (q (q (q (q (q (w 0x32ec403870494b3 0x296420886ce900f 0x137602484dc94b3 0x2f0a530c3f51049) (w 0x13141564a638b36 0x117406a8b4f104a 0x15e62bc8622898b 0x2bfa25ec6b10979)) (q (w 0x18ac1888b6514a2 0x5e64f081788c47 0xfca358c2110c75 0x116c2948331110e) (w 0x116e1db88dc87e7 0x4de160813704ad 0xe82412c13904ad 0x78c05143a18b36))) (q (q (w 0x92c0d8854c8147 0x1a82443c29b03ea 0x2b641f246a189c2 0xf965b08467081e) (w 0x2fda528c39d0a95 0x1022533c38917be 0x29b62cb83d101ba 0xa7455d8c5b15a9)) (q (w 0x6cc2574a6f8862 0xd441c38a2a895f 0x17cc16285cc86a3 0x29d622386cc9457) (w 0x1f1a004c0090bed 0x25042e445f78b02 0x42441145c98b8e 0x250638f87530ece)))) (q (q (q (w 0x23ea53bc2371191 0x118446a48fb88c2 0x14c4230839094f3 0x21642dd43918aae) (w 0x29fe207828890b3 0x27aa4e8c9d10d81 0xff46034a8187b6 0x334068860287fb)) (q (w 0x2a2e19f84da950f 0x6d638c84670369 0x2532547c33700e9 0x156415c4a918066) (w 0x6560ca86c08573 0x26b22acc2b704b1 0x26b64978c3b0702 0x1b0254ac58704a5))) (q (q (w 0x2e4c36943ed87da 0x2a7e11d8254953b 0x94a43bc8770d91 0x1dd41f34aa18b06) (w 0x275437b4775885e 0x1fa436046f78be2 0xc940a2885a8fd3 0x135606a84d509ae)) (q (w 0x135242dc3251131 0x22662c685350af2 0xf244c0843f06e9 0x260610d81c6887f) (w 0xb44172865111f9 0x210247ec5271142 0x9cc11b826702b6 0x1e861d987a093ab))))) (q (q (q (q (w 0x1a8c07e842b0bc9 0xecc468853f06ea 0x20c48780a1043a 0xdd207ec043007a) (w 0x268210ec3bb100a 0x1a8c1ba87d9090a 0x3352214c429014e 0x1e1435181d90856)) (q (w 0x2741d986c301f2 0x335204ec4490016 0x6f411281d91496 0x28404180850d46) (w 0x16442248429013a 0x20c45f82ee813b 0x23ba050c1a10582 0x22140c186c9009e))) (q (q (w 0x17842f686d503f2 0x11943d0837485df 0x293c0ed81dd05de 0x301c360814502e2) (w 0x5c611b84a30206 0x121410e8225014d 0x119c5af8b490bbe 0x3f400288210d9a)) (q (w 0x59c04e88410d96 0x9bc26e803d0086 0xb8c11b84a302e2 0x16444e385910206) (w 0xdd2021c1090d9e 0x2c40598ac11526 0x336a059c891001a 0x2cc020803b013a)))) (q (q (q (w 0x112466d40418d9a 0x25640ad8a76813b 0x1b3404e804104e6 0x23b2020c2e3046e) (w 0x24a42f2848503be 0x210415784270b4e 0x90c53f80f90f0a 0x34468808108ce)) (q (w 0x128c02080dd01be 0x42402186cf0b22 0x1e9427e40418206 0x335403d84df0d46) (w 0x28437683d30a4a 0x111c00286d70d96 0x128c36886cd0daa 0x10401285910206))) (q (q (w 0x38c02480470d82 0x11c02488d68087 0x10c29a85ed01c6 0x10e02080e90082) (w 0x210445f891f04b1 0x3a401282371182 0x13f41ac8614813b 0x169c1e984d70bda)) (q (w 0x2ce2f285790bc2 0x11941ba8ac10965 0xb04420853b0166 0x3a404e826312ba) (w 0xb8c11b80430162 0x10401285910206 0x27646882428087 0x210429d8a4b0bc9))))))))) (q (q (q (q (q (q (q (q (w 0x34251844d013a 0x10c23380dd01be 0x10e02085910206 0x10c059c1090d9d) (w 0x1b341f286c88087 0x1124365800500f2 0x3bc0064079885e 0x40404181a50486)) (q (w 0x1b5c280807901f6 0x5b40b488410cfa 0x301c36a80250da2 0x10c25188bb046e) (w 0xdd203cc0410206 0x17b420f846716ba 0x1e4c016884081d3 0x14365844913f6))) (q (q (w 0x1e42f680e90d9a 0x942c882370946 0x40c02080431176 0x1f4436b402d8166) (w 0x10e06f87708083 0x76c1bc86e90da9 0x28fc3c740798da2 0x964360842f022e)) (q (w 0x1e442087730486 0x51400688f10102 0x10c3b8826701ba 0x40c11b80050d9a) (w 0xb436c80410946 0x23ec00d86d48087 0x76c0ea86d312d6 0x99c46089d5008e)))) (q (q (q (w 0x112436c84a30206 0x1dc411b825312b2 0x1b2c3de86cd005a 0xcac1c8401b8086) (w 0x11241f184110d92 0x1b4c36680050d96 0x6c2bd85950b2e 0x2cc01686d90082)) (q (w 0x113c28b8a2a8037 0x3ac0cd893a8083 0xcdc2bb40438d82 0x1b4c043890b02da) (w 0x175c5e083750a4a 0x103c53f845908c6 0x13fc2ab89830d92 0x128c1dd82e7176a))) (q (q (w 0x1e62cd80050d9a 0x1e421782e70f1d 0x1a4c4f08aac80f3 0x1b240278145081e) (w 0x6c45d5818502fe 0xba41658bb5143a 0x1e436882d105ce 0x1b0411b80050d9a)) (q (w 0x6c01686d904e6 0x1b2203cc0b30daa 0x287452c81b11756 0x142c3e28be6810f) (w 0xb2c3c78bb5010e 0x166c16882e705d2 0x9cc36080790d96 0x6c01686d90212))))) (q (q (q (q (w 0x21e0fc883a80f3 0x1b6413986c100f2 0xdd2016c01b005a 0xaa42f984630f92) (w 0x1b540fc804280f3 0xb1422386cd00f2 0x2cc251802d0dae 0xb8c00d82730d82)) (q (w 0x102426e800c8037 0x118c3ee83cf01e2 0x90c4f08597046e 0x1b5c162844f0222) (w 0xdd404284b0805b 0xb636b8111005a 0x18b449389e30019 0x60a021c23704e6))) (q (q (w 0x1b0402f80ed012e 0xb435381fd0086 0x165c36b801b046e 0x10e32986ca805b) (w 0x1b0449389e11175 0x1dc203cc3eb1442 0x25e2cb892713c2 0x25c36089ed12ad)) (q (w 0x293204bc01b046e 0x6bc47e894f073e 0x3a60fc828102fe 0x2ab44f0813d04ad) (w 0x255c14980e9028a 0x1b040018a210da6 0xb4367809704e6 0x6c11b825b07d6)))) (q (q (q (w 0x1b2a016c6d714ea 0x188c36440979622 0x240c11784a081d3 0x113c45e80411376) (w 0x11da020c5f3058a 0x2f0a077c42f08be 0x1b6407785cb0b32 0x1b3c28782c5133a)) (q (w 0xc51086d30082 0x111c00d80410d9e 0x1b5c01686d50d82 0x3406e8770805b) (w 0xb4139862d124e 0x1b5c22386cd0b2e 0x13b43d5402d846e 0x16844bf4041876e))) (q (q (w 0x1c1402d86da81df 0x3e666483e681e3 0x204207ec4f30d81 0x10443d1413d8b1e) (w 0x5b62c7892882cf 0x239a0b8c3b511ed 0x16844a4419b881e 0x76e11b84f683ab)) (q (w 0x11210ec3d1090d 0x17b443740458a6e 0x8be2c885dc844b 0x134a121c58d1515) (w 0x179c42a42638b1a 0xaa6198839084df 0x1b72015c4970055 0x84c36042af8cd2)))))) (q (q (q (q (q (w 0x85610a86c08427 0x1b0210bc2170d81 0x4ac360412d825a 0x81e10386c08257) (w 0x1b0210fc21f0d81 0x13bc36042218442 0xd6627286c085df 0x1b021bcc4f10d81)) (q (w 0x13ac360439189d2 0x9d613a86c087a7 0x1b021f2cc4d0d81 0x824360420b8416) (w 0x1ce03986c08413 0x1b02037c06f0d81 0x1b4360406980d2 0x4c609886c080db))) (q (q (w 0x1b02139c2730d81 0x56c36041898312 0x5760ae86c082b7 0x1b020afc15f0d81) (w 0x58c360416582ca 0x4be09786c082c7 0x1b0209ac1350d81 0x61c360407180e2)) (q (w 0x5860b086c0830f 0x1b020c6c18d0d81 0x64c360418b8316 0x63e0c786c08327) (w 0x5020b7c17502dd 0x5d413e414182ea 0x109e0ba84fc84fb 0x9ea03bc17500ed)))) (q (q (q (w 0x45c12b417582ea 0xa8423f8bb484f7 0x10ae1f684b88853 0x136a227c2210325) (w 0x1fe462c446382c6 0x13fc3fc85bc88cb 0x119623281170976 0x118a23fc2ef0855)) (q (w 0xc433a44638b2a 0x21942e28b8f177e 0x992243c065023e 0x20aa250c16304ea) (w 0xd0412e44b181ca 0x976329858f08ce 0x134e110827505f5 0x92c3468573130d))) (q (q (w 0x183c524833489bf 0x844060869b0176 0x3045b443358d62 0x63a272c0350656) (w 0x61c13544e9825e 0x9d42274187803a 0x113e03889e084d7 0x1a7a275c275158d)) (q (w 0x160c09b44ed930e 0x168c15f8cbe826f 0x13c61f282f489df 0x692279c5310c81) (w 0x2aea105c2170416 0x179c1b144f78862 0x58c13a88c886c7 0xcfc024866e89fb))))) (q (q (q (q (w 0x294219fc46304ea 0xe7400945378a52 0x17402b86130cf2 0x2a401c80a48a7f) (w 0x17842e085de8073 0x294c26188568153 0x244a261c56f01aa 0x2d9425d45778a5a)) (q (w 0x15ee0b188b08977 0x191c5df8015024d 0x140415745c18c66 0x58406f8264855f) (w 0x17763158a5e8b97 0x177450984410fc9 0x184e14e86dc8883 0x30b4316c525136d))) (q (q (w 0xcec0b2807a8c67 0x126c09a885c80f7 0xcdc189433b86b2 0x8f4275431387a6) (w 0x64c1098207034a 0x962275c3d302c6 0xfb44da46698262 0x19d610381a48cdf)) (q (w 0x7a417e81d1101d 0x1f7c5ec87d483a3 0xd4c1fb42fd8a02 0x58c1ac88aa86a7) (w 0xa341ec826687ef 0x76a146c795046e 0x1fda0edc7c302b6 0xf662d080ef0a72)))) (q (q (q (w 0x2aba29cc4691245 0xd5c5a4467d96ea 0x1064200435790ce 0x1bf2346c34106e2) (w 0x9d42e54693892e 0x69409581948b97 0xdd201ec15d007a 0x11541d645db8bb6)) (q (w 0xeb64b782bf14d6 0x1ac61c8815f18d5 0x1e2a2e3c92f0b8d 0x754664846918ba) (w 0x1b0e1be83e68d83 0x1bb62d087c10f16 0x2a9a37ec3830e29 0x15562c784670aaa))) (q (q (w 0x29723b9c43d06e9 0xd3a3c5c46711a2 0x125c195828505e2 0x109640f8424850b) (w 0xbd23c9c535120e 0x14ec0d287c30426 0xf942ef85e10b52 0x4ec18d891a8f43)) (q (w 0x16b41ba413b8a3e 0x83613a820c8637 0x44c5ae451f8b1a 0x119c52585de8b5b) (w 0xf40c647a38b1e 0x8844408374807b 0x1e9629a841f0722 0x1eae1d885190ac5))))))) (q (q (q (q (q (q (w 0x11141d886c30ac5 0x16042d483750c3a 0x158e29a841f1852 0x3406f84dd16b5) (w 0x14644b284f90276 0x8742c08583044a 0x1644233889d14b6 0x4ee15e83750762)) (q (w 0x225a15ec3bf0dd5 0x76c27843bf84ea 0x144c51d44dd8442 0x10e456c461d825e) (w 0x1a8c2088491091a 0x78c435416782ce 0x10e62928ae30aa2 0x4bc0418215038d))) (q (q (w 0x147409784b68923 0x6ec0e08194825f 0x1b0e09588328383 0x9cc0b080df0d51) (w 0x9cc16186c281bf 0x56c3fb825282c3 0x134139823704ce 0xb0e30086c50b22)) (q (w 0x23d40b089d10b91 0x26fa0b0c2730b42 0x1aa636b85c98862 0x1b1c0b086cb0036) (w 0x2f74337874e8d87 0x1d4439487530eaa 0x58413986c30e6e 0x58616186c5009a)))) (q (q (q (w 0x1cd2161c1ab17e5 0xfb427a46c387e6 0x194227ac18b0326 0x299c180854b0592) (w 0x28cc16689f70726 0x2cc0b086eb8746 0xe243a647358daa 0x1cd43e0c10905be)) (q (w 0xe3432047358d92 0x14942a58be10ca2 0x116416482cd0bca 0x28cc1d1858f0c83) (w 0x1cfc36185a10212 0x16d433b86168ca3 0x2fdc1c685370a92 0x24cc0848a330ca2))) (q (q (w 0x1cd4392873b0e7a 0x2a9a0b0c6c702c2 0x163c2ef8581150a 0x5860b086ce8a93) (w 0x179c1ec853906e9 0x18d434a45398b1e 0xbbc0334617824e 0xc0434940678bce)) (q (w 0x5b41ec83748ca3 0x1202349c5e70b1e 0x1c9c08480670ca2 0x58406286930e8e) (w 0x1aa2033c0050832 0x10aa033c0670166 0x27dc4f482ff092a 0x19e03386ca82c3))))) (q (q (q (q (w 0x116406589091955 0x12064be898500c2 0x80c32a8b350b81 0x42441189390396) (w 0x19e03386c68407 0x30f41598bc910c1 0x194633989390592 0x1b5a033c0670d9d)) (q (w 0x29d436b46938c32 0x6760ce82d88d53 0xb662f485a10fc1 0x17a633180670dae) (w 0xdd2361c2730cdd 0x1c965b18039010a 0x29c041808f0349 0x4f415e84850072))) (q (q (w 0xaf62c780690e4a 0xf3c1a087790f5d 0xdce2c783730b4e 0x2c405b8405091d) (w 0x113456083b3001a 0x1b42058c3750682 0x28a436282730cde 0x8240d240b78daa)) (q (w 0x280c15e82150413 0xaf636886a707da 0x1a9a1d9c1110d4d 0xdcc05844058fda) (w 0x96c2c7846711a2 0xaf43f683b3080a 0x2dc3f683b31452 0x20343ac40b18daa)))) (q (q (q (w 0x2de385827313a2 0x15bc1a385b507b9 0x2fbc26685510a9a 0xa7c172894f0a56) (w 0x274436842bd852e 0xa4c05b8bdd0d8a 0x96424b8a3c816f 0x1c3413989d10eb6)) (q (w 0x2de14980b70ec2 0x214c1a3c7d71879 0x2dc1b9c29f05ce 0x17a433180670162) (w 0x1b2c36486c7072a 0x2de30b861e8163 0x71a202cb5d0f45 0x169c1ba85190112))) (q (q (w 0x17b448c85df0256 0x85c160858f08ce 0x119c2f68918838f 0x2c40e382178b1e) (w 0x1b2c1ca8067018a 0x119c2f6892280cf 0x26b41ba40b18b1e 0x5b406281c78dae)) (q (w 0x1ad20b6c41900ce 0x19a40bc4485821e 0x76e13a858f03b6 0x206c0758329069d) (w 0x1b3c36a84310746 0x5b60b686d30d92 0x1b42266cb1306e9 0x222a295c6d70cfa)))))) (q (q (q (q (q (w 0x198c1f28481131e 0x19c0b684190bde 0x222a0b6c6cf0d92 0x12061f285f10226) (w 0x16d61498b150b75 0x19c0b686630901 0x19e36583950d96 0x173423485171895)) (q (w 0x330c2f38b7506ea 0x17b43c5416d86c6 0xb240fa8bba86c7 0x304166822b161a) (w 0x167405b8bbe83eb 0x2c340e580c1129e 0x2de14e81091272 0x26da248c51d0921))) (q (q (w 0x12440d281dd04da 0xde41f6818f08ae 0xd520eec0730b42 0x12741ba84690896) (w 0x163c2f3899d07b2 0x124410481dc86ab 0x1b441f68a03058a 0x7762d0810b0d4e)) (q (w 0x77424b80b313d1 0x1b3c36b804d00ce 0x2cc4d341dd8da6 0x64643897a8413) (w 0x1b3a00cc4971332 0x1b520eec1dd0412 0x17221aac6d706aa 0x77436783550166)))) (q (q (q (w 0x262c32141dd809a 0x1b1a1aac42f0726 0x1eca0eec39503ba 0x103c1448111087a) (w 0x12dc2c382568513 0x10f427f8c8a887b 0x1aac0fec29303fa 0x151436182891186)) (q (w 0x112e23383ed06f2 0x96466a88f31081 0x16f222bc2371366 0x1276461849193ba) (w 0x14a426381c90991 0x125c4b6849d053e 0x151438587091032 0x3409884568393))) (q (q (w 0x72406f827316fe 0x119c2c786d70896 0x13fc21e41c9881e 0x1a9c0fe87ec887b) (w 0x7f61f683790512 0x1b4435385010921 0xa2620784670fda 0x1b44280801913a5)) (q (w 0x7f414482970da6 0x19c23381c90dae 0x1b1c02681dd0c32 0x641b186d48033) (w 0x148a00cc1dd00ce 0x12dc18683650382 0x7261f683790856 0x12f200cc0190729))))) (q (q (q (q (w 0x1b2a0eec84505fe 0x3bc1ba40198032 0x2432077c5eb027a 0x24bc07741fd843e) (w 0xc343dd889481df 0x1ee421589e50392 0xde41f282b711b2 0xa4c21e428987da)) (q (w 0x19c0778288861b 0xae2033c0190cc6 0x7f435b43658b1e 0x1b5c2188a350ffa) (w 0x198c36a83e5056e 0x19c1b286cf0032 0x120400c866307ca 0x1b2c1ca80190cc6))) (q (q (w 0x17bc11084f080cf 0x64033804d056e 0x11e41aa847a8033 0x136c19e81de80cf) (w 0xff21aac88309ae 0x126c097879b0b12 0x58c1ac88ab114e 0x3409a831486cb)) (q (w 0xdd40d283cf0482 0x126c1e98801025e 0x4be2a0815f02ca 0x5ac1e8836d0019) (w 0x2d8419b8a8f11be 0x9bc36b4135881e 0x1e4a0b5c5350b1a 0x17b42338a651952)))) (q (q (q (w 0x15fc1174241883e 0x28c2117c16309ae 0x161c231426f96ea 0x124121431589fa) (w 0x9d40b18265062a 0x176a132c4fd0b0e 0x227218ac5350bde 0x4d21b6c4fd0b06)) (q (w 0x163409743fd87a6 0xd541cc80a2825f 0x13fc581854b0a9a 0x29a42928b750c86) (w 0x1cc16283d30b1a 0x58c56340a3825e 0x112e11b8273087b 0x115e06280190d8a))) (q (q (w 0x12e427f82ff0eed 0x118e24d83ed096e 0xf662f383d90bb5 0x1cac3ad81090dd5) (w 0x190c27f8c0e88f7 0x211c49982c5085e 0x11ec240c6c90746 0x4244fb449186b2)) (q (w 0x12f63978301093b 0x1b1c1ac847b0922 0x2aa2248c6d70d9e 0xc7c2348a9b1446) (w 0xfb425c880306ea 0x12f2263c58d0936 0x1b3c363847b0902 0x1064248825b098e)))))))) (q (q (q (q (q (q (q (w 0x1b5c00c80c508ae 0x4ac0b2818e8833 0x1f8c29081bb01c2 0xdd4321846906ae) (w 0x16841e983af16ea 0x12b2070c073058a 0x3841b582ff04f6 0x1cc0518587092a)) (q (w 0xcdc1e9845704b6 0xb1400c8419025e 0x1c40064073818a 0x1cc353407180da) (w 0x4bc2d0810b0da2 0x28e36a84190032 0x1ab408383a900cd 0x1c7c38d86ef00e6))) (q (q (w 0x106409780c50146 0x19e36b86cf0032 0x1d32039c35908c5 0x197a051c6d5073e) (w 0x2e8c070c2a30c6a 0x12942de859d174a 0x26ac4e1850110be 0x28c38f80730e36)) (q (w 0x19c06280190862 0xf6436b40678d9e 0x1b1c3e0858d0a6a 0x1b3c00c8067018a) (w 0x13543834067872a 0x1562039c49b004a 0x19c051c3e507da 0x30ec36b412f818a)))) (q (q (q (w 0xdae2f584ee8547 0xdac2f143af8eba 0xa8c21783af0f62 0xf9409781c7056e) (w 0x962097c0c500ce 0x12dc25c837d120a 0xf9424d835907da 0x26f43fe872e838f)) (q (w 0x4bc21881c70da2 0x64062806707ca 0x641378288825f 0xa8a0e3c0c500ce) (w 0xadc0fe426f885e 0x28d415c83e50d7a 0xf942c681c704de 0x4bc36a8019018a))) (q (q (w 0xdf444a41c780ce 0xfb425b84b90392 0x72619b83d30936 0x16bc0e487fd0da1) (w 0xf9409786d5038e 0x4be00c80c500ce 0x14d41c888810629 0x1b3a0e3c2210bde)) (q (w 0x6403381c7025e 0x4be3498067872a 0xf3c0c7800904c5 0x7c21181bb0b4e) (w 0x12e41be8523063e 0x941ac83ed096e 0x18641fe84670936 0x72600c80c500ce))))) (q (q (q (q (w 0x54092827f06a1 0x20f414f8413024b 0x20bc38088190e12 0x7241fe844b0dfe) (w 0x4bc00c8067018a 0x98406582628393 0x8a42c18589028a 0xc7c00f8257031e)) (q (w 0xdf429181bb0386 0xd641f684b70972 0x28a20e1c0190936 0x8a636a86d106e6) (w 0x28a445984af0249 0x8a40da871b102e 0xff436483fd08da 0x186409781c90386))) (q (q (w 0x31400c846707fa 0x49600286cd00ce 0xdd41d887931851 0x4941c8841f0bda) (w 0x1e82092c0670032 0x4942f8839508ce 0x642c680c500ce 0x42437140198d96)) (q (w 0x14e196805280cf 0x177a092c37d1531 0x30e4065832515ee 0x20da097c58f10fe) (w 0xd6c05341b5865e 0x29e43383571692 0x10042c083250c65 0x25320e1c58f0806)))) (q (q (q (w 0x7a40bf41c99382 0x32114cc991346 0xdd43bc8b49067a 0x268a131c3750b4e) (w 0x16740e2426f8586 0x192a144c29904ff 0x2df2151c609103a 0xb436242b98c5a)) (q (w 0x15340d98973059a 0x255c14089b70a4a 0x198c00c81f90166 0x1a5c28643158b42) (w 0xa9c4278661063f 0x14942a681b312e6 0x7e44ab8281136e 0x190c28d8002854f))) (q (q (w 0xa4c1718477085e 0x9b405986cf12ae 0xfac331831508b2 0x1b1a136c6d70032) (w 0x1b5c136866301de 0xc560758b9284db 0x253c0e7827b02fd 0x826104826c84f7)) (q (w 0x7cc5be85470505 0xa0e18a80e503d2 0xcb63ca88f102f1 0x6400186c5046e) (w 0xd5e36383eb0cc6 0x10c4141435b8412 0x644d3835b0da6 0x826104826d0cc6)))))) (q (q (q (q (q (w 0x20e2141c9a704d9 0xbdc1ba436b871a 0x78c0358047014e 0x14ec1aa855102de) (w 0x150450484e30a4a 0x1a9c1b586c9066e 0x11cc24d80190b1e 0x96c13684310206)) (q (w 0xa0c083820906b6 0x198c00c83eb0006 0x240412b406b873e 0x1ae03586ce814f) (w 0xb820b7c1f90629 0xa7c1a342098b06 0x24a136c03712ae 0x1dcc080407780ee))) (q (q (w 0xbde5b083748507 0xae4192858100e9 0x70c06584670bb2 0xb04412407588ce) (w 0x119c43386148387 0x103c3b682f68573 0x1b2415e895685ef 0x173c362801b0da6)) (q (w 0x1ac30c86d70cc6 0x1bdc36342bd8032 0x1ac33182bd0d8a 0xa0c04086a6857b) (w 0x255c076829300be 0x1b1c362801b13c2 0x1db415c85f10196 0x198c15e840f0336)))) (q (q (q (w 0xa0e03584670032 0xb415cc38b0da1 0x1b4440687950d8e 0x1b1401286c90dae) (w 0x1ac14186190032 0x6c4ab42bd8cc6 0x95412b827d0526 0xda401d800d003a)) (q (w 0xdd4363848b06f6 0x15f446f83d115b2 0xcdc5478b610be2 0xa0c15e840f0336) (w 0x1ac23386630032 0x1cc40328b92803b 0x19454e419b8ec6 0xa0e00c801d03f2))) (q (q (w 0x9b4141816f0e59 0x6400e81f90336 0x5be363806b0c32 0x1b240a6809b1109) (w 0x5bc15b85f10da6 0x1ac00c801d0cc6 0x103c03a86d28137 0x64035801d0136)) (q (w 0x234445182628137 0x45c12c416f88ce 0x26da0cdc1f91756 0x66c420853b1366) (w 0x119c3318bab022e 0x640fc809b00d6 0x7412d827d0d92 0x8e43f8401d8032))))) (q (q (q (q (w 0x7600e86c68337 0x27604e80a102dd 0x26442a884271921 0x7ec1d38063110a) (w 0x18c04e86a680c7 0x2a436482b70be2 0x119c2c7801d0be2 0x198c035809b0032)) (q (w 0x26c035846705ee 0xc41f580da803b 0xc4303862712a2 0x64444f80ed0156) (w 0x40c061811103e2 0x44c00c806b003a 0x1c82018c01d00d6 0x253a031c70f005a))) (q (q (w 0xa5c14f83b3172a 0x319408185cf12ae 0x44416c819100c6 0x64035801d0cc6) (w 0x1c74136876280c7 0x1d400e81030c32 0x640358031081e 0xeac0a0409b80c6)) (q (w 0x3b402789ef109a 0x15f427183750196 0x4d45478b610802 0x96c13e809b066e) (w 0x119c00c866300c6 0xc4207801d0206 0x1ac00e811300d6 0xc041a8401d8daa)))) (q (q (q (w 0xdc3eb403180ca 0x5344428b7705d2 0x1ae207807480c7 0xe5203ac2b7027d) (w 0xd7a00ec6cb003a 0x23454380e70c62 0x26e2808c0e811b 0x20e204ec2951195)) (q (w 0xcc455c40a1864e 0x98411887d48153 0x7e42828c8a81b7 0x9e45fb80d6826b) (w 0x35e09a82c903f2 0x2d2c0c18be30c1d 0x2fe409a8c3d01ae 0x5b436240d783f2))) (q (q (w 0x1400e86cd0dae 0x73c02c8602826b 0x1424500894f0d22 0x29bc54084f70232) (w 0x2fc42183dd18b2 0x173c14e8431018e 0x4d400c801d0a8a 0x6c4df40598d9e)) (q (w 0x4d402c84310d8a 0x214446240598d9e 0x1b1c00e85ef04e2 0x10c402c80c50d8a) (w 0x2b0a02cc6cf026a 0x534013817f0232 0x8ac0638b9310fe 0x9c0b586d2804f))))))) (q (q (q (q (q (w 0x9e02c801d0032 0x1b5a09fc0bf04f1 0x74013816d8a72 0x13dc3478a1c804f) (w 0x30aa0b7c22b14de 0xb9c4df41918862 0x10c447286910322 0xc586849f053e)) (q (w 0xb34013816f07d6 0x742a280590592 0x72013c3950032 0xa0409f41f18a56) (w 0x31c0f8884b101e 0xb7209fc01900b2 0x2fc0a5860f0cda 0x6640cb811902fe))) (q (q (w 0x16400c80c7027e 0x1b340b680270b9e 0x30ba05fc01d000a 0x1a6c306863912b6) (w 0x16ec0c8859d0d22 0x38409440c78862 0x31c1408c9902fe 0x8cc0558260818f)) (q (w 0x31c24f800281c3 0x19b2063cbf9018a 0x5fc0a582dd0fae 0x66421885bd0362) (w 0x2f40ac413f832e 0x4fc0d7817f0296 0xfac06280c717f2 0x6400e85450b9e)))) (q (q (q (w 0xe5405f802700b2 0x16650e85b8804f 0x1a4c013c0270d9d 0x16ea05ec0050d9a) (w 0x227a05fc2ed10f2 0x16dc2178a5d037a 0x4a431c869b0a12 0x73c0bf81830022)) (q (w 0x2fc14e8297129e 0x2f400c85450b9e 0x169c1ba83b10b32 0x17b4233858f0bbe) (w 0x1b4a008c01d004e 0xa5c4a781cf1142 0xdd400883b1017e 0x16642d385250a6a))) (q (q (w 0x163c23385df0bc2 0x7401385ed0b9e 0x1092008c395017a 0x14d461481d709ce) (w 0x4ea05ec3b70bda 0x1c84025821b068a 0x17b42a280190e1e 0x193416d40c7803a)) (q (w 0x15142dc85090d22 0x4fe1bf89808277 0x1c2437f85111236 0x1c4a0acc5190afe) (w 0x194025871b0a22 0x5fc0c1811702b2 0xa4c140819d039e 0x16642bf85cf0276))))) (q (q (q (q (w 0x31c2ef85a706ea 0x119c48c85e10a6a 0x1b3430c85ed0b1e 0x44002801d0a8a) (w 0xc8a09dc019004e 0x6e43448385026e 0x297427c85670436 0x4de28c83b1085e)) (q (w 0x2284385828d0e39 0xa040ce81cf101e 0x127c09b85bb0526 0x149400c85cf0276) (w 0x177c2d383750b32 0x24642f08535018e 0x18642f6858f08ce 0x44002801d0d9a))) (q (q (w 0x20c42414011804e 0x297413e82510272 0x151450e85b7085e 0x252c36940c78762) (w 0x2fc149829d018e 0x1b5c1d882e304b6 0x160c2cc85a706ea 0x17842ef85250a6a)) (q (w 0x163c30c84671232 0x1b3400c801d0bda 0x258a05fc2c9059a 0x1424247869b0206) (w 0x15142dd85b9085e 0x4e412840c78762 0x1c7438d827d025e 0x4e409f413784b6)))) (q (q (q (w 0x4ee28c84f90516 0x4ec03585110eb1 0x86c2b382f502ea 0x96c0638293026e) (w 0x16642c1857f0032 0x14641d885e10a6a 0x24642ef85a706ea 0x1436684670b1e)) (q (w 0x1c72035c01d0bda 0x149400c894b0b5a 0x169c1ba85e10a6a 0x1b34233858f0bbe) (w 0x1ac00e85ed000a 0x2fc36686190dae 0x4601380050022 0x440d382170d99))) (q (w 0x4600e8027000a 0xdd4288813b0ce1 0x177c2bf85a70006 0x1c742f789670b6a) (w 0x9e2c7801d0032 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026874047126208553),(2,712789),(4,12215050373),(7,2147663877),(8,140201960316976),(9,11953940565911384170566),(12,17114497064),(13,100609676443681),(14,17114726612),(16,5172608729973948614063226927333508),(18,127008962437172),(19,2843658109480659839952750319060182403421569076),(21,56631627087879),(22,100613635973172),(24,55531042054185),(27,30239321489415),(28,7674638256168252833927),(30,574460400068223070638363279400),(32,9335137999664482885833),(33,123709488177236),(34,8892371100947820437639),(37,1013416031312281672),(38,1736757),(40,17593662578695),(41,508954591547760647),(42,26391030824967),(44,309521886191364380377527730220),(45,16980287575),(49,3800412125289031065641),(51,62128917241921),(52,79723788034088),(54,110510113611816),(55,79723788017704),(56,110510717607976),(57,4990062092083231730159888158613556),(58,1031430429889052724),(59,515043508537310128324603838505),(60,1040449723704287284),(61,8781695141206379520040),(62,12885942327),(67,572025879736623145),(70,3689596541311469797399),(72,4686035995257477693486),(73,7674566190327542120582),(74,752686888506613150203798364169),(75,139103322169428),(77,68727060865095),(78,38085258787812697031745580),(79,69520614221783755847368849),(80,508960090045882409),(81,125907033817128),(83,8117414167029421744180),(84,56630687752233),(86,139102516609076),(87,68725651152941),(88,1148557009375469783),(89,15032918049),(90,100067571884085),(91,2555893128923544553395338852343848),(92,1753300),(94,1148550411634614473),(107,4612194973018399105065),(108,423386198628032519),(109,38083524748825525051768854),(111,968374534258720808),(112,3691298835),(116,132506520821832),(119,1148557007630377012),(120,139102583701558),(123,8154307659574887465100),(124,139102516822212),(126,132506789158952),(130,8523364137141049639047),(133,9335178463332792803345),(138,123709353992393),(141,463926289976598566),(144,563017027187785773),(146,1135039063399112893),(149,95118829191208),(150,95118829854760),(151,633902377326437832633704947753),(152,90718635196456),(153,4888650045273899197649841059971124),(154,1148534461534216246),(156,125905692565556),(158,140754602909911),(160,1026915284114505769),(161,9408924972660920164535),(163,4612077863484497764393),(167,9445818456959444811921),(171,88859811125186252303917062),(173,100617059360808),(174,96218475716648),(175,127005338427432),(176,574473393032055553557132541984),(177,127005875298344),(178,127004801294376),(179,9445881507353623863456),(181,140203907670140),(182,1148550410560045108),(183,20771459304200979194578020210173132841),(184,1085480223091335304),(185,1035927981531652233),(186,101717039816745),(188,968380035038740532),(189,391853303446970375),(195,64986515060305552884154408),(196,128105520898088),(197,6789194543930004275240),(198,8560118009300832780328),(199,8560081975006121230376),(200,901258131664140883093967306796),(201,8560118009300832550952),(202,8560118009300698333224),(205,9076816018191838306356),(214,279807697290302658488111005712),(218,4169428084751191056391),(224,8744801627218558124072),(225,125906028175412),(226,563017030140862524),(227,9408924972110090608680),(228,31133455804254404632264708),(230,255046175609776619139333505028),(232,4612194980714175127593),(234,1148557008100319425),(235,9408924972110761762992),(237,9408807857626909409320),(238,70126146885093315647807548),(239,16040190086),(240,574474001996506921287833665669),(243,1783457341564592145),(246,14905478150204336472081),(248,140201960636516),(250,34155954870277360362905653),(254,869298094524735528),(257,309518863544760442427380400144),(258,9408924951217557602464),(259,106114751782952),(260,77078319199900433626169523),(261,132503634845736),(262,77078097879504493567467560),(263,1139543212245393585),(264,47831507533831),(265,106114751766568),(266,97318390079528),(268,9445602263833949700241),(270,8486502191234593251475),(271,106114751537192),(272,132504104607784),(274,9408924968811555643564),(275,563012081197359145),(276,38085332570285391571394596),(279,633902378211985201893505163304),(282,378330957544996868),(283,12282388532),(284,12550823988),(285,12013690932),(288,9408924972660920426711),(289,631419546256495281921452195974),(290,123151745458229),(291,40136872099845),(294,103916265431092),(295,1148541614467752086),(296,846777896962129972),(297,103366442500148),(298,101167016476724),(299,103366039732276),(300,103366442385460),(302,9408875429215654813830),(303,495452589698629687),(306,631419546256441231028872732712),(309,72846340790326953545629736),(311,4649088457317460451374),(313,101717106917416),(314,106115288719400),(315,26642653190),(317,3813533750223803018476287043141673),(318,105565532897321),(319,563003285440004155),(322,463926292795433014),(323,1044961022799651021),(324,563003285439995957),(327,77380587588826833404625089),(328,69827377741871),(337,309512817070758266782334631940),(338,4575080794195117850668),(339,347129557137452795062103727306195756982304),(340,69827377815639),(341,12953559214),(342,38387158331941710465400836),(343,65289853135177458309832745),(344,139100906020916),(345,30225543814817483055210500),(346,106115557072948),(347,12953559092),(348,1026889442101043241),(352,12684992564),(353,62127776178221),(354,16980090932),(355,2398315446753523138568),(363,4685981958108659130390),(367,563003286044188704),(368,77078319285472674971369664),(375,132506789388328),(376,6912925777),(382,38085775512841533916618798),(385,178676478173188),(386,1787975236386856964),(387,77078245480477026371338320),(390,8560320664683168636980),(391,1153054008711544977),(393,571993588077164205907767263272),(397,1153061707843379404),(399,1806011627612176428),(400,1026935627428962436),(406,8449577165794013757492),(409,4611947257445902303273),(410,309518862954320510283260698656),(412,869289846576922764),(413,1040457422299242536),(415,4706091024657542299558902381248552),(417,56630687899703),(425,5839142934),(427,77076954055200758015983670),(428,128108608659496),(430,12953509940),(433,1148550411231879369),(434,77078356093391329354506280),(435,574473397201542205999301558324),(438,77077544409622790312222760),(439,309501634506904309066553769988),(440,9408839394920943370390),(444,128108474212392),(449,16980385985),(455,572024229395505220),(456,132506789404712),(458,1753173),(459,609133602644441458771784630280),(464,69827377766465),(470,9445872508950462136513),(473,15100813328),(476,60480052453398),(479,1085491218207924264),(481,69825498636373),(483,1751947539684941842),(486,15101075580),(489,128108608430120),(490,70126147164364874680680500),(496,53332153016342),(498,106115287646248),(502,125905154768936),(503,572013783363952695),(505,62129319977047),(506,8523849799),(507,1040457421293019176),(511,1148550411231912081),(514,77380661380305079206863008),(515,30225543832836829366861830),(522,1139543211641413792),(525,16980295893),(526,8560329705974398378119),(527,1148550411634614491),(528,1153061708514517219),(532,4686035973815725793288),(533,8560320698773867495464),(538,14905541237437054328885),(540,39881687938962874232937166036769054800),(541,572025875844210733),(542,1040432681274720296),(543,1139529467410686153),(544,9408825884671951413449),(545,139104060399804),(547,2072663),(550,123708816752773),(551,7933005275835657166888),(557,8892344075504248758432),(562,567044850160771231534715207733),(565,9445881440274957803575),(570,15101305050),(575,8892362092100639424552),(578,1008912430208385040),(579,309515537891753686194819579908),(588,213861857525859),(590,53331213451329),(592,1040437629076815912),(593,9664208929),(596,4685981960860659458085),(600,4612140912229879193633),(601,12886081569),(605,8707894648066151055524),(609,463925193283657781),(610,4685909891718528172036),(614,139104395935937),(616,71636529436903901299277958),(617,9445818439364641030184),(618,74357719601440902301278263),(620,1026939476592099475),(622,77380329338894157630308392),(623,250090185171600730259454238756),(626,215423632351540509353345081362),(628,70126146939162904421793832),(629,69822882543158361513328680),(630,2069021205924277774537687931355140),(631,140754468692161),(632,9445602263833277530152),(633,69825901404230),(634,4868347817747552351949180765634600),(635,4612172460519162650677),(637,53332622778400),(638,9408879915220948369448),(645,563017030409134125),(650,38385424153325907069779974),(655,77077876478043212406513704),(665,1040449725718405270),(667,62129655570505),(670,9372026980363983839433),(671,34155844131270521667076105),(673,139103255052384),(676,77380661330763833635692744),(679,4575080794195117875246),(681,72846562326921515114274992),(682,77077507516135194125549768),(683,8523849809),(684,106115221454900),(685,636374026570292702559656329352),(686,14905541204447678767136),(687,140754468642868),(688,53332488675408),(689,77380661380308377943056577),(699,69827377897559),(700,140203706310878),(701,69822255308792517060386856),(722,30225359338372845508296710),(725,62127306489897),(728,97926681115942210632744964),(729,132503634845841),(736,118781573913544846685339688),(737,123709353959557),(738,454903698095988777),(739,9445872513899807907892),(741,968380035038765096),(744,139103322153046),(745,255033179288258360753170481156),(750,118761551634565),(752,140754603065566),(763,139105067008213),(769,213856219611140),(770,70126220757660545743331415),(771,216055242866692),(772,218254266122244),(773,436896996302069777),(774,213858904293420),(775,222652312633348),(776,62870636657580721998725254),(777,65289853135170858824146985),(780,140204712927447),(781,3285261),(782,1085494519158644776),(784,3252501),(785,132506520821961),(786,3350805),(788,3252503),(789,1810645),(791,3350817),(793,631424986090592553798444965929),(794,3252517),(797,27447959558),(799,3252519),(800,42374213577149086564658069266191884343),(801,76473413590753348012212412),(802,1148557009375445175),(803,216057927548972),(804,1787976336703905810),(805,217707194990636),(807,222105241501740),(808,2535556235751625540628640400818180),(809,123709488275657),(811,53331213451281),(812,3285297),(813,9408947495606255362220),(814,1148550411634352305),(818,69827176439840),(819,1765446242194079790),(820,846777893941313576),(821,9408924972111030304968),(825,562985691240636452),(826,869296994543566888),(827,3318085),(829,56631627276329),(831,222657547837493),(833,69218973125751846554542140),(838,631418941535313043726177321094),(839,562979093835259945),(841,140202833797244),(846,1031448024424554697),(847,252556090025577527100190015492),(848,1148550411634647265),(849,140202833862860),(850,8560320691626237272116),(852,1753212),(856,9076883578784056729640),(863,1035875747950420009),(864,77380661434350473288786113),(865,125906362728488),(877,117661972742198),(878,65289853135170858488602665),(879,139102651064516),(880,562985690569449504),(881,62128917241888),(882,563012082606768164),(883,1139543212379906212),(884,69827377897573),(886,633902378470248623924932419794),(887,139100905013300),(888,7969952775290217078844),(889,77077913344508114606137545),(890,118478493705750165850341382),(892,141304224686144),(893,69825498636320),(894,1139534415010627648),(924,108306794856489),(951,56631359103008),(952,1107986675685048372),(954,64383048090002044171821092),(957,53332153016328),(958,463922444504735766),(959,572013781216305193),(960,218258762801158),(961,463918595274473513),(962,990911775527551116),(963,51682885394454),(964,495452588758982663),(966,16949137695868661122944792735388860420),(967,69827377725500),(968,900782054391398432),(970,106115288719412),(971,77078097879507244292620460),(972,77077212179042539022336070),(973,77077544414123640489361580),(974,69823436044574059461533828),(975,69827377872990),(978,77380661380308377942892584),(979,8117535783455445032993),(980,103365100068916),(981,77380144857960215316136109),(982,135802304004148),(983,609133602644441523650286469254),(986,9445818456958974992544),(987,9445872508951536042172),(988,103366442246196),(990,15101255893),(991,123709823836373),(993,106115557081140),(994,222657547837524),(995,139102718173394),(997,118761551667401),(998,1040453574143418569),(999,100617327526020),(1001,9408979012556504358964),(1002,567488741313462316),(1003,27179786246),(1004,14698610901),(1005,14295203927),(1007,563012082606710829),(1011,3099287214106366590982),(1012,72845197092194933309243432),(1013,1085494519158644788),(1014,62126769537041),(1015,67625804152854),(1017,2140029502323630850052),(1018,76171182117838041390874820),(1021,32989040255012),(1023,69824827433011),(1027,14362787863),(1028,1139532766281162899),(1029,76473782543651419266187424),(1031,454892702644117542),(1033,69827377856604),(1034,56631157776406),(1037,508960090381426720),(1038,68725651234869),(1040,140204578291884),(1041,562985691106377760),(1043,563017031214440493),(1044,10133700616),(1045,4612140912229879193622),(1046,40136872591401),(1050,76171182117838041390915780),(1052,508960089106333737),(1055,1148557008704282817),(1060,26374217734),(1061,454896551404675113),(1062,101167016550452),(1065,40135865663495),(1067,30240126844950),(1068,7969952822020266737724),(1069,9408924972660919164967),(1073,4169459609948582846505),(1074,454903698095939622),(1076,8523260544995784310824),(1078,53332152991766),(1080,563017031214342189),(1081,40134791921671),(1082,62129320009815),(1083,131954817900625),(1085,609133602644441458771784704032),(1086,118761685950660),(1087,463901001746030614),(1091,4169459592355054501933),(1092,495452589698629654),(1094,9445872477611964604468),(1095,59927746158624),(1097,77077544414117043620905126),(1099,132506252222648),(1100,77077913376038259933241399),(1101,972895730301067411),(1103,109960826789897),(1106,56630687752199),(1107,9408884439714383716527),(1108,67627347927110),(1110,139652204838999),(1111,563017031214735420),(1113,563012082606833700),(1114,118761551593565),(1115,62127306473489),(1116,69825297309718),(1120,1040432681274720431),(1123,121504558719036),(1126,18610956671574681050394330355585925124),(1127,463918595878494230),(1128,1843421),(1129,9076843046387410083975),(1130,572025879736934494),(1132,1022420481855488052),(1133,125909182619849),(1134,8302034749398523125920),(1136,8892371099301170454694),(1137,8892371100950437871782),(1140,9408924951217289035828),(1141,508966136420106257),(1144,1031425481684066356),(1148,109959686529111),(1151,7583957039),(1156,999917878961684551),(1160,9445818439364976771217),(1161,69827377872983),(1162,1085494519158907076),(1163,69826572320815),(1166,571990691472113708),(1168,76776087812551869449257115),(1170,10804707336),(1173,62125158727697),(1174,454896551270432809),(1175,139101174472756),(1176,4612194980714644938793),(1177,508960090381426753),(1178,53332153016352),(1179,508960089106317320),(1180,562985691106353184),(1182,31131979875570177766735876),(1183,218257957208073),(1184,76171182081788895755149360),(1185,218256749289476),(1186,12885696545),(1187,106115490046004),(1191,567485442510143532),(1193,572018182081609760),(1194,1139542110049198132),(1195,508942496047636512),(1196,101167016558644),(1199,9445872508951535780027),(1200,69825498677321),(1203,9408924967162288283820),(1204,74357129233564152391712914),(1207,1153060609606721729),(1208,9335137994716411928752),(1210,563012082606932016),(1211,1157494381789184064),(1212,66498779337642041846841396),(1214,53332622778385),(1216,72846488364282292471103628),(1218,53331213074449),(1220,1148557008099082294),(1222,8265010607926125445172),(1223,12953329680),(1224,43985364631593),(1225,68725651243067),(1226,40134926139414),(1227,139102651064521),(1229,1153027620096835617),(1231,572025879736918076),(1233,567488741514788908),(1234,688378080897443154994013593618),(1236,1026889442101305392),(1239,68916889244808477935108256),(1240,120960709206217),(1243,1148555359906676951),(1244,9076798001593969074199),(1247,6510313504),(1250,1031445275377049733),(1252,6788964831207722025012),(1253,4685981958111276490793),(1254,378330957209452548),(1255,9076798001594171465878),(1259,1148557009375445207),(1260,8892344059559316553780),(1261,1148550411634589889),(1263,1148557009375371469),(1264,118209782145156),(1265,139100570148916),(1267,990911775527501957),(1268,56631426293792),(1269,68725651284027),(1272,2271810629665761341916591130017801),(1273,9408911456361325715622),(1274,53331213467665),(1275,53331213451296),(1276,56631426277449),(1278,69827377569800),(1279,69827377897580),(1282,1153061708514517214),(1283,255033179546539802133392408580),(1285,6913015889),(1286,16980385856),(1287,120960709206212),(1288,16979329088),(1290,563017030878896181),(1291,15101305045),(1292,1013428677710069956),(1293,119859250946199),(1294,4132561619849797025836),(1295,69827310649391),(1296,8523219974117707382825),(1298,9445872513900143747292),(1299,4612194980715181908021),(1302,70126220951342271513641092),(1303,69825498521632),(1305,508960090515644448),(1307,101166076035123),(1308,62129319985225),(1309,1085497268072390820),(1312,140204712829121),(1313,62127776063529),(1314,631419243840446817494164095028),(1315,77380661294714143680905388),(1316,13429792697190585901097),(1318,508963388110790697),(1322,9224480049372071608498),(1323,14497259724),(1324,14295834720),(1328,572025878663061559),(1329,69827377815649),(1334,999917328065290387),(1336,1139548160517644476),(1337,8707908163812835532964),(1338,2072790),(1340,572025879736934487),(1341,1080994217999245484),(1342,9335137996365948010660),(1344,562996687296536635),(1345,8117549289861649940625),(1348,1031448024491663561),(1350,138554573168781),(1352,3173159765939943784452),(1354,124807187726388),(1355,508967235931873297),(1356,1135039063399170237),(1359,101166076813364),(1360,138001327259700),(1371,30829748465705265861550086),(1373,563009333223759925),(1375,463918595274367017),(1384,88859848212345678522023942),(1388,123709689569481),(1389,1139542661952045109),(1392,563000534513369133),(1395,391858251249369095),(1396,72846562344937562689806512),(1400,125908511531209),(1401,139095066730549),(1402,140754602025055),(1406,51682885550113),(1410,138003474981060),(1413,9445881440274957778999),(1414,53330676514864),(1416,139103322169557),(1419,1026930679424852100),(1420,123709555384530),(1425,463926290647785513),(1426,56627600588807),(1431,5839044627),(1434,56631627620384),(1440,1085491219550249153),(1442,8117526774615044055237),(1445,47832447107091),(1447,51682885427238),(1450,1080917243191697440),(1452,1153060608063275196),(1458,124809335447748),(1460,30829305680793252013326340),(1461,463924642588205063),(1465,508967237542551600),(1470,495452587550908438),(1477,117661167575177),(1479,454892702644117512),(1480,3800484190580187258921),(1484,589329282504676333603024257111),(1490,55531914371117),(1491,30225285519868054475153412),(1493,40135395975204),(1495,126457260597415),(1497,4612194981816908029993),(1498,69827377856572),(1499,8154032899861215109193),(1502,31131979925116371476004908),(1503,68723436593188),(1505,69827176489057),(1506,378340305340129286),(1507,3689727155044968611844),(1511,43985364615209),(1512,3154452488),(1516,68726724976693),(1520,62129789599789),(1521,47832446869511),(1522,30829748429675369062522886),(1523,222109872169004),(1527,6913015855),(1535,12953329760),(1536,69827377684562),(1539,1148518522240155798),(1541,9408924972109151125670),(1543,7584186439),(1547,25841275027464),(1548,2398324451752210907140),(1549,631425591254415637752457429094),(1552,1153061709118423223),(1553,1148557008100139191),(1556,1153061709118578919),(1560,288262265613172780),(1561,1085497268072390852),(1566,222105711337516),(1569,1157565304919687264),(1572,391858251249393671),(1575,628947897750361596845895303334),(1578,1819489987679658030),(1580,563000534983155748),(1586,15100813376),(1587,118478530806414892184436742),(1588,1148518514588811287),(1590,77380661380311125580972207),(1591,138544975421525),(1595,62128917127173),(1596,1153060609002799278),(1599,1153060608197492910),(1603,508963389318815791),(1604,131407545245776),(1605,7584186416),(1607,40136536670225),(1610,97314363261008),(1611,9298240007367076315296),(1613,38083524775852071021019158),(1620,132506252427473),(1636,16980353237),(1644,508967235126427693),(1645,1736791),(1652,1040457422299799716),(1654,62127776047141),(1664,423386197420032007),(1670,125908712857797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16da035c22b0d1d 0x9a05fc5bb0366 0x74366896705c2 0x287427b40278b5e) (w 0xca41a640c78512 0x4de5408bbf02fa 0x1643c0856916d5 0x7bc0f281370c96)) (q (w 0x31c1224137853a 0x7bc0f2849f0a8a 0x64008801d026a 0x26fa063c01d02da) (w 0x1834348819105d6 0x1b3c09ac43113d6 0x151424f81e503de 0x31c0088019003a))) (q (q (w 0xa063c6cf06ae 0x1400c813b818a 0x1436680c70d9e 0x7c459186d2818f) (w 0x1b340b68019018e 0x1f5209fc005003a 0x2bc14481cb02de 0x19ec36941598862)) (q (w 0x10c405781e5026a 0x6400e85450022 0x1f544d1827e826b 0x4d421880af0396) (w 0x4fc36780110b9e 0x5ac00e40af818e 0x24541ba40c7815e 0xe642a941358b4e)))) (q (q (q (w 0x1164234847306ea 0xdd42898ae8827f 0xb842d38821026a 0x16bc3628143114e) (w 0x14d421884e1027e 0x7400881e3015e 0x4ec00280c70d9a 0x26fa09ac0050032)) (q (w 0x16da09dc43105d2 0x4fc27f80270b32 0x78c27087eb0266 0x10c40578535097e) (w 0x56409d86cd04b6 0x4406381350b9e 0x1400e85450032 0x173c09a81590006))) (q (q (w 0x4400e85450032 0x9e36780c7000a 0x1b5c01380b10039 0x23440a740af8d52) (w 0x742f686af0163 0x1ae2063c02708ce 0x151406381370162 0x440fb801d0bda)) (q (w 0x2bc00c802708ce 0x2be013801d06c6 0x1aac0a783ff08e9 0x70a058c4670bda) (w 0x2bc0588225046e 0x9c00e801103ee 0x7dc06340af8032 0x1b42058c0110032))))) (q (q (q (q (w 0xc400c40af815e 0xc41b180b08063 0x2be0578027003a 0x75c36880310d91) (w 0x904270801103c6 0x46057801d004e 0x6400880630da5 0x9c00e83630d92)) (q (w 0x119c00e85ed140a 0x1012008c395004e 0x1b3423385ed18ca 0x9c002801d0022) (w 0xb2419940118d96 0xcd45864019859a 0x47c26f40278212 0x18e3e583748063))) (q (q (w 0x1a1c24b888f063d 0x2be21b8a390a6e 0x1bfc38089330212 0xf5c38687070e16) (w 0x28ca058c5af0022 0x1b4c1d180c78c82 0x16842d781090daa 0x2ef2099c6cf0b1e)) (q (w 0x7d4166829b052a 0x8ac39787290e5a 0x4ce05886c70266 0x13d424a824d0b15) (w 0x13fc32189551472 0x14945b9854b03c6 0x13c4db842f0746 0x24cc5198459072e)))) (q (q (q (w 0x1bfc38083a30212 0x163c38687070e16 0x4cc00885a10792 0x16842d780c6809f) (w 0x250c0ab40c78746 0x30f4325860f0c7e 0xb342f2852517c2 0x15c02e81338592)) (q (w 0x163c1d180c7072e 0x4242d080110792 0xd24414837080bb 0x1844f840c7864a) (w 0x13c02e86d4826b 0x11e2027c6c90c02 0x13c22c80b310ee 0x283a027c6c70d9e))) (q (q (w 0x3209bc9f705fe 0x183a037c06900de 0x14944438c3d0176 0x28cc22c822b0bc2) (w 0x10bc09b413b8212 0xca424b8012826f 0x2f8461e86771472 0x4fe22c85e10a4a)) (q (w 0x14041c686770025 0x1494413854b187a 0x177c2f087630b32 0x1164362805d027e) (w 0x163c1eb83a31466 0x1b54084804f0022 0x4e36386cf0d92 0x13e185840d10f9)))))) (q (q (q (q (q (w 0x265c300813d06ea 0x206a009c0110026 0xf5c36486d3015e 0x1b542d781090022) (w 0xca4280853e80bb 0x1b4c36b80bb0a6e 0x163c1eb83a3072e 0x1b2408480110792)) (q (w 0x9cc4268a46815f 0x180436a80af046e 0x1e4202ec01300ba 0x2be36a810908b2) (w 0x17636386cf00ba 0x163c4e785dd13c1 0x11da09fc011081a 0x2cc185840d116a))) (q (q (w 0xdd409f84590d8e 0x1744cb8601027a 0x4e36780110026 0xe6c1cb80bb0269) (w 0x1fec0d48c3c80bb 0x2ec3078c5505da 0x1cc442980c1059a 0x80a09ec1090e1e)) (q (w 0x2efc5ec84a70cae 0x1c2c380894f016e 0x42441181cb1272 0x183c429872c816f) (w 0x30461e80bb0ca2 0x42409e8939016e 0x275c36785450b9e 0x275c36b40b78026)))) (q (q (q (w 0x2ebc0238408827b 0x1b241778160808f 0x50e0848b34827f 0xe5c11a80c7048d) (w 0xf242c783d701da 0x4fc368414f8022 0x4c36981090286 0x27ca05bc6cf016e)) (q (w 0x4fe21c82ab02b6 0x55e10982070f2d 0xd045d7803f09e9 0x11c01d84f4807f) (w 0x4a01dc03f0812 0x1b5a009c0110f7a 0x566009804783aa 0x54c3fd8ced0b49))) (q (q (w 0xe8c36982fd04de 0x58642b81cf0456 0x5ae17189890e1d 0x102419280e7069d) (w 0x441e4858f0196 0x173c0b0816d8746 0x1b14367801305c6 0x56636486d502b2)) (q (w 0x56420585f10a91 0x1b5a0acc0130022 0x1bc09f41619846 0x26144c786a705e6) (w 0x1a3406586cf0746 0x9d42c7821d02ae 0x1b5400981590b96 0x5642e5825d0d92))))) (q (q (q (q (w 0x1b5a09fc0130022 0x3be009813f01de 0x45c1f686e50da1 0x8ec3dc82550526) (w 0xfc01d87ae82b3 0x441e4858f02ae 0x4fc1f2815907ca 0x76c36a80ef0026)) (q (w 0x18a009c013027e 0x4401dc40d0882 0x4ca009c013007f 0x31dc1d1810910a6) (w 0x12fc2c786c50d8e 0x443e686c90b42 0x18e36780130daa 0x253c05d88af080d))) (q (q (w 0xb840f580570b32 0x4245868939072e 0x1c3c37f83a3053a 0xf242e7870d0e02) (w 0x163c00980110f9a 0x214c09d40ef80c6 0x1b1c099cc770212 0x6a402e413b8c02)) (q (w 0x42409fc6730396 0x4ec38f87671282 0x4ee00883c90b1e 0xb841598599115d) (w 0xa7408480c11272 0x1cbc39887130ce6 0x443e680ef0276 0x18e36780630026)))) (q (q (q (w 0xd3a077cd0d141d 0x303c32a8a33012a 0x152c0e986470726 0xe8c280897517b2) (w 0x4441f86d6812b 0x7fa0abc0130277 0x169432a80d1130a 0x15440e5826f0b82)) (q (w 0x179428285010a4a 0x8ac17185cf060e 0x3bc368416f8746 0x2542d380110c56) (w 0x163c0b7859910e2 0x1f34364815705c6 0x1b1436a80130022 0x2952031c6cf00c6))) (q (q (w 0x3bc2d3842d016a 0x55e00883c90b1e 0xfa424580090641 0x93c3e6844902ae) (w 0x4c00880630816 0xecc3f686d48013 0x1b1c36b829d0012 0x1222004c0630c32)) (q (w 0xc6c2228a1906ee 0xf2420580090be2 0x2600880630026 0x1024603833d0f9d) (w 0x18e0b1858f13c2 0x55e00880130792 0x29ec0cf82150c21 0x1abc04980f50c86))))))) (q (q (q (q (q (q (w 0xdd41de842d093a 0xbfc18c8023003e 0x4c1b287cd141e 0x55c00385a10216) (w 0x4466483c90012 0x42e36b86cf0d8e 0x3d432184d114f5 0xef435d842d0126)) (q (w 0x8c00f865706ea 0x1c50782ff0632 0x55c2d083651992 0x42c3a9872f0ece) (w 0x2400987cd0792 0x22bc36840078022 0xb8403185990676 0x4400983c9053a))) (q (q (w 0x1b5436380090b5e 0x18ac5074007800e 0x84c096818b003e 0x27cc2c3853b0f36) (w 0x1c13a84fd00c6 0x2400981630792 0x1bc436840078022 0xcec34986d5053a)) (q (w 0x93c4f0836d0d8e 0x4c00480070816 0x4dc49940078022 0x1b2436a80110013) (w 0x4c3e680b30d9e 0x291200fc6c70022 0x94c54a8165067a 0xadc31589790256)))) (q (q (q (w 0x441f283c90ab2 0x1ef400f80070026 0x2dc36340078022 0x27a009c0110076) (w 0x8844fa86a7131e 0x22407f401f864a 0xdd450d806388a6 0x7c20485df0b4e)) (q (w 0x441e482bb0d92 0x163c32d81a10bde 0x4c367803b000e 0x4fc17640138022) (w 0x1b1c3648109053a 0xf242c786d70d8a 0x1c0e389d70a8a 0x4c36780110f9a))) (q (q (w 0x2264a18856803f 0x2082049c13d000d 0x14d417085790d62 0xb041048256813f) (w 0x163c04f40b78256 0x2dc00381c713ae 0x7c00989d7038e 0x163c02e4013800e)) (q (w 0x1c2a280110792 0xa7449c82ed0396 0x7e04980b30d92 0x196c13a82bb05e9) (w 0x7c36382210bde 0x1b3c00980070b1e 0x278200fc0110076 0x8dc3b882550262))))) (q (q (q (q (w 0x163c009801f04e6 0x15541c882408027 0x1c00986530816 0x18ca003c0110792) (w 0x4e2c7887f1372 0x1d8439688630e39 0x2c42f285250026 0x441e4858f0b42)) (q (w 0x1804099401f800e 0x1c3c3b387310e42 0x4a00fc01f00bb 0x1d5438387510b42) (w 0x21fc4dc88388027 0x1c3c3b187670e62 0x163c009801f03aa 0x4e00380110792))) (q (q (w 0x7e14e810912ad 0x1c72049c70d0dfe 0x4bc3b0872d0266 0x1d42049c0070126) (w 0x18040498707025e 0x24e00985af000e 0x1e9c05d842f0545 0x89c43d8a4d0182)) (q (w 0x1c0438581b50746 0x1b2204fc3c90e1a 0x2c6003887f02da 0x1e9c05bc42f1039) (w 0xe8c43d8a430faa 0x163c2e780b10e5a 0x1ac17180110792 0x1a5452440b1800e)))) (q (q (q (w 0x3344a181cb140e 0x53443f80650306 0x30405887610e5e 0x4404f822b00d6) (w 0x24c36780070b1e 0x4e008803b0026 0xe8c37f810910f5 0x163c386870102d6)) (q (w 0x1e9c43d406b8792 0x33241e4858f0746 0x17436480070022 0x4ec00980110f9a) (w 0x17636786d50026 0x215c05d814b178d 0xc9425884090196 0x31dc41c8bcf10f6))) (q (q (w 0xf241eb858f0746 0x17436480070022 0x4c00887cd0d8a 0x21ea009c6cf0daa) (w 0x1b2402ec3a3128a 0x1c00883c90b1e 0x27e00981610127 0x2b6c0638739141d)) (q (w 0x308c38f810910f6 0xf242c787670e5e 0x4c04f80070022 0x2c603282c6813f) (w 0x308c38c81f90166 0x27c3a987290eaa 0xfe0098007007e 0x1e6c14981a301ed)))))) (q (q (q (q (q (w 0x126c4e2831d08ca 0x2dc327409f8792 0x2ec368860f138a 0x3045d981b5149a) (w 0xc9420489e10da6 0xf241d182271072 0x1a7a05bc58f0d92 0x1b4408f8865006a)) (q (w 0x20405d8339013e 0x10244f086a70182 0xc94081810714da 0xe8c032883910f6) (w 0x12fc12d83c90b1e 0xfc04980b70d92 0x1b5400380110026 0x4e36780110076))) (q (q (w 0x33460c403f827a 0x2c44ca803703de 0x21ea040c0c10212 0xf242c781090736) (w 0x24e36380070022 0x24c38080190e25 0x4bc369409f800e 0x276c2f780070d8a)) (q (w 0xec009803f013e 0x24c364403f8022 0x3cc15d80628127 0xdd410e80110342) (w 0x196c61089db0b4e 0x4c2c780930bde 0x1b3c008803b007e 0xfe05687208027)))) (q (q (q (w 0x42401bc037029d 0xfc031c00700ca 0x4c008827d00d6 0xfe364813d000e) (w 0x3b406380cb0f31 0x1f4c00d849510f6 0x1743b3871f0ec2 0x163c1f580651442)) (q (w 0x4f400380110792 0x1cbc153872c80d7 0x168432280790036 0xfc03587310e26) (w 0xfe0238013000e 0xfc206843f0dad 0x174386403f8022 0x17603186c6808f))) (q (q (w 0x441e4858f008e 0x2a842ef4047800e 0x1c4c0fc8b0d0526 0x180413e80470e5e) (w 0xfc2d780130b1e 0x264c3ea4047800e 0x283c21788ff1346 0xe8c49b822705fe)) (q (w 0x1c03280110b9e 0x1c032803680c7 0xfc03186d4806f 0xfe364804705c6) (w 0x16c406486250cf1 0x53c05580c70002 0x424000c87b132a 0xf241eb858f0dfe))))) (q (q (q (q (w 0xc24f80650022 0x11e02e800707d6 0xdc08380830d4d 0x4e428989810d8a) (w 0xc023865b056a 0x4c003858f07d6 0x201bc6c9007e 0xf241eb858f0036)) (q (w 0xc24f80650022 0xcb4363800707d6 0x8dc00383eb0006 0x4c008803b006e) (w 0x1b3c008803b0d92 0x43de80108003 0x1b3c0598b548003 0x423384590d8e))) (q (q (w 0x4e4ef86d6800f 0x42348375000e 0x1b0437640078022 0xf244ef84510bd6) (w 0xdd400880070dae 0x1b3a003c00108d2 0x116436380b309f6 0x25201bc00108ce)) (q (w 0xb8c07786d10fbe 0x1c01b86d50c56 0x1b3c00084690022 0xbea01dc00108ce) (w 0x2940ef85650312 0x119c367403f8072 0xfc0b840478002 0x17bc110898f010a)))) (q (q (q (w 0x11c4be86a7076a 0xdd422c80370076 0x1b1a01dc00108d2 0xfe0008345015e) (w 0x564353862b1505 0x1b545198103020e 0x4234837508b2 0xdc1f28011000e)) (q (w 0x31b43e140078076 0x10bc50784f106fa 0x40c23c84770732 0x1c11085ef11d2) (w 0x4234837508b2 0xec01b83e50022 0x1e00084670d9e 0xde0088a410dad))) (q (q (w 0x18ac077809b0da1 0x4401b86d51072 0xfc003800108d2 0x11a40098374806f) (w 0x1b42009c0110002 0x10bc0778013090e 0x265406084770176 0x423484590022)) (q (w 0x1da009c007006e 0x214229803913ce 0x251435383b50446 0xa01cc3750206) (w 0x11dc009842f01de 0xfac01b897d0072 0x423484590022 0x119c3678007068a)))))))) (q (q (q (q (q (q (q (w 0x13c36440078002 0x423483750022 0x1e36c8001800e 0x17542a881cb0359) (w 0xca4454401385a6 0x1a01bcbc30a62 0x24b450e4039859e 0xc241c7403b8d1e)) (q (w 0x24b434c811d0cee 0x8b414c8a49177e 0xa1c1ba403f8b36 0x132a023c5670afe) (w 0xd6425b404f90e6 0x2894287804680bb 0x81c13a82f4808f 0x1ae4e2800c80c7))) (q (q (w 0x1e12023c5a3008d 0xa8432540798016 0x24e4a180838532 0x78204ac035069d) (w 0x20743ea409b866e 0x2960a48c16813f 0x2be0c681730329 0xcfa058c0b51241)) (q (w 0x16540b18c4f033e 0xf8205bc49b06b2 0x8ac64d40c781aa 0x1c427540c981aa) (w 0x33627e823f04ea 0x135a02ec49b00b9 0x3ce24d816306b2 0x31e2028c10700a1)))) (q (q (q (w 0x18e15f845500c6 0x2d9207ac4490de5 0x302c26b8585168a 0x3f42c8853502c6) (w 0x146c28e808a81ef 0x3f616182a48117 0xcec0118b051015 0x17c40b340238202)) (q (w 0x12dc10985228217 0x117c46a412d832a 0x4ce10f86a6825f 0x1d7a023c0471449) (w 0x1aa09bc7330c46 0xcf41fd80ef1012 0xd6424d815f09b6 0x115463f86d30b26))) (q (q (w 0xa3c3ae406b8dae 0x105c1a2806b0e36 0xf243e3406b868a 0x24dc075881a81df) (w 0xbfc21780ef0ece 0x3be1e4887d07c6 0x1c5c3a585f712dd 0xf8c22a87548273)) (q (w 0x1ac09c83c901de 0x4c3d38a3280d7 0x1d843b286570746 0x3be1e483e705fe) (w 0x3fc07d810f0115 0x12dc2df858b016a 0x3bc2c983590936 0x96c15f8455138a))))) (q (q (q (q (w 0x1b3c1e485fb0bfe 0xbfc45b80128117 0x11543d383e71466 0x1d6c3af874f0746) (w 0x45c1e485fb0116 0x3ba009c6cd0ff6 0x3fa045c765118e 0xf7c18b8a8d1532)) (q (w 0x126c05884b9096e 0x2c61e4859306b2 0x96c058808b0ea1 0x105c2d787fb022e) (w 0xb545d3408b868a 0x2c63af82d30876 0x22e3fd80150116 0x1a0c05ac7d91a19))) (q (q (w 0x1ac3fd81170116 0x4c03580b10026 0x1d52009c7fb002a 0xf8c3b3876b176e) (w 0x31243f783c110b2 0x9840e78b69006a 0xfac57980d5082e 0x541a2849f0026)) (q (w 0x1ae11580bb0ff6 0x4c3af84c50e9d 0x4e03587fb002a 0x24fc304809504c1) (w 0xe8c16a864b1286 0x1b64045c22b05a6 0x2ec3fd80150daa 0xf9c58b8100812b)))) (q (q (q (w 0x48c04a40238046 0x8a04ac0130ff6 0x150c15f84550792 0x1d444cf8bff0eaa) (w 0x2543a987190eae 0x4e1a2806b0026 0x3041d182c30115 0x16c2011c6d50176)) (q (w 0x8c36c406b806a 0x2f9404440238d9e 0x8c00940898c96 0x214c0444013809a) (w 0x1fec0d481cb0592 0x222011c0c105da 0xa6c14a8853059a 0x8e08480c10046))) (q (q (w 0x4c01182cf0ead 0x149c5f08a068027 0x5416a83a305a6 0x1b5411580bb0ff6) (w 0xe8c16980fc8047 0x8c36a82d5025e 0xb3c3b440238db2 0x214c3078c5503ea)) (q (w 0xb3408480c10176 0x6c425440238046 0x1fec00a80bb140e 0x9dc32540158456) (w 0x149c169878905aa 0x22c0d58cd88117 0x149c16a82d3002a 0x4c01187530eae)))))) (q (q (q (q (q (w 0x1d8c13a857a8027 0x2bcc22e870f0e42 0x12641e38574802b 0x175a011c1270c62) (w 0x167c045c52d08be 0x2561d189171862 0x1e9a058c6070ccd 0x3ee36b80ef88aa)) (q (w 0x1d1c38280b70e89 0x3ec02640b78e2e 0x12aa05bc345016e 0xcc07680b70a06) (w 0x540588057069e 0x15b42b880c110e2 0x65c67680bb0496 0x561d180950332))) (q (q (w 0xb0c14089171861 0x4c36a83a3002a 0xce22f8a32802b 0x11641cb40958212) (w 0x25436a40b192fa 0x5636c8015012b 0x2de1978057069d 0x245c618859f1785)) (q (w 0x1b541d1852717c2 0x4c00a86d9012a 0xb4c19940138d9e 0xcc1d180ee802b) (w 0x1b5c57986cd009a 0x1b64009883907ea 0xca441c40958daa 0x4e36a8013012a)))) (q (q (q (w 0xbfc4168387179d 0x31439b8455141e 0x4c36740958a86 0x183c03581808027) (w 0x16ec32782490cee 0xfc44fa406b903a 0x31c36240ef930a 0x31e00980010d9a)) (q (w 0x224a07dc0010d99 0x27cc26780fd8576 0x9942c3823d03fa 0x1a9c0b184fd04ea) (w 0x19c07786d30d8e 0x4519845901f6 0x3be06383450026 0x7f4071804901f9))) (q (q (w 0x58c2c3823d047e 0x1a9c27e82750942 0x42408386c70da6 0x4c00080c701de) (w 0x424090809e8093 0x36443987ef08de 0x2ec0e78b6909ca 0x8ac06a82610182)) (q (w 0x12602486d4813f 0x4c00080a10d99 0x1943bd40498092 0x12602486d48143) (w 0x8ac40e8ae10fa9 0x1b341f986d4818f 0x4e02480130002 0x35442988490de9))))) (q (q (q (q (w 0xe741a740498456 0x215c0e784e501b3 0x38e06a80bb01d6 0x16aa009c0130d9d) (w 0x2c4436b40ef864e 0x3cc64484b481f7 0x3ce2ca849b06b2 0x13207ec3830e2d)) (q (w 0x1ef436640ff8ba2 0x4c09cc04d021f 0xdbc0a585148277 0x30405d80e510ae) (w 0x3ee07d804c827b 0x99a09fc6fd0e7d 0x3f43a5414982b6 0x314588874081fb))) (q (q (w 0x3f4588813e829f 0x1de03c807682af 0x1b5a03cc5910419 0x23e436c415995e6) (w 0x1220adc13b068a 0xc9c06c404981c6 0x36449f868481b3 0x142808abb0866)) (q (w 0x57e18185b081c7 0x4ec0ad87db0039 0x2a5c14d809c82c3 0x1e4362409d8fda) (w 0x22dc17f80f282cf 0x3ce356871b074e 0xf2c3cd821509d1 0x229c5c5800b0042)))) (q (q (q (w 0xcec1ac83f70486 0x59a005c1630936 0x12436240218092 0x1bfc04e86aa82cf) (w 0x1ae404e871c82d7 0x2f640f688ea82db 0x14c28087df0c1e 0x1a9a029c6ad01e6)) (q (w 0x5ac0b68053013a 0x1262e780210092 0x2c36380e30da1 0x8402481670da6) (w 0x11b41a280c10176 0x56c00e83eb0026 0x1da005c1610276 0x2a009c085089a))) (q (q (w 0x2222005c13b01de 0x57a00ec32b0a52 0x30443a802181ce 0x4ec1958005003a) (w 0x2922005c6d50016 0x5ec0a3863b0d36 0x1262308290803b 0x14e524867f0d31)) (q (w 0x74032806b1862 0x1242cd80bb0182 0x1ae23088b88093 0x1942148049090e) (w 0x2c2024c0bb0182 0x1ac203bc107074a 0x115415f8c7916b2 0x1b5c2fa86cd0b26))))))) (q (q (q (q (q (q (w 0x13403e800b0da6 0x29d43a540858d8a 0x1e00386cc813b 0x161c0824085810a) (w 0x9ac0c68187083a 0x58c1c8822104ea 0x2a441a640b18d8e 0xbfc4fb40e381da)) (q (w 0x2c4367810901f2 0x2c36b86d30792 0x3ec366804d010a 0x43a340858d9a) (w 0x117c4be40e78eca 0x1dac000874a81e7 0x2160ac808481f3 0x19dc05d830901c5))) (q (q (w 0x51419288e281f7 0x45c17f8181105a 0x19428786e71866 0x1a9c15f8910820b) (w 0xa042a7413b8bea 0x4ec38d884b171e 0xb54032808101e6 0x6ac3f940f38d8a)) (q (w 0x52c05d80c10502 0x21942e2884b171e 0x5d4079874f0e0e 0x3ce04280650016) (w 0x4ee2fa84ef0999 0x3043c641478e36 0x47c05d886500ca 0x1b1c22a84148297)))) (q (q (q (w 0x4140a3814b0206 0x3ea0a3c25b0016 0x4242ae80c10296 0x96c03283d7028e) (w 0x4140798095009a 0x1b3436980850016 0xeb204ac6d701fe 0x1514040872312ee)) (q (w 0x4240a34081868a 0x1d7c04087110296 0x2c00081050eae 0x25402680f901ce) (w 0x53a040c6cd010a 0x3e4040809d0002 0x13b2040c159012a 0x5145cc40858ae6))) (q (q (w 0x11642bf858310ca 0x2762cd8664812b 0x1fec06080bb0045 0x8e21d822b0b36) (w 0x3ac01a8557069d 0x30442b82d30112 0xb5421d809d01ca 0x2ed2073c0810d9e)) (q (w 0x1b12079c2a10a0e 0x2c436640e781ce 0x39c36783a10da6 0x272058c0810016) (w 0x2efc618409d827a 0x10a408f85c501cf 0x27436240f980ca 0x27636780b10102))))) (q (q (q (q (w 0xe846188289007d 0xfe0328bd10852 0x2f6408b84ff1475 0x3e4618874f177e) (w 0x1d440328bd10852 0x1b3a07cc545007e 0x1514040825b007e 0xfe058809d0016)) (q (w 0x17e404ecbff0f69 0x2c6026846d0d8e 0x1b34005803f059e 0xefc36340fb8d8a) (w 0x3ec01f800b01ff 0x1e3c21787be820b 0x1b3406286cb053a 0x41601f8081020a))) (q (q (w 0xfc00580b10d99 0x2e3c174814a807f 0xfc50a82cb143a 0x10a45e880fb04b6) (w 0x2c2a2810500ca 0x1aa01fc0810b36 0x1ae01f86c501aa 0x1b3c369845d0af5)) (q (w 0x21a41c886048163 0x3ee12d871d0e32 0xfc07d82750161 0x1ac07f806b0016) (w 0x7407c406b8016 0x1402440b18a8a 0x20403580b108da 0x1260058545007e)))) (q (q (q (w 0x482035c3a10d9d 0x1e3c33f8be70ffe 0x1ac236859b053a 0xfe040803f0092) (w 0x12639180010e2d 0x1a030c06100ed 0x43ab4077807e 0x27c36740b18e86)) (q (w 0x17bc13287a50d8a 0x1b4c36386d90722 0xfc040800b068a 0x24d204fc07707d6) (w 0x27c03b86cf0212 0x3e601f86d8813f 0x14d42c6842109a9 0x3ec11786c481f7))) (q (q (w 0x3e42c685350bda 0x2c04f86d30722 0x19ac368409f80ee 0x1dc05086ce81f3) (w 0x25461440a1813e 0x1b1c33589db0da2 0x1b6429a85ed0d8a 0xd1400e80a10da6)) (q (w 0xfc040800b0a8a 0x25603b809f07d6 0x21608f80851259 0x1b4c04280f90db1) (w 0xa7400e80c10176 0xfac04f8065012a 0xd14040803f00ee 0x11a00ec00b0a8a)))))) (q (q (q (q (q (w 0x1fea01fc2ef1992 0xb4c5038123174a 0xb5424b80c10176 0x13401f86d10456) (w 0x1b5c36385f50442 0x18a01fc01d0016 0x13436b86c50bea 0x1c01f86c70016)) (q (w 0xb541158bbc807f 0xfa023c2d30876 0x18e367801d14c6 0x31404e83bf0e05) (w 0x11b436685f9008e 0xfc00e800b00c6 0xc2201fc0070d8e 0x2f9c07181cd0cee))) (q (q (w 0x31458681350596 0xb4408480bb0182 0xac2d84047859e 0x19dc307893f065e) (w 0xa5462a80638c96 0x2ec06080c5008e 0x254a023c2d10212 0x55456884c90692)) (q (w 0x15e02b88490c7a 0x15c402b81c901d9 0xa6c58681a90496 0x2ec06082cf008e) (w 0x16c2023c2d10212 0x19dc3078057865e 0x2f9c09a81cd00ef 0x2061768a1f0596)))) (q (q (q (w 0x183c19784f30b61 0x2160758be70cee 0x2ec06080c50102 0x18e031864e8103) (w 0x20414a82e7143e 0x11c05d80c1018a 0x18f41948ad0808f 0xcbc02740819092)) (q (w 0x6a412585710102 0x13e14d82cf05da 0x1b3436b80970165 0xfc0628047009e) (w 0x11e0058545003a 0x21416882cb00c5 0x13e05d80c1018a 0x1b3405987bf0d95))) (q (q (w 0x10bc062804f1272 0xfc023829d0f1e 0x1c3a01fc007003a 0x27e43be404781e2) (w 0x27e2027c0d50986 0x18e3be88cf0ade 0x34c010884918cd 0xcac060804f00c6)) (q (w 0xfe00e803f000a 0x24f4327886500ed 0x2ec06080c500ca 0x1b5c0ab86ce809f) (w 0x15a01bc037018a 0x1a4434c86030cee 0xdc14c892d1492 0x3142a2804f045a))))) (q (q (q (q (w 0x19405280bb0182 0x2c944248666806f 0x1dfc01b81990232 0x2eaa01bc065014a) (w 0xb2c027811903de 0x1c03280a5006e 0x2e01f801d0016 0x2c19582f11321)) (q (w 0x9a2005c01d007e 0x165c00ec0dd047e 0x72c0e7880e806f 0x13e07e8742807f) (w 0x1b2a02bc00b0d91 0x1b3402b80c5132e 0x16c09f4057888e 0x13e2a1804f000a))) (q (q (w 0x8a02bc0570dad 0x17ec17c8293133e 0x173c23685af0a8a 0x14438b86b3043e) (w 0x215c01480ed0206 0x2bc44d4402381a2 0x34402881ff0046 0xb4c21d86470caa)) (q (w 0x2384366402385aa 0x19242ba84950da6 0x215c0a280230daa 0x2ec044864b01a2) (w 0xb54169843b0456 0x31406086c90b36 0x314365800b00ae 0x14cc22783128047)))) (q (q (q (w 0x1b4c36686c5081a 0x8c365800b0d92 0x2bf437d4023818a 0x8c028c45d07ea) (w 0x8e02b83a100ae 0x18e39380010e65 0x31a03bc023000d 0x2f8c68080ed08de)) (q (w 0x2ec42b81cf16d2 0x20611580d50182 0x1b6436380cd0d89 0x1b4c04086c9010b) (w 0x2c02b802300ee 0x22600887408103 0xb2405d80671199 0x42449c829d0182))) (q (q (w 0x19c07b86d4812b 0x1b2436986d90d8a 0x2544a7881d085e 0x42458689390396) (w 0x140448081053a 0x15c005802300ee 0x1de1bc8a728047 0x1c02b8a630045)) (q (w 0x25623788148103 0x25e37180e50771 0x27601183f30101 0x27e36486230da1) (w 0x27c24b8a0b0ac1 0x2243b780e5012a 0x27436a800514c6 0x8c040800b00ae))))))))) (q (q (q (q (q (q (q (q (w 0x20602186cc8047 0x8c00586c90d9e 0x334383409d818a 0x1d4439487190eae) (w 0x1ccc28f8700813f 0x1b62050c72d0e26 0x2963638bff0216 0x336389804b0e01)) (q (w 0x1b1c068c04b0d89 0x244a06ec6cf01a7 0x2372071c2ad0baa 0x13ac1f4845906c2) (w 0x1b1413a84490af6 0x1b1c2088bff0da6 0x1b3c07188f90d96 0x8c04e80c1018a))) (q (q (w 0x1f1431b40e380ae 0x21c406487fb024e 0xbf40638ae70ad6 0x35442b81cf16d2) (w 0x21436940f18456 0x38c078809f0142 0x2ec06080c50a8a 0x2c02b8023013a)) (q (w 0x1b3c22d86c8810b 0x116401480ed0206 0x1b2c156885717ca 0x35421d82d305aa) (w 0x43204fc0c1018a 0x18bc03f82010132 0x1a1c345861b0cb2 0xfe409083890866)))) (q (q (q (w 0x2b9c01a80ed0ad6 0x2da4014802f018e 0x35404f8857039e 0x21436a80dd0456) (w 0x2c06280c10176 0xa604e802300ae 0x31431d868b0865 0x215c0a98151018e)) (q (w 0x1e4380402f81aa 0x1b3c05287130e66 0xbc2a280050112 0x310c26940798552) (w 0x1c643ab870717fe 0xbc03c86d501a6 0x2c04e80290552 0x1c0a014c02300ae))) (q (q (w 0x1c52017c7050ca6 0xbc02587170ca6 0x1e6089810a805f 0x10d203fc04b0e22) (w 0x21614e878f0cfe 0xfa436882ff144d 0x22420884491512 0x21436786c9000a)) (q (w 0x112454486d0810b 0x19fc2858be68133 0xa743c7859b0da2 0xa743c7842f1512) (w 0x1b2400286cb013b 0x2f436a409f80d6 0x1b3c36486d30db2 0x8c0148085013e))))) (q (q (q (q (w 0x3d204fc00b00ae 0x1b5408a86d90d46 0x1404486c90143 0x21404f82a90d9e) (w 0x2c02b80290046 0x2c04086c88053 0x8c36780c50052 0xa600886d88047)) (q (w 0x20601f80f301cd 0xfc0734085823e 0x1b4201fc6d1023e 0x1b54311803f01e6) (w 0x13fc25d409f80d6 0x2efc5ec842f022e 0x117c3cf40a5903a 0xc440528c310a5e))) (q (q (w 0x21c43a186e90e8a 0x2bc401f40bd8b36 0x166c04f8871017a 0x24c425403f80d6) (w 0xb5436880c11056 0xb5400a406b8c46 0x8c026803f002b 0x2c364813900ae)) (q (w 0x47c3098080807f 0x1c24025871a809b 0x13404e86d50c46 0x262025c41108da) (w 0x1044025804d855e 0x15cc6004015802a 0x5466d403b8076 0xb44029803a802b)))) (q (q (q (w 0x166c14e878f142a 0xfc00a86c88077 0x5600580570046 0x1cdc31180850e9d) (w 0x1ac06287530076 0x31402887530e6e 0xfc00a86c90aee 0x5601180570016)) (q (w 0x304182403b800e 0x47c0e888b30106 0x15b4438403f9262 0x1fc363404b8d1e) (w 0xa8400280890192 0x22420886130dba 0x188c36a4051800a 0x1404480510da2))) (q (q (w 0x8c00a803b0d92 0x132028c00b00ae 0x1404480230822 0x14402b80150076) (w 0xc2026c00b0d92 0x9c3a74051853a 0x42419a4027853a 0x9c31187531282)) (q (w 0x16bc00582e300a2 0x13401d802300ae 0x79a013c6c707ae 0x3040c282110c12) (w 0x1b3c353805f020e 0xa4c01385ef061e 0x2ec5df86d90062 0x540118057023e)))))) (q (q (q (q (q (w 0x1b541eb804d0076 0x1b5431186d10016 0xc600888ac804f 0xc400580270d91) (w 0x253a013c0150076 0x3ac0528183039e 0x255c00f874f0622 0x12c14e81f90032)) (q (w 0x13401883d7007e 0x8c013803b002a 0x1e1a00cc00b00ae 0x92c62c80e508de) (w 0x2542a385bc803f 0x174c37180e5012e 0x1b8c00f811d0096 0x2ec07580a50da6))) (q (q (w 0x7c08b8ce90622 0xfc36786d10dc6 0xc4013800b07ae 0x8c01d8015009a) (w 0xd4436401f80ae 0x6040f4893d156e 0x92407280eb030a 0xa6437180c10176)) (q (w 0x1b3c00f804b0192 0x5402680270032 0x1b2402b80230076 0xb3c362400b8016) (w 0xfd42ab834a802b 0x7e22386d68033 0x1b32011c0150d8d 0x17fc2af40278fb6)))) (q (q (q (w 0x2c1628a708063 0x694005819a806b 0x1fac358847f1a1a 0xee00585930936) (w 0x1044271883506cd 0xfe005849b0622 0xcac07680170041 0x3200bc0650f06)) (q (w 0x234c0064021953e 0xdf454c812d0f72 0xd6402e833b0856 0xf941f685930936) (w 0x15fc01a404b8016 0xfb428782ef14fa 0xf9405640358016 0x1462368030809b))) (q (q (w 0x43de800b0061 0x1b5c01a82e30063 0x134005805080a7 0xd4508800b0002) (w 0x1b0a01ac0530dae 0xd420d404d8016 0x2bc436440358dae 0x14e13e80ac80a3)) (q (w 0x15e005825b05c6 0xb8c016800b00a5 0x14e00586d7006a 0x17d44978cc90b99) (w 0x1b1a02fc00b0a1e 0x14e36b805f00a6 0x1b7c17f89370da9 0x14436b805300ca))))) (q (q (q (q (w 0x110c6864053806a 0x2c28782c50dbe 0x15c508405f8dae 0xd602980350dae) (w 0xc41c1800b1319 0x17c36b8053006a 0xac44af4027804e 0x236425b40318016)) (q (w 0x104456c8366806b 0x2c18883790d3a 0x17409284b880a7 0xfb401385af06b2) (w 0x19ac36c40578016 0x1d24578872e80bf 0x1ca203fc0e900d7 0x27fa040c59b0116))) (q (q (w 0x9c040807709fe 0x1c03f800b07da 0x2bc0ae802080ef 0xf9411086a5031a) (w 0xfb412d82ef00fa 0x8625f86d50016 0x1c7403ec3e50ab1 0xfb401d82cf00ff)) (q (w 0x1c7a01dc00b0042 0xec3b082cf0096 0x8601080270b5e 0xee167807d0e2d) (w 0x1c00583ed0042 0x195c5e289848043 0xb3c16981ad0016 0xe8c48b8527016e)))) (q (q (q (w 0x1fe005807e8103 0xb3c03f804b0d8d 0xfb42d783d70102 0x1b3c0058545004e) (w 0x841f6803b00ee 0x424004403b8016 0x12e005807c8013 0x10bc20b80b507d1)) (q (w 0x12c02489330012 0xd14010803b0162 0x2600583ed00ee 0x982010c0e90da9) (w 0x8840c68145146e 0xf9406a83ed05de 0xf141a9403b8016 0x3c5f189cd0093))) (q (q (w 0x2c06a810901da 0x1dc02586c680ef 0x2c00483ed07ae 0x1ef439340098d9e) (w 0x206087800880fb 0x20e07480530e5d 0x21636c86a10da5 0x22e04182cf0686)) (q (w 0x11610580450349 0x34022823904ad 0x13fc5da82930f52 0x1c7402e833b0c3a) (w 0x2c1f6802707de 0x17b4235871c808b 0x22c02287230d42 0x20436a80830076))))))) (q (q (q (q (q (q (w 0xb3c003403b8012 0x1ef40258716808b 0x20600583ed008a 0x126c02e8057192d) (w 0x2c1f680270b5e 0x323c22483b30da6 0x14c364834301aa 0x1c4a041c0810a8a)) (q (w 0x14a412f408b8096 0xf9435640938656 0x5940c7803d00de 0xf5445b81a10376) (w 0xdf43d482ff0a46 0xd6402e80570856 0xfb401385af0936 0x1fa01ec00b0a8a))) (q (q (w 0x20c045803d0126 0x2401d80530102 0x1ca2004c00b07da 0x124304403b80fa) (w 0x844370864b01aa 0x35416682c9001e 0x1b52029c027007b 0x15e01380e901ae)) (q (w 0x1d5c2c6853500e5 0xb3c042800b09c2 0x2afc02981090d7e 0x11406b86d500ae) (w 0x1b32029c009004e 0x2c048405180a2 0x17603289fc80af 0x1c0048051004e)))) (q (q (q (w 0x9c02e802080a3 0xfe01f86c88043 0x14400485770041 0x2bd45a74021804e) (w 0x17bc396814d16fa 0x188c09b87130cd6 0x3541f5849f0daa 0x1b541f5805e80df)) (q (w 0x1bc55f86d3068a 0x8402880530012 0x2a341c0810080bf 0xc4427184b50fea) (w 0x1be24d80270b5e 0x1b1c4c782b70d92 0x2430580a90da6 0x14c02f854500a2))) (q (q (w 0x2c3f340738016 0x5344528b4b00fb 0x1c7403c875080ff 0x121203cc72d0eca) (w 0xadc08b806f1256 0x1514394871919d2 0x1fc03c803f0016 0x151401385af07ae)) (q (w 0x84028805300e6 0x17c077800900be 0x1b14004c00900a2 0x1d0c09787468043) (w 0x9401388db15e2 0x4bc01d403f8016 0x94013803f0e5a 0x2bc4366403b8016))))) (q (q (q (q (w 0x3a4035803b00c6 0x188431489a48077 0xb2c076864b0156 0x19400d86e105a2) (w 0x9c1eb86c70016 0x2c01d804d06ba 0xee0048021000e 0xec07480670da9)) (q (w 0x1b4c53c86d4807f 0x1cbc46d875280a3 0xa4c14b827a80a7 0x14402981f912ae) (w 0x6c370803f01d2 0x840268237004a 0x2c013803b0012 0x2c010835d0d8e))) (q (q (w 0x6c00b86d28013 0xd7436340178016 0x9400b80278016 0xec004849f07ae) (w 0x260058021009a 0x2c0ee830d1025 0x861678740802f 0x272a012c0090d95)) (q (w 0x70401a403b88be 0x2c1f68195036e 0x140088020806b 0x1c0c1e187108043) (w 0x2402280110042 0x1be43db40218d8a 0x942178c6f0dde 0x247201fc00b0042)))) (q (q (q (w 0x166c0e28045817e 0x2c01f80250dae 0x14601086c6807f 0x2c2fa892f1335) (w 0x17d42e385990cca 0xfc2878051041e 0xf9412c403f8016 0xa6004802880a3)) (q (w 0x28a01fc6c5007e 0x1143c740538016 0x31bc00586d70b36 0x2400886d9004a) (w 0x1bbc02886c6808b 0x1b22028c00b07da 0x44019805f8a7a 0xf6c5e740338012))) (q (q (w 0xcc238853d0d92 0x2400880b90da6 0x1b4a019c6d50076 0x2e401d86c90a7a) (w 0x24008804500a2 0x1b544b08021007e 0xfc02280510066 0x4436c80250042)) (q (w 0xd433a40218012 0x9440368239032a 0xde41f682b700ea 0x1b12019c00b07ca) (w 0x2c12c40218042 0xee0058254806b 0x1e5201fc00b04a5 0x2c12b40458016)))))) (q (q (q (q (q (w 0x18e005823680a3 0x4a2033c00b0471 0x2c497406b8016 0x1ce005888c80df) (w 0x251a03ac00b1099 0x2c4e640798016 0xe005800280ff 0x23c2040c00b12b1)) (q (w 0x2c4e440838016 0x22e0058c68810b 0x1eb2048c00b13b1 0x2c3dc40938016) (w 0x25e00589e2812b 0xd7204cc00b1239 0x2c056409d8016 0x28e00582b6813f))) (q (q (w 0xf92052c00b07d9 0x2c01640a98016 0x2ae0058130805b 0x9ca00dc00b0035) (w 0x2c09540ad8016 0x2d60058178815f 0x13c205bc00b0cd1 0x2c26e40bb8016)) (q (w 0x30600580de817b 0x232053c00b014d 0x84367400b8016 0x1cc0ec81a4811b) (w 0x17cc018804112e2 0x10600480b88063 0x14c36340398072 0x283436b40538072)))) (q (q (q (w 0x1c8413e803080e7 0x2ffc2494031879a 0x17e402b80b9885e 0xb54363840f076e) (w 0x2340108031000e 0xc602983eb0072 0xe601c80730119 0xe402e80310d91)) (q (w 0x1041f5800700a6 0xfa018c6c50daa 0x2c16b40398146 0xb3c039400b829a) (w 0x31942464053811a 0x17f438a8017085e 0xcc2d785cf0012 0x1514293879f08b2))) (q (q (w 0xb3c046840f0062 0x26052837900a6 0xb3c00480330e39 0x15c34084328013) (w 0x844ff85050c1a 0x5e01882d505a6 0x1b2432787890fad 0x149c16989ff0a0a)) (q (w 0xb3c029801705aa 0x2636980090062 0x13fc02989ff0061 0x2424d8359096e) (w 0x2c3694009814a 0x17c0188009093e 0x2e01885450b9e 0x2c004805d00a5))))) (q (q (q (q (w 0x2636280290082 0xb4004400b809a 0x1f5c1728054802f 0x192c31a806b0c9e) (w 0x166c24f80590186 0x9416882cb0dc2 0x8600580090036 0x840fc80550fad)) (q (w 0x192c327863500d6 0x1b8416582d10186 0x24012801b093e 0x2e00b80290016) (w 0x1b1a00bc0050049 0x20c05a400b8016 0x18c366800b008a 0x26c2004c0170012))) (q (q (w 0x28bc3c786c9085e 0x2b401f8293005a 0x2400d80630006 0x5e05b800c8017) (w 0xea005c00b0d95 0x2c01140218156 0x74006400b8d9a 0x18c05680c10042)) (q (w 0x2c367401d8b2e 0x1c5c001801c8017 0x24011800b0e32 0x8605f80988017) (w 0x1b42012c59b0f1e 0xb7c01640298012 0x8c005845f0036 0x1fa2005c6c70d9e)))) (q (q (q (w 0x17d405d40318152 0xc2019c06f0442 0x1b5a018c06d02ba 0x1b2c00580a9013e) (w 0x10bc04286d48083 0x69436889b10062 0x3401f8067015e 0x28c04a804b0156)) (q (w 0x64a018c0090152 0x1a404785fb0ab6 0x184353898f0432 0x81c0ae80310d92) (w 0x2ac03381a5001a 0x25401f8093015e 0x2a42e7804b0146 0x32018c3c90b5e))) (q (q (w 0x30405480ab006e 0x10401886ca801b 0x2400186cf0016 0x282c0d640318d9e) (w 0x149464a8192806f 0xfe1e9807b02ca 0x166c21880210389 0xb4c08380368043)) (q (w 0x1b5429389e9190e 0x1b4417184970066 0xea409940338012 0x2a40b2803f0326) (w 0x4ec36a801707a6 0x1c405180330da6 0x8436b80a9012e 0x1a9a00bc0310016)))))))) (q (q (q (q (q (q (w 0x28c180865703fa 0x2405486d10d92 0x5e0058031002e 0x28c362800d0069) (w 0x274362400d8152 0x2c00b800c8043 0x24001400b8d9e 0x2e366800b0d9e)) (q (w 0x2a00bc3a10d8d 0x1436580318fb6 0x5e00b80338016 0x2a01ac0750281) (w 0x5c010803114c2 0xfac04e86da8043 0x2c010803314c2 0x1ba4014400b802e))) (q (q (w 0x2e00586ce802f 0x25a2010c0cf0091 0xc600483c909b2 0xce167802d0d89) (w 0x6201bc0430015 0xfe36480198602 0x28b2015c02b0fad 0xcdc3ce889b0b0a)) (q (w 0x10620784e70136 0x193c020802b0da5 0x1b1400d82cb05a2 0x166c285800b006e) (w 0x2c08786ca8057 0xa4015803f006f 0x1cc015c033059e 0x2e401240418016)))) (q (q (q (w 0x103c23686c70bf2 0xac020800b076e 0xdc01f8028804b 0x1bfa012c0250082) (w 0xd140174037803a 0x360068036805f 0xbfc23e89091059 0x3b4065887d07c6)) (q (w 0xf2420587b50206 0x1b1c2fc86cb00ca 0x2c01780cd001a 0x225a006c0250056) (w 0xac363402f8152 0xbe017800a806f 0xfe005834501a1 0xdc01f80190199))) (q (q (w 0xa4005800d0082 0x3636680250056 0x6603180ad0879 0x4a006c00d0da9) (w 0xb3c02340138222 0x96006802d07d6 0x8c00c82a90da5 0x66012800d05c6)) (q (w 0xfac236804f0dad 0xae0178022804b 0x2f2016c2a90019 0x1b1c36985f90b2a) (w 0x64015800b005a 0x340058019004a 0xae00f800c8033 0xb40108ab700f9))))) (q (q (q (q (w 0xb2c0068211000a 0x166c285801b05a2 0xb8c01182cf0052 0x2a010c0190056) (w 0x96010800d004a 0x29c02881bf0281 0x4044d785890057 0x2ffc22480a31682)) (q (w 0x8c005800908da 0x230415580788047 0xb436386d3008a 0x402011c02300c6) (w 0x1b2a015c0090056 0x1401080250046 0xea006c019001a 0x1b5200cc009006a))) (q (q (w 0x7400a400d801a 0x1b34019800d010e 0x32005c00b00e6 0x2e005800d802e) (w 0x2a00ac411135d 0xf8a005c00d003e 0x44c0158589002a 0x3600480a30892)) (q (w 0x1b62003c00b000d 0x45452b40158016 0x28436740178822 0x1b2443a800b0286) (w 0x1404486c50686 0x1600580070052 0x164405680630291 0x18c00a8081003b)))) (q (q (q (w 0x202002c005015a 0x7600e80ad00c6 0xfe40a283251815 0x35444c8459169e) (w 0x86024807e803f 0x441eb807714b1 0x8e00a80070d8a 0x11645a7885b07f1)) (q (w 0x9606a83911132 0x214c010c00f0041 0x15ac1a9402b81aa 0x1b5401582e7115e) (w 0x1b2400480d50da2 0x16c36980250dae 0x54002801107ae 0x8e36280070046))) (q (q (w 0x10f4005801d0ec9 0x8c0568063000a 0x28c05d40058d8e 0x5400282210bde) (w 0x1dd4042401d8daa 0xe40258589022e 0x16c36b80290152 0x740448005000e)) (q (w 0x11ac3ac40058016 0x4200ec0090e12 0x1600a800507ae 0x2c0a68bef01b5) (w 0x162400c4023800a 0xc084803c8033 0x53460d8009000a 0x2cbc0708325028a)))))) (q (q (q (q (w 0x424108800f00fe 0x24002800301aa 0x1b4408d8022801f 0x5345858b7d0982) (w 0x35427380238da6 0x9600480050006 0x17bc012801f0045 0x16c06a800f0d8e)) (q (w 0x1b1400480050006 0x3e36a86cf002a 0x32c0318145180d 0x33c084821100fa) (w 0x7e00480050006 0x4241088021002a 0x3c00280090006 0x1b3c007809d0d8e))) (q (q (w 0x22436480170d92 0x2cc4ca400f8016 0x3c0008005100e 0x7c0764017802a) (w 0x1400d800f00ca 0x5e00b80150d9e 0x40c32e80a30409 0x201c55f89950da6)) (q (w 0x1400086c70d8a 0x5400780010d9a 0x1b5400b8027002e 0x16cc44f81828003) (w 0x5a40d287ab03c6 0x16a422c8b99028a 0x30a42f083750afe 0x17b40318535083e)))) (w 0x17800a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033303124),(1,125350835830825),(2,40),(3,86),(4,229),(5,127),(6,123709353893929),(7,7516880968),(8,2089172),(9,557139516642217205882437115945),(10,254),(11,77077913371531360295379031),(12,116010825842729),(14,77380661330741835617460297),(20,100),(24,74357129233564152593186998),(45,16980287575),(68,14228111444),(69,140200013987863),(72,1085491218207924384),(78,1581239),(88,123153758814294),(108,62128246038536),(109,38083524748825525051768854),(276,38085332570285391571394596),(318,105565532897321),(322,463926292795433014),(348,1026889442101043241),(511,1148550411231912081),(527,1148550411634614491),(593,9664208929),(601,12886081569),(689,77380661380308377943056577),(737,123709353959557),(882,563012082606768164),(1005,14295203927),(1027,14362787863),(1170,10804707336),(1291,15101305045),(1420,123709555384530),(1480,3800484190580187258921),(1605,7584186416),(1620,132506252427473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0xeec009c01306e9 0x14251844907fe 0xd1403280d501da 0x6e00386c5000a) (w 0x102c233858f0061 0x3c00d8088803f 0x6e0058001002a 0x96c36982850da1)) (q (w 0xd1400380170012 0x400d8015001e 0x1b145c886d2802f 0x6e2f6801d000a) (w 0x158c2598a170025 0x1420f8ca90bda 0x7c032880701da 0x1b34002801b068a))) (q (q (w 0x540448345003e 0x4e0058001001e 0x1b1c048808b1249 0x4c00a800500ca) (w 0x1b54000800f002e 0x3e2808c8a8003 0x1b5c00482b90009 0x224000800700b6)) (q (w 0xc05840138016 0xe00580050012 0x2c00187db0111 0x5e00986c68013) (w 0x1b92007c00f0001 0x7a406d81770452 0x354009800f03e6 0xc00580050002)))) (q (q (w 0xe36280090052 0xc004c09d002d 0x170c00c8b188007 0x14389827d0822) (w 0xc0448013001a 0x1a001c0050016 0x4001806501b2 0x61eb8009000a)) (w 0x80110029 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h38 h39 h44 h52 h58 h59 h60 h64 h76 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u103 := (R u39 Z1958 39)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1204,Z2218,(R Z3316 u124 124)⟩,⟨(R u78 Z284 78),(R u31 (R u21 Z1449 21) 31),Z2468,Z3742⟩,⟨(R u78 (R Z723 u74 74) 78),Z1726,Z2764,Z4053⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u121 Z2940 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),Z1226,(R u101 Z2311 101),Z3415⟩,⟨Z401,Z1518,Z2547,Z3854⟩,⟨Z899,(R Z1761 u97 97),(R Z2802 u117 117),Z4077⟩,⟨(R u85 Z1062 85),(R u39 Z2020 39),(R u121 Z3132 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1280 121),(R u78 Z2362 78),Z3503⟩,⟨(R u12 (R u10 Z473 10) 12),(R u78 Z1543 78),Z2606,(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z932 u81 81),(R (R Z1814 u97 97) u103 103),(R (R Z2856 u103 103) u117 117),Z4123⟩,⟨(R u85 Z1109 85),Z2064,Z3192,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u39 Z2399 39),Z3602⟩,⟨(R (R Z559 u76 76) u79 79),(R u31 (R Z1579 u15 15) 31),Z2674,Z4022⟩,⟨Z970,Z1857,Z2908,Z4150⟩,⟨(R Z1180 u95 95),(R Z2164 u122 122),(R Z3261 u95 95),(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1214,Z2222,Z3321⟩,⟨(R u78 Z293 78),(R u85 Z1481 85),Z2482,Z3747⟩,⟨(R u12 Z796 12),(R (R Z1737 u33 33) u38 38),(R (R Z2776 u38 38) u53 53),Z4057⟩,⟨Z1035,(R u39 (R u37 Z1960 37) 39),(R u121 Z2944 121),Z1035⟩⟩,⟨⟨(R u1 Z91 1),Z1235,(R u101 Z2320 101),Z3425⟩,⟨Z405,Z1527,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3900⟩,⟨(R Z908 u17 17),(R u39 Z1771 39),(R u39 Z2812 39),Z4105⟩,⟨(R u21 Z1077 21),Z2031,(R u121 Z3144 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u10 Z1305 10),(R u78 Z2368 78),Z3519⟩,⟨(R (R u10 Z484 10) u14 14),(R u31 Z1554 31),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3969 u15 15) u79 79)⟩,⟨Z943,Z1825,Z2875,Z4129⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),(R Z3207 u122 122),(R u21 Z1130 21)⟩⟩,⟨⟨Z173,(R Z1390 u95 95),Z2420,Z3609⟩,⟨(R u12 Z570 12),(R u31 Z1614 31),Z2680,Z4027⟩,⟨Z980,Z1866,(R u57 Z2923 57),Z4164⟩,⟨Z1189,(R (R Z2169 u74 74) u122 122),Z3293,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1218,Z2260,Z3326⟩,⟨(R (R (R Z350 u69 69) u79 79) u103 103),(R Z1496 u95 95),Z2486,Z3810⟩,⟨(R u78 Z818 78),Z1752,Z2791,Z4064⟩,⟨Z1039,(R u39 (R u37 Z1971 37) 39),(R u121 Z3038 121),Z1039⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),Z2341,Z3488⟩,⟨(R u65 Z443 65),Z1533,Z2583,Z3907⟩,⟨Z923,(R u39 Z1782 39),(R u39 Z2823 39),Z4112⟩,⟨(R u21 Z1083 21),Z2051,Z3166,(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1336 u122 122),Z2372,Z3525⟩,⟨(R u12 Z520 12),(R u31 Z1562 31),Z2627,(R (R Z3973 u15 15) u79 79)⟩,⟨Z954,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4134⟩,⟨(R u21 Z1142 21),(R u121 Z2106 121),(R u31 Z3226 31),(R u21 Z1142 21)⟩⟩,⟨⟨Z183,Z1421,Z2450,Z3632⟩,⟨(R u78 Z651 78),Z1651,Z2689,Z4038⟩,⟨(R Z985 u81 81),Z1870,(R u57 Z2927 57),(R Z985 u81 81)⟩,⟨Z1194,Z2188,Z3300,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1222,(R (R Z2275 u76 76) u124 124),Z3352⟩,⟨(R Z376 u136 136),Z1507,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3816⟩,⟨Z894,Z1756,Z2795,Z4070⟩,⟨(R u21 Z1046 21),Z2011,Z3105,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1268 121),Z2356,Z3496⟩,⟨(R Z455 u74 74),Z1539,(R Z2591 u122 122),Z3911⟩,⟨Z927,Z1800,Z2841,Z4116⟩,⟨(R u85 Z1105 85),Z2055,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1105 85)⟩⟩,⟨⟨Z151,(R (R Z1340 u74 74) u122 122),Z2382,Z3548⟩,⟨Z532,(R u31 Z1575 31),Z2643,(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z962 u17 17),Z1852,Z2889,Z4141⟩,⟨(R u85 Z1159 85),(R u10 Z2124 10),Z3245,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z1443 u76 76) u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u78 (R Z719 u74 74) 78),(R Z1656 u95 95),(R Z2697 u124 124),Z4043⟩,⟨Z992,(R u101 Z1934 101),(R u121 Z2936 121),Z992⟩,⟨Z1200,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3310,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1205,Z2219,Z3317⟩,⟨(R u78 Z287 78),(R u21 Z1456 21),Z2473,Z3743⟩,⟨Z777,Z1728,Z2766,Z4054⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u121 Z2941 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),Z1228,(R u101 Z2313 101),Z3417⟩,⟨Z402,(R Z1521 u14 14),Z2548,Z3866⟩,⟨Z901,(R Z1762 u97 97),(R Z2803 u117 117),Z4078⟩,⟨(R u85 Z1066 85),Z2028,(R u121 Z3137 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1282 u81 81),(R u78 Z2365 78),Z3505⟩,⟨(R u12 (R u10 Z474 10) 12),Z1544,Z2610,(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z934 u81 81),(R (R Z1817 u97 97) u103 103),(R (R Z2858 u103 103) u117 117),Z4124⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),Z3193,(R u85 Z1111 85)⟩⟩,⟨⟨Z160,Z1375,Z2409,Z3603⟩,⟨(R (R Z560 u76 76) u79 79),Z1606,Z2676,Z4024⟩,⟨Z971,Z1858,Z2909,Z4152⟩,⟨Z1182,(R (R Z2166 u74 74) u122 122),(R Z3262 u95 95),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1215,Z2250,Z3322⟩,⟨(R Z296 u69 69),(R u85 Z1482 85),Z2483,Z3749⟩,⟨Z797,Z1749,(R (R Z2777 u38 38) u53 53),Z4058⟩,⟨Z1036,(R u39 (R u37 Z1961 37) 39),(R (R u121 Z2945 121) u122 122),Z1036⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1239 57),(R u101 Z2322 101),Z3427⟩,⟨(R u10 (R u1 Z408 1) 10),(R u78 Z1529 78),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3902⟩,⟨Z920,Z1773,Z2813,Z4106⟩,⟨(R u21 Z1078 21),Z2048,(R u121 Z3150 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2369,Z3521⟩,⟨Z512,(R u31 Z1557 31),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3970 u15 15) u79 79)⟩,⟨Z944,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4131⟩,⟨(R u31 (R u21 Z1131 21) 31),(R u121 Z2096 121),(R Z3209 u122 122),(R u31 (R u21 Z1131 21) 31)⟩⟩,⟨⟨Z174,Z1391,(R (R Z2434 u79 79) u103 103),Z3610⟩,⟨(R u12 (R u10 Z576 10) 12),Z1620,Z2683,Z4030⟩,⟨Z981,Z1867,(R u57 Z2924 57),Z4167⟩,⟨Z1191,Z2170,Z3294,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1219,(R Z2270 u124 124),Z3327⟩,⟨(R (R (R Z352 u69 69) u79 79) u103 103),Z1500,Z2487,Z3811⟩,⟨(R u78 Z819 78),Z1753,Z2792,Z4067⟩,⟨Z1040,(R u39 (R u37 Z1972 37) 39),(R u121 Z3039 121),Z1040⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),(R (R (R Z2351 u14 14) u38 38) u45 45),Z3489⟩,⟨(R u65 Z447 65),(R u78 Z1536 78),Z2586,Z3908⟩,⟨Z924,Z1785,(R Z2828 u53 53),Z4113⟩,⟨(R u21 Z1085 21),Z2052,Z3168,(R u21 Z1085 21)⟩⟩,⟨⟨Z148,(R (R Z1337 u74 74) u122 122),(R u78 Z2373 78),Z3545⟩,⟨(R u12 Z521 12),(R u31 Z1566 31),Z2639,(R (R Z3974 u15 15) u79 79)⟩,⟨Z956,Z1845,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4137⟩,⟨(R u31 (R u21 Z1144 21) 31),(R u121 Z2109 121),(R u31 Z3227 31),(R u31 (R u21 Z1144 21) 31)⟩⟩,⟨⟨Z186,Z1422,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1653 u95 95),Z2692,Z4039⟩,⟨(R Z988 u81 81),(R u101 Z1891 101),(R u57 Z2928 57),(R Z988 u81 81)⟩,⟨Z1195,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3304,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1223,(R u101 Z2304 101),Z3376⟩,⟨(R Z379 u136 136),Z1511,(R u121 Z2516 121),Z3817⟩,⟨Z896,Z1757,Z2796,Z4071⟩,⟨(R u21 Z1050 21),(R u39 Z2016 39),(R u57 Z3106 57),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),Z2358,Z3498⟩,⟨(R u12 (R u10 Z462 10) 12),(R u78 Z1540 78),(R Z2592 u122 122),Z3914⟩,⟨Z928,Z1801,Z2850,Z4117⟩,⟨(R u85 Z1106 85),Z2057,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1106 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1341,(R u39 Z2387 39),Z3553⟩,⟨(R Z538 u15 15),(R u31 (R Z1576 u15 15) 31),Z2644,Z4017⟩,⟨Z967,Z1853,Z2902,Z4144⟩,⟨(R u85 Z1167 85),(R u10 Z2135 10),Z3258,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z1444 u76 76) u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u78 (R Z720 u74 74) 78),(R Z1657 u95 95),(R Z2698 u124 124),Z4046⟩,⟨Z995,(R u101 Z1936 101),(R u121 Z2937 121),Z995⟩,⟨Z1201,Z2201,(R Z3311 u124 124),Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1206,Z2220,Z3318⟩,⟨(R u78 Z288 78),(R u31 (R u21 Z1458 21) 31),Z2478,Z3745⟩,⟨(R u12 Z794 12),(R (R Z1734 u33 33) u38 38),Z2768,Z4055⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1957,(R u121 Z2942 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),Z1230,(R u101 Z2316 101),Z3420⟩,⟨Z403,(R Z1524 u14 14),Z2551,Z3868⟩,⟨(R Z904 u17 17),Z1765,Z2806,Z4103⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2029,(R u121 Z3138 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2366,Z3506⟩,⟨(R u12 (R u10 Z475 10) 12),(R u78 Z1545 78),Z2613,(R (R Z3965 u15 15) u79 79)⟩,⟨Z936,Z1818,Z2859,Z4125⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R Z3205 u122 122),(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z161 12),(R Z1388 u95 95),Z2411,Z3606⟩,⟨(R u12 (R u10 Z566 10) 12),(R u31 Z1608 31),Z2677,Z4025⟩,⟨Z972,Z1859,Z2910,Z4153⟩,⟨Z1187,(R (R Z2167 u74 74) u122 122),(R Z3263 u95 95),Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1216,Z2251,Z3323⟩,⟨(R (R Z321 u5 5) u15 15),(R u85 Z1490 85),Z2484,Z3756⟩,⟨(R (R Z801 u14 14) u15 15),Z1750,(R (R Z2778 u38 38) u53 53),Z4061⟩,⟨Z1037,(R u39 (R u37 Z1969 37) 39),(R u121 Z3036 121),Z1037⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1242 57),Z2325,Z3428⟩,⟨(R u10 (R u1 Z414 1) 10),Z1530,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3903⟩,⟨Z921,Z1774,(R u39 Z2814 39),Z4107⟩,⟨(R u21 Z1080 21),Z2049,(R Z3155 u117 117),(R u21 Z1080 21)⟩⟩,⟨⟨Z139,Z1315,(R u78 Z2370 78),Z3522⟩,⟨(R u12 Z515 12),(R u31 Z1558 31),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3971 u15 15) u79 79)⟩,⟨Z945,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4132⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),(R Z3210 u122 122),(R u21 Z1133 21)⟩⟩,⟨⟨Z177,(R Z1392 u95 95),Z2435,Z3611⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2685,Z4033⟩,⟨Z982,Z1868,(R u57 Z2925 57),Z982⟩,⟨Z1192,Z2181,Z3298,Z1192⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1220,(R (R Z2273 u76 76) u124 124),Z3328⟩,⟨Z370,Z1501,Z2488,Z3813⟩,⟨Z823,Z1754,Z2793,Z4068⟩,⟨Z1041,(R u39 (R u37 Z1974 37) 39),(R u121 Z3040 121),Z1041⟩⟩,⟨⟨(R u1 Z104 1),(R Z1256 u17 17),(R (R (R Z2353 u14 14) u38 38) u45 45),Z3491⟩,⟨(R u65 Z449 65),Z1537,(R Z2588 u122 122),Z3909⟩,⟨Z925,(R Z1789 u33 33),Z2837,Z4114⟩,⟨(R u85 Z1103 85),Z2053,Z3178,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1338 u74 74) u122 122),(R u78 Z2374 78),Z3546⟩,⟨(R u12 Z522 12),(R u31 Z1571 31),Z2641,(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z957 u17 17),Z1846,Z2887,Z4139⟩,⟨(R u85 Z1156 85),(R Z2112 u97 97),(R u31 Z3231 31),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z189 u76 76),Z1425,(R (R Z2457 u44 44) u176 176),Z3637⟩,⟨(R u78 Z700 78),(R Z1654 u95 95),(R Z2694 u124 124),Z4040⟩,⟨Z989,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z989⟩,⟨Z1197,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3305,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1224,(R u101 Z2307 101),Z3382⟩,⟨Z395,Z1513,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3818⟩,⟨Z897,Z1758,Z2797,Z4072⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u39 Z2017 39),(R u57 Z3112 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),(R u78 Z2359 78),Z3500⟩,⟨(R u12 (R u10 Z463 10) 12),Z1541,(R Z2593 u122 122),Z3916⟩,⟨Z929,Z1811,(R (R Z2853 u103 103) u117 117),Z4120⟩,⟨(R u85 Z1107 85),(R Z2058 u103 103),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z156 12),(R u31 Z1352 31),Z2388,Z3598⟩,⟨Z554,(R u31 (R Z1577 u15 15) 31),Z2645,Z4018⟩,⟨Z968,Z1854,Z2906,Z4146⟩,⟨(R u85 Z1168 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3259 u95 95),(R u85 Z1168 85)⟩⟩,⟨⟨Z247,(R (R Z1445 u76 76) u124 124),Z2465,Z3697⟩,⟨(R u78 Z721 78),Z1658,(R Z2699 u124 124),Z4049⟩,⟨Z1001,(R u101 Z1937 101),(R u121 Z2938 121),Z1001⟩,⟨Z1202,Z2211,(R Z3312 u124 124),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1213,Z2221,Z3319⟩,⟨(R u78 Z291 78),(R u31 (R u21 Z1462 21) 31),Z2479,Z3746⟩,⟨(R u12 Z795 12),(R (R Z1735 u33 33) u38 38),Z2771,Z4056⟩,⟨Z1029,(R u39 (R u37 Z1959 37) 39),(R u121 Z2943 121),Z1029⟩⟩,⟨⟨(R u1 Z90 1),Z1231,(R u101 Z2317 101),Z3424⟩,⟨Z404,(R Z1525 u14 14),Z2560,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z906 u17 17),(R u39 Z1770 39),Z2811,Z4104⟩,⟨Z1076,Z2030,(R u121 Z3143 121),Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R u10 Z1296 10),Z2367,Z3517⟩,⟨(R u10 Z479 10),(R u78 Z1546 78),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3966 u15 15) u79 79)⟩,⟨Z941,Z1819,Z2863,Z4126⟩,⟨Z1128,(R (R Z2086 u33 33) u45 45),(R Z3206 u122 122),Z1128⟩⟩,⟨⟨Z164,(R Z1389 u95 95),Z2414,Z3608⟩,⟨(R u12 (R u10 Z567 10) 12),(R u31 Z1609 31),Z2679,Z4026⟩,⟨Z979,Z1865,Z2911,Z4163⟩,⟨Z1188,(R (R Z2168 u74 74) u122 122),Z3292,Z1188⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1217,Z2254,Z3325⟩,⟨Z332,(R u85 Z1493 85),Z2485,Z3765⟩,⟨(R u78 Z817 78),Z1751,Z2790,Z4063⟩,⟨Z1038,(R u39 (R u37 Z1970 37) 39),(R u121 Z3037 121),Z1038⟩⟩,⟨⟨(R u1 Z100 1),(R u57 Z1245 57),Z2329,Z3475⟩,⟨(R u10 (R u1 Z415 1) 10),(R u78 Z1532 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3906⟩,⟨Z922,Z1775,Z2815,Z4110⟩,⟨(R u21 Z1081 21),Z2050,Z3158,(R u21 Z1081 21)⟩⟩,⟨⟨Z141,Z1325,(R u78 Z2371 78),Z3524⟩,⟨(R u12 Z516 12),(R u31 Z1560 31),Z2626,(R (R Z3972 u15 15) u79 79)⟩,⟨Z946,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z4133⟩,⟨(R u31 (R u21 Z1140 21) 31),(R u121 Z2102 121),Z3211,(R u31 (R u21 Z1140 21) 31)⟩⟩,⟨⟨Z179,(R Z1393 u95 95),Z2439,Z3613⟩,⟨(R u78 Z650 78),Z1649,Z2686,Z4035⟩,⟨(R Z983 u81 81),Z1869,(R u57 Z2926 57),(R Z983 u81 81)⟩,⟨Z1193,Z2185,Z3299,Z1193⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1221,(R (R Z2274 u76 76) u124 124),Z3351⟩,⟨(R Z375 u136 136),Z1504,(R u57 Z2490 57),Z3814⟩,⟨Z883,Z1755,Z2794,Z4069⟩,⟨(R u21 Z1044 21),(R (R u39 Z1983 39) u167 167),(R u121 Z3041 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R Z113 u131 131),(R u121 Z1265 121),(R (R (R Z2354 u14 14) u38 38) u45 45),Z3495⟩,⟨(R u65 Z450 65),(R u78 Z1538 78),(R Z2589 u122 122),Z3910⟩,⟨Z926,Z1799,Z2839,Z4115⟩,⟨(R u85 Z1104 85),Z2054,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1339 u74 74) u122 122),(R u78 Z2375 78),Z3547⟩,⟨Z528,(R u31 (R Z1574 u15 15) 31),Z2642,(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z959 u17 17),Z1849,Z2888,Z4140⟩,⟨(R u85 Z1158 85),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1158 85)⟩⟩,⟨⟨(R Z191 u76 76),Z1431,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u78 (R Z718 u74 74) 78),(R Z1655 u95 95),(R Z2695 u124 124),Z4041⟩,⟨Z990,(R u101 Z1932 101),(R u121 Z2935 121),Z990⟩,⟨Z1199,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3306,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1225,(R u101 Z2310 101),Z3412⟩,⟨Z400,Z1515,Z2541,Z3823⟩,⟨Z898,(R Z1760 u97 97),Z2798,Z4075⟩,⟨(R u85 Z1060 85),(R u39 Z2019 39),(R u57 Z3118 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1277 121),Z2361,Z3501⟩,⟨(R u10 Z469 10),(R u78 Z1542 78),Z2594,Z3917⟩,⟨(R Z930 u81 81),(R (R Z1813 u97 97) u103 103),(R (R Z2855 u103 103) u117 117),Z4122⟩,⟨(R u85 Z1108 85),(R Z2062 u103 103),Z3186,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u31 Z1358 31),(R u39 Z2390 39),Z3601⟩,⟨Z558,(R u31 (R Z1578 u15 15) 31),Z2646,Z4019⟩,⟨Z969,Z1855,Z2907,Z4147⟩,⟨(R u85 Z1171 85),Z2154,(R Z3260 u95 95),(R u85 Z1171 85)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R (R Z1446 u76 76) u124 124),Z2467,Z3701⟩,⟨(R u78 (R Z722 u74 74) 78),Z1712,Z2753,Z4050⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u121 Z2939 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1203,Z2217,(R Z3315 u124 124),Z1203⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
