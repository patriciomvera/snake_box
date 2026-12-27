import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 18 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 18) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 18 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 18, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 18, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 18 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012456
namespace Q7.Orbit012456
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
    (ports : Ports p a b c d e len = [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012456
namespace Cert012456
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
end Cert012456
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert012456
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9866092675) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))))
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))))
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)))))
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198828687) (leaf 6420178585566483398790)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 26939175854093) (leaf 44531361898509))) (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 44531361898505) (leaf 44533509398543)))) (.fork (.fork (.fork (leaf 26939175837705) (leaf 44531361882121)) (.fork (leaf 44533509398541) (leaf 26940249612297))) (.fork (.fork (leaf 44533509398537) (leaf 44533509529617)) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 97316511015053) (leaf 114908697059469)))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 97317584773263)) (.fork (leaf 114910844559503) (leaf 97316510998665))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559501)) (.fork (leaf 114910844559497) (.fork (leaf 114910844690577) (leaf 6493974569610265067656))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039090167811)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459)))))
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 29138736029715)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283)))))
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136283269)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 47830433718291))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371475) (leaf 47832447049751))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)))))
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 31337759301653) (leaf 18143619768329)))) (.fork (.fork (.fork (leaf 31338296188951) (leaf 48930482233367)) (.fork (leaf 31337759301641) (leaf 48932092846103))) (.fork (.fork (leaf 18143619751945) (leaf 31338296188949)) (.fork (leaf 31337759285257) (.fork (leaf 48932092846101) (leaf 31338296188937))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 88520954929289)) (.fork (leaf 101715631349911) (leaf 119307817394327))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 101715631349909) (leaf 119307817394325))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119309428007061)) (.fork (leaf 101715631349897) (leaf 119307817394313))) (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50029859659795))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755)))))
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 33537319477269) (.fork (leaf 51129505521685) (leaf 33537319477261))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129505521677) (leaf 51131384602653)) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 103914386186381) (leaf 121506572230797)))))
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 88521223348365)) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837)))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 18144022421519) (leaf 34636831121431))) (.fork (.fork (leaf 34636831121423) (leaf 52229017165839)) (.fork (leaf 52231030448159) (leaf 17044242358287)))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431767)))))
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431759) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 105014166282391) (leaf 122606352326807))) (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 105014031999119))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)) (.fork (leaf 87046200935750735069642768) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201)))))
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 7084274890716363292816)))) (.fork (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013)))))
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 38) (leaf 166)) (.fork (leaf 3154452519) (leaf 3691323431))) (.fork (.fork (leaf 3691372583) (leaf 6912598055)) (.fork (leaf 6912663591) (.fork (leaf 727939572700659322220980748294) (leaf 11745435815))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12282306727) (leaf 15503532199)) (.fork (leaf 12282355879) (leaf 15503581351))) (.fork (.fork (leaf 15503646887) (leaf 69519950026402713170100358)) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (leaf 31339370061863))) (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 31338833174537) (leaf 57728185999399)))))
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 58827831877675))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 24741897609229))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 33538393350181) (leaf 26941055082509))) (.fork (.fork (leaf 59926672416805) (leaf 59926672416781)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (.fork (leaf 97318390292621) (leaf 130304007577771))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 97318390243469)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 103915728511117)) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109)))))
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (.fork (leaf 34637904994343) (leaf 26941189316623)) (.fork (leaf 61026184060967) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155303) (leaf 97318524477583))) (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 8781505959783715651726))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))))
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 91880723694654925561987088)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 91882494649641645491159056) (leaf 106114751783085))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 7084346957107568115856)))))
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)) (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225878437907) (leaf 92484965266054652776169490))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163411))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 1482805) (leaf 33538930286643))) (.fork (.fork (leaf 31339638579237) (leaf 31339638579221)) (.fork (leaf 33538661834789) (leaf 29140480991253)))) (.fork (.fork (.fork (leaf 33538930286629) (leaf 33538930286613)) (.fork (leaf 64325524332597) (leaf 31339638464533))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))) (.fork (.fork (leaf 101716973740197) (leaf 103915996995749)) (.fork (leaf 99517816152213) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 101716973625493) (leaf 134702591025317))) (.fork (.fork (leaf 134702591025301) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 31339772796967) (leaf 34638441930791)) (.fork (leaf 31339772698647) (leaf 65424767508519)))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 30239992635415)) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855638)) (.fork (leaf 101717107957927) (leaf 105015777091751)))))
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107859607) (leaf 135802102669479)) (.fork (leaf 105015642841255) (leaf 100617327796375))) (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135801968320663) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641405253634983526424)) (.fork (leaf 94300641436780481776779288) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567)))))
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 7084382990303170461848))) (.fork (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)) (.fork (leaf 9150418326558640242840) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 34638710399019)) (.fork (leaf 33539064487963) (leaf 33539064422427))) (.fork (.fork (leaf 34638576115755) (leaf 34638576115739)) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (leaf 105015911211163))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 95509714830349899919687724))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211743)))))
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))) (.fork (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608588390430)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691405495) (leaf 106115691405487))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))))
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646))) (.fork (.fork (leaf 1581121) (leaf 35738356260921)) (.fork (leaf 35738356260913) (leaf 35738356228145)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 70922862583865)) (.fork (leaf 35738356162593) (leaf 70922862583857))) (.fork (.fork (leaf 70922862583841) (leaf 70922862567473)) (.fork (leaf 35737953509409) (.fork (leaf 70922862534705) (leaf 70922862534689))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862469153) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 106115691421881)))) (.fork (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 141300197744829) (leaf 106115691389105))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 106115691323553) (leaf 141300197744817)))))
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744801) (leaf 106115557171377)) (.fork (leaf 106115557171361) (leaf 141300197728441))) (.fork (.fork (leaf 106115557105825) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 106115288670369)))) (.fork (.fork (.fork (leaf 141300197695665) (leaf 141300197695649)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 1630279)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630687899719)) (.fork (leaf 56630687948871) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 7896134315035445444742)) (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422))) (.fork (.fork (leaf 8486466157489704943750) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 48933703852101)))))
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 44535120437257)) (.fork (leaf 57729259970569) (leaf 57729796874249))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119311039013061) (leaf 128107132035269))) (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 128107132035209)) (.fork (leaf 128107668906121) (leaf 8560262142083443769540))) (.fork (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)) (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)))))
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 5302231115))) (.fork (.fork (leaf 6107537483) (leaf 7181279307)) (.fork (leaf 6107553867) (leaf 7181295691)))) (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 70730204155725631133859978))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541)))))
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232238784587) (leaf 61028331806795)) (.fork (leaf 44535523139599) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858300615)) (.fork (leaf 122609573945547) (leaf 131405666967755))) (.fork (.fork (leaf 114912858300559) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (leaf 8781650092566125265038))) (.fork (.fork (leaf 1712209) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 101553901350691461298487312) (.fork (leaf 123709085573321) (leaf 132505178595529))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))))
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 8855446076609772716176))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 63228026216531) (leaf 63227757748243)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51132995625029) (leaf 51132995624981))) (.fork (.fork (leaf 46734814781461) (leaf 51133264076869)) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 121510330785989) (leaf 117112149942421))) (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 134704738771141)))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 52232775720983)) (.fork (leaf 52232641470535) (leaf 47834326425623)))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)))))
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804653084887)) (.fork (leaf 122610110881943) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 135804250415255)) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (.fork (leaf 9076798001593970114710) (leaf 1777753))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882121)))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398278219)) (.fork (leaf 51133398212635) (leaf 67626341195851))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165)))))
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 53332690034775)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855)))))
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825364451415) (leaf 52232909938719)) (.fork (leaf 69825364451359) (leaf 69825364418639))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579599)) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161194654))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 70925010329681) (leaf 53332689952801))) (.fork (.fork (leaf 70925010329633) (leaf 70925010313305)) (.fork (leaf 70925010313297) (leaf 70925010313249)))) (.fork (.fork (.fork (leaf 70925010214945) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123710025212113))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 141302345490649))) (.fork (.fork (leaf 123710025179297) (leaf 141302345490641)) (.fork (leaf 123710025113761) (leaf 141302345490593)))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 123709890961569) (leaf 141302345474257))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 123709622460577)))))
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63229100089443))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606435250403) (leaf 8634112179769926238370))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 55531981545509)) (.fork (leaf 59930430971973) (leaf 59930430971941)))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 59930162274341)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))))
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 130307766132901)))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 134706081079493)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482279)) (.fork (leaf 61029942616103) (leaf 65427989127207))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 65428391780391)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798918)) (.fork (leaf 128108608643239) (leaf 131407277777063))) (.fork (.fork (leaf 135805324288167) (leaf 128108608413863)) (.fork (leaf 131407143526567) (leaf 127008828350631)))))
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394310) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498697) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659657)) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (leaf 67627280851019))) (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 67627415068747) (.fork (leaf 61030076604459) (leaf 58830516477995))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765)))))
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324327) (leaf 69826438324271)) (.fork (leaf 69826438291535) (leaf 69826438094895))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773485287)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773255855) (leaf 9372026984762366017742))) (.fork (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))))
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 70926084186193) (leaf 62129722499121))) (.fork (.fork (leaf 70926084153425) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 132507192107185) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 141303419363537) (leaf 141303419363505))) (.fork (.fork (leaf 132507191877809) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 141303419347153))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 132507057660081)) (.fork (leaf 141303419314353) (leaf 132506789224625))) (.fork (.fork (leaf 141303419117745) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))))
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 139104933028053)))))
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215895)) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376855)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621139001) (leaf 66528440295513)) (.fork (leaf 66528440295481) (leaf 70926621024313)))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 136905775456473)) (.fork (leaf 136905775456441) (leaf 136905775325369))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956283577) (leaf 136905641238745)))) (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 70926889492573))) (.fork (.fork (leaf 70926889361469) (leaf 68727329366109)) (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104664527069) (leaf 139104664527037)))))
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243663455)) (.fork (leaf 69826975227967) (leaf 69826438225983))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358887647)))) (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855)))))
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 2105473)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585)))))
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3318163)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3375365))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3522821) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3293449) (.fork (leaf 3178765) (leaf 3195149))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3162383) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3195157)))))
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162391) (leaf 3211543)) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3293463) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3473695) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3244321) (leaf 3178789)))))
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195173) (leaf 3309861)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3162411) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3260715)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (.fork (leaf 3178801) (leaf 3211569)) (.fork (leaf 3244337) (leaf 3309873))) (.fork (.fork (leaf 3326257) (leaf 3195187)) (.fork (leaf 3277107) (leaf 3309875)))))
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (leaf 3211577))) (.fork (.fork (leaf 3277113) (leaf 3309881)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3244349))) (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3293509))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3375433)))) (.fork (.fork (.fork (leaf 3408201) (leaf 3424585)) (.fork (leaf 3457353) (leaf 3490121))) (.fork (.fork (leaf 3539273) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391821) (leaf 3457357))) (.fork (.fork (leaf 3457359) (leaf 3539279)) (.fork (leaf 3178833) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3342673)) (.fork (leaf 3277139) (leaf 3342675))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749)))))
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215))) (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3391835) (leaf 3440987))) (.fork (.fork (leaf 3490139) (leaf 3539291)) (.fork (leaf 3178845) (.fork (leaf 3244381) (leaf 3277149))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162463) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3309923) (leaf 3342691)))))
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3359079) (leaf 3408231)))) (.fork (.fork (.fork (leaf 3424615) (leaf 3506535)) (.fork (leaf 3539303) (leaf 3178857))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3441003) (.fork (leaf 3178861) (leaf 3162479))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3391859) (leaf 3424627)))))
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473779) (leaf 3506547)) (.fork (leaf 3539315) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559)))) (.fork (.fork (.fork (leaf 3539327) (leaf 7)) (.fork (leaf 135) (leaf 11))) (.fork (.fork (leaf 139) (leaf 1179664)) (.fork (leaf 1245208) (.fork (leaf 1277980) (leaf 1294366))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35) (leaf 163)) (.fork (leaf 1409068) (leaf 1474612))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1638472) (leaf 1736788)) (.fork (leaf 1753174) (leaf 1835104))) (.fork (.fork (leaf 1867876) (leaf 1966192)) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert012456
namespace Cert012456
open Q7.Orbit012456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 18, 36, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 18 36 56 = [0, 1, 2, 4, 5, 6] := by decide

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
end Q7.Orbit012456
namespace Cert012456
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 11] (by decide)), ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 3, 23] (by decide)), (m.upC 7 0 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.upC 7 0 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [10, 0, 24] (by decide))⟩, ⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), (m.upC 8 1 [9, 10, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)), (m.upC 8 1 [10, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)), (m.upC 9 0 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 41] (by decide)), (m.upC 9 0 [8, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [8, 13, 41] (by decide)), (m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 14] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 26] (by decide)), (m.upC 10 0 [11, 8, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 42] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 26] (by decide)), (m.upC 10 1 [8, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 27] (by decide)), (m.upC 11 1 [15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.sepC 12 (by decide)), (m.upC 12 0 [13, 14, 8] (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 28] (by decide)), ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)), (m.upC 12 0 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 8, 28] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 28] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 29] (by decide)), ⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 5] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [15, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 30, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), (m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 7, 31] (by decide)), ⟨(m.upC 15 0 [11, 7, 47] (by decide)), (m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 18 0 (by decide)), (m.pinC 18 1 (by decide))⟩, ⟨(m.upC 18 0 [19, 22] (by decide)), (m.upC 18 0 [19, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26] (by decide)), (m.upC 18 0 [22, 50] (by decide))⟩, ⟨(m.upC 18 0 [26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26] (by decide)), (m.upC 18 1 [19, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26] (by decide)), (m.upC 18 1 [22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 3] (by decide)), (m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 28] (by decide)), ⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 29] (by decide)), (m.upC 21 0 [23, 17, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)), (m.upC 22 0 [23, 18, 6] (by decide))⟩, ⟨(m.upC 22 0 [23, 18, 54] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 30, 6] (by decide)), ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 30] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 7, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩, ⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 8, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 8, 56] (by decide)), ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 29, 57] (by decide)), (m.upC 25 0 [27, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩, ⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 12] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 12] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩, ⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 21] (by decide)), ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 13, 61] (by decide)), ⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 21] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)), (m.upC 29 1 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 22, 14] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 15] (by decide)), ⟨(m.upC 31 0 [27, 23, 63] (by decide)), (m.upC 31 0 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 51] (by decide)), ⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.pinC 36 0 (by decide))⟩, ⟨(m.pinC 36 1 (by decide)), (m.upC 36 0 [37, 38] (by decide))⟩⟩, ⟨⟨(m.upC 36 0 [37, 44] (by decide)), (m.upC 36 0 [37, 52] (by decide))⟩, ⟨(m.upC 36 0 [38, 44] (by decide)), (m.upC 36 0 [38, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 38] (by decide)), (m.upC 36 1 [37, 44] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 52] (by decide)), (m.upC 36 1 [38, 44] (by decide))⟩, ⟨(m.upC 36 1 [38, 52] (by decide)), ⟨(m.upC 36 1 [44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 45] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 54] (by decide)), ⟨(m.upC 38 0 [36, 46, 6] (by decide)), (m.upC 38 0 [36, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 46] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 0 [42, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)), (m.upC 40 1 [41, 42, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 0 [45, 36, 12] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), ⟨(m.upC 47 0 [46, 45, 39] (by decide)), (m.upC 47 0 [46, 45, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)), (m.upC 47 0 [46, 43, 39] (by decide))⟩, ⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 63, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 39, 63] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 48 (by decide)), (m.upC 48 0 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 52, 56] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 52, 56] (by decide)), ⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 18] (by decide)), (m.upC 50 0 [51, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 0 [54, 58, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 58, 18] (by decide)), (m.upC 50 1 [51, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.upC 50 1 [58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 54, 58, 34] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 59] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 49, 55] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 0 [54, 60, 36] (by decide)), ⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.upC 52 1 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 36, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 49] (by decide)), (m.upC 53 0 [52, 55, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [52, 49, 61] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 21] (by decide)), ⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 53, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [51, 63, 39] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩, ⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), ⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 48] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩, ⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), (m.upC 56 1 [57, 58] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 60] (by decide)), (m.upC 56 1 [57, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)), (m.upC 56 1 [58, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 40] (by decide)), (m.upC 56 1 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩, ⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 62] (by decide)), (m.upC 58 0 [59, 56, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 50] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 62] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 26] (by decide)), ⟨(m.upC 58 1 [56, 62, 50] (by decide)), (m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)), (m.upC 58 1 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 63, 27] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 27] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)), (m.upC 59 0 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)), (m.upC 60 0 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 44] (by decide)), (m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)), (m.upC 60 1 [62, 56, 52] (by decide))⟩, ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 29] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), (m.upC 61 1 [63, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 0 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 1 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 3 0 (by decide))⟩⟩, ⟨⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 5 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩⟩, ⟨⟨(m.bitC 6 2 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩⟩, ⟨⟨(m.bitC 7 5 (by decide)), (m.bitC 8 0 (by decide))⟩, ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩, ⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩⟩, ⟨⟨(m.bitC 10 4 (by decide)), (m.bitC 10 5 (by decide))⟩, ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩, ⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 (by decide)), (m.bitC 12 1 (by decide))⟩, ⟨(m.bitC 12 2 (by decide)), ⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)), (m.bitC 13 0 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 3 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), (m.bitC 14 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 (by decide)), (m.bitC 14 2 (by decide))⟩, ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 2 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 1 (by decide)), (m.bitC 17 4 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩, ⟨(m.bitC 18 4 (by decide)), (m.bitC 18 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩, ⟨⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩, ⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩, ⟨(m.bitC 21 3 (by decide)), (m.bitC 21 4 (by decide))⟩⟩, ⟨⟨(m.bitC 21 5 (by decide)), (m.bitC 22 0 (by decide))⟩, ⟨(m.bitC 22 3 (by decide)), (m.bitC 22 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 23 0 (by decide)), (m.bitC 23 1 (by decide))⟩, ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩⟩, ⟨⟨(m.bitC 23 5 (by decide)), (m.bitC 24 1 (by decide))⟩, ⟨(m.bitC 24 3 (by decide)), (m.bitC 24 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩, ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩, ⟨⟨(m.bitC 25 4 (by decide)), (m.bitC 25 5 (by decide))⟩, ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩, ⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩⟩, ⟨⟨(m.bitC 27 3 (by decide)), (m.bitC 27 4 (by decide))⟩, ⟨(m.bitC 28 0 (by decide)), ⟨(m.bitC 28 1 (by decide)), (m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩, ⟨(m.bitC 28 5 (by decide)), (m.bitC 29 2 (by decide))⟩⟩, ⟨⟨(m.bitC 30 1 (by decide)), (m.bitC 30 2 (by decide))⟩, ⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 1 (by decide)), (m.bitC 33 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩⟩, ⟨⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩, ⟨(m.bitC 34 5 (by decide)), (m.bitC 35 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 (by decide)), (m.bitC 35 2 (by decide))⟩, ⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩⟩, ⟨⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩, ⟨(m.bitC 36 1 (by decide)), ⟨(m.bitC 36 2 (by decide)), (m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 3 (by decide))⟩⟩, ⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 38 5 (by decide))⟩, ⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 2 (by decide)), (m.bitC 39 5 (by decide))⟩, ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 5 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 44 0 (by decide))⟩, ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 2 (by decide))⟩⟩, ⟨⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩, ⟨(m.bitC 45 0 (by decide)), ⟨(m.bitC 45 2 (by decide)), (m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 50 2 (by decide)), (m.bitC 50 4 (by decide))⟩, ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), ⟨(m.bitC 53 0 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩, ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩⟩, ⟨⟨(m.bitC 55 5 (by decide)), (m.bitC 56 0 (by decide))⟩, ⟨(m.bitC 56 1 (by decide)), (m.bitC 56 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 56 3 (by decide)), (m.bitC 56 4 (by decide))⟩, ⟨(m.bitC 56 5 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩, ⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩, ⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 0 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩, ⟨(m.bitC 62 2 (by decide)), (m.bitC 62 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 62 5 (by decide)), (m.unitC 2 0 (by decide))⟩, ⟨(m.unitC 2 1 (by decide)), (m.unitC 4 0 (by decide))⟩⟩, ⟨⟨(m.unitC 4 1 (by decide)), (m.unitC 7 0 (by decide))⟩, ⟨(m.unitC 11 0 (by decide)), ⟨(m.unitC 13 0 (by decide)), (m.unitC 14 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 16 0 (by decide)), (m.unitC 16 1 (by decide))⟩, ⟨(m.unitC 21 0 (by decide)), (m.unitC 25 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 32 0 (by decide)), (m.unitC 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 35 0 (by decide)), (m.unitC 41 0 (by decide))⟩, ⟨(m.unitC 42 0 (by decide)), (m.unitC 47 0 (by decide))⟩⟩, ⟨⟨(m.unitC 49 0 (by decide)), (m.unitC 55 0 (by decide))⟩, ⟨(m.unitC 59 0 (by decide)), ⟨(m.unitC 61 0 (by decide)), (m.unitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012456
namespace Packed012456
open Replay
def s0 := Cert012456.trie
theorem start {f : Nat → Bool} (c : Cert012456.Roots f) : Good f s0 := init c
end Packed012456
namespace Packed012456
open Replay
def a0 : List Nat := [5100441600,39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,59379802542093,332092513292302,340888606314511,393665164447760,464033908625425,340889143185426,393665701318675,464034445496340,464035519238165,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,389272487235613,406864673280030,371679226531871,512417789546528,406866820894753,389272486318114,512419937161251,512422084644900,512417788629029,244104736247846,389274098044967,420060960624680,389274097127465,525614076891178,420060423622699,525613539889196,525617834987565,525613538971694,420063108370479,406868430917680,420062571368497,420062570450994,55572860980,58794086453,63089053750,58794151991,63089119288,63089512505,204529834561595,486040249208892,521224621297725,459650894303294,486039175204927,521223547293760,450852653797441,521227842523202,486039173369923,521223545458756,244112790097989,459651433074758,490438295785543,525622667874376,459651431239753,490437758652490,525622130741323,455251237245004,525626425970765,490437756817486,490441517404239,486042933760080,552014168559697,486042931925074,552014705430611,490440978436180,512434434576469,525629111111766,543221297156183,512434433658968,525628574109785,525628573192282,525630184984667,521231601340508,521231599505501,525629647851614,525629646016607,33021464672,31947067489,31946543202,31945494627,33020809316,33020285029,33019236454,26577834087,26576785512,22281818217,3664450022650534889795930886250,66311589995,67385331820,65774129261,65773604974,65772556399,67385397360,66311000177,66310475890,66309427315,67384742004,67384217717,67383169142,60941766775,60940718200,56645750905,302267762492004626020765818,556419732115579,547622564827260,547622563254397,556418657849470,556418656276607,538822175264896,279308438048897,266113760596098,279307900129411,560817778692228,547623101763717,547623101239430,547623100190855,560817241297032,560817240772745,560817239724170,543220759761035,279309511921804,274910928015501,274910926442638,279308974526607,279308974002320,279308972953745,560818852565138,556420268658835,556420268134548,556420267085973,560818315169942,560818314645655,560818313597080,552017925607577,30506011840789780536712618436202650,295011697808224143180173475,398064284766377,398065358508207,470623461281968,468433028944054,16950504684325989337030410764894259761806741690,27585315141255268490995351576252603,28883389355891336869634975299932348,345287726633154,111413072067,102286266564,25475914766627096899847914417197253,36750057930947762262217,113023029450,102285611211,99063206094,111950074063,102285480144,102286004433,111412809938,3773395998924552176819246731475,696981374102783361978077160749058582122708,101212262614,3733781917667420008022474756311,32470161148251430588633,295005647095979992025796826,297431763849446150641553627,101210689756,2828570663971066077,28558900489821163078034899139006698,3486193907448872443835126157548,3763492480381300689685441286381,2069153403848387370242970064074012760346862,110875087087,94768959728,85080165988320244103218655056420966644,27747505070471363116819264557584630,3763492480381300689674971222263,111412285688,3773395996563080669823899799801,3773395996563116707419160842490,696982703574168056091517481936670884892925,11151728447728343269381986394721140575955849470,3458977827935523071,4179440331810156906986159476992,309521907741522755330183425,309521907741311623594217731,10385811967347694962967165753135365,2466237714718169757560147808518,2972668251002507528,2468265072334999818,3855294611787321611,114097164556,2828570663970148621,379621450422038109478523154,295012731510465797989470483,295011255230437562432753940,2179001770368223919152820293910,20528215269236653302680787537269018,4107722697297137948,295005647204097169408266525,30992789678531565498054730271527200,39195906340,24795162540335207420197,29517817253581004345638,29517817271173190390055,30107896891158669955368,30108185121534821667113,30108185147923100733738,3134852824983638316,3711313577287061806,3711348765417247024,26861305980577678692657,31583672463447323906354,31584104822205959606579,31584104822205691007284,27451601799733551108405,32173968282603196322102,32174472690159777059127,32174472690159508328760,353021097515452191935172921,26566410312165588341050,33649960036470056161595,4143711926126645565,3351060798986621247,4215751927441756481,4215778315720823107,4215778316257694021,129756600832326,116561923379527,402469848453448,411265941475657,398071264022858,411266478346571,402469310533964,411265403556173,27452034198080779260238,391706724319651455163306319,31289353326164871090512,33650680691583862575441,48110946202019418050899,3855534333513404757,4143764709665116503,4143782301851160921,4143782303461773659,48701314078768254816605,4215848693592887647,191337842970976,186939257491809,481643276636514,468448598135139,481643813507428,472846644646245,481642737668454,32174977212080062009703,235322603573608,52243088967314674127210,508035851194731,516831944216940,516832481087853,4215875087778287983,2047375332365407694500056957029581749096817,2436561010782828160068721873272,295012731618618168333963642,2416739460830457272853517996412,2535609505025602480425011155326,2386981745581888718978416480643,2416732202847744546635873948037,101211410822,102284431752,2179007820014908451136674861450,37635699906033354150284,92082573710,20203696715578226576055978371223953,2416692306082340262381890441618,2466271564641623431916009689493,30830530399283615123786943664918935,393640733708697,3224852227480261019,547623098323356,4060598090105047969224826229149,3773395996563116707417011786142,251482546378110312668205471,113023685024,2416686261453242209024809800097,36750256177291491479970,110337495459,309522645467146318597034407,102821302696,25476885445823421776092824539730353,23762234893601007636917,27894593875670116110777,308312834257907733994901949,102823268799,696982703574227489305465317472948042207681,20284846161028591721209543445680586,3405101791461773771,4233764126655844812,4630230433353634253,297428516934245611226206670,309521907705489559727772111,110339330512,110874169809,2535609509748563508814213517778,102284235219,2337513710559841927693408276950,309522350427347328759075287,114632462808,309517775202462680950510041,37783526058004213338587,114095854044,112486945245,3733781919438559667069225144799,115169595873,169494257635361510844028435956245074402,2069153403604909313643881680776333404279267,26612432974071876165585884099514858,101211869675,3535711512562530955135843832300,2416692303573204730794384953838,20771693319789193640304440762831345,2535592584787088904005767172594,261155133526665655663464947,95841587701,113021456886,309522350427347328489656823,3783299521305122741461758972408,3783298311640982981925326918137,111949287930,2047375332365407694500056957029581750145531,2900663432448315901,2466273990020326953752115188223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2224126446283088667193105774576140746062864951551663978278430376471926283563120577978324339586335156714271750319096921787457644865561367558780759638778087995544982426004496339520737308926125018561252803037322699884219686407270238901825278812647253849048649686616477298808889986398444963667723128334840786126546191974116337952977069580734701359022034564470198954425697687991047121158185859667558025012031365879008286912281479369555012165662611625934179381055659867285743142352671585391629725779275123856453625344344162975071003004145178456624267108469965919606064005010969228026589016419033726158756357500245269090426967651442829675174882354753708337820810833715066164327981194864515190754633820721193463873011402187237585051641849562351744538886999689777008894082220859035095949927963387787254850926838160972002072531747096683600198106499142757951067013705051250015753421737460952129730278887706403767028041220549595518377936730225991900479970493430100494503339646520758397618576633475525743013915015215053889035508131620001149540032255361070365371220837392115561394766598683570934193151875118366503805979664758264357320771233127615492505491487193869040387737636136706477190404954731671631643367939692219484347670389473930383800246270899497576828760252996687238146456523451658436106743175242968358928085262487288209507330541384758737905361439337181461298613006818362187574462633472386323059024831490483706993640522335299669560147264808598315331639947587933842551364129758625136310639177525408608570361621877060230836727469782541923207158312601941066983795047080879444894092289842101153600720357389331651983145142693923598062098482484489487155852818808705988092027401350549747474374762444285691051325186778486368326364120687073881600900936947951332328981146413679783066263067726587947656874679510972160059264908279165229661756796193957789750316206694796090093659676467828242094518192187828139900384967752271943519379682093771509634370974091801086752794706507984923293892501702631357966048247209635108922643549277154094328568863587933891496087503968505671807719263142266970233636915211070569466861398613379621754521909851574173612148595324240250476601102247227727763472099816469951333962107927867869717839779997810509902615376182502287558314646101893462278341570209543441640453148440009089020905023322043669236823672627214347928150231680120107328074060880750057965158916623318007102698240702252205571699879241647409874386933011003819880502082471422167119302006393233679166592275179631103802424565032392319740980147720498773149774754175640070428739478692249547546631812987019522030946858398443532959699184534003866728675604282540578437674780740527833586232898949470678162203735920353625253840353872382154578833597022103016105479293457374729192411862063613540617690938103409357299295517363917409942601903742073812571141643144628725337816963267992222144989446829649974717557847539533521266284770588314333404126562439951388702073009144486458252950976038300820798252676592872363594846510974825443202797374597721305835112525636157182624785145135186993658070152265159373982300195327491672052891832935860275438099079085122442752127077818455025709715556152134067345446199151816791316524623198896178151512051918094513166098410394488133122372508821332778880755494214498785558618403979751443756383272154965127174683878559068916149650343071258447883630502698471511898233635032861418940986117792951161400916204698560011303815163504712623776992319497855203319464012982911285471544221055301189860133339892227013916090617624166076261330387185902967800437122118126961867734573095442902353751116544874976922467757130289757671256757259844085613373109741259634907770038330522500441391646230522731601810971705824776938042198177876554294419403319880074706899751962711530562439550089202976762895930819527765878167381893389311318162899318440045337746815205481232533891032997509112089393698139756150969335784980784475293884827443396821548366530784793705890076068262212808752444462402779187807122091031917729229089426075080320452887453251358568092752373953567681355971730115094724927947933971826938952062237201485878807915458784946189498255823205854398405969300730937346)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30992789678531565876407676505526784,302259202013680962824376833,308312096280054001072411140,1911588588438081488895001268742,2139403405146746744934171709960,301051014243997462827766281,128983229165868832938474230240881707756110817661459,3621230590160048660,2139420336602033732033748537879,234629593484644387390327508725795361313,36750112053307322602019,295011697808224134318658084,1056677749787535419146003630500098787502599770122883633,2179001774795568617424694121010,308312834257920928134238772,30830500685095895032009041818554934,301051014243997454774669879,110876398136,92084539962,113022505531,91545834044,110338544190,3909566521305731648,3909566521306518081,94768894530,309522350517476503427224131,3333000191993844293,4558164037853516358,115169989192,111948763721,101211345482,309521021829358088429113931,111946928716,111947715156,116243075669,680641835962463888170527536750125757370967,543216461877848,268413411711560621195203162,413470488450011326327755357,309522645665377284733538911,538809288495712,114634429025,102283252322,3367343204000553657863777161829,2139419128709628192471013134955,2828601454055199341,393664624464494,3477168178373071471,3477168178370843248,4630195248981480052,18256080245173125262425025298731638,1916638458125018507984374061391177277510266,94767059579,115170382461,116241896062,4053699299419361919,110873252480,305885389230775280165589634,309521760131528172884660867,4120019207563023184390914052743,547622561387145,305894982708713084797325965,696975390548343466654173791035206272684686,4053730104537191061,102285087383,3377255188124370147898277368472,696981374102783342631869197443093026706075,309521021829358072054551198,116241765023,37340551996459176792737,4269795122701570723,308309292032646041167401637,393664624661158,327668424643241,310727143257196645975888555,91545703085,305885979526554850129711791,2535602258555117275268959965872,30830530399283615339979525578429105,30830500677841897176270915827012274,2535602259293131199588933604020,301054408372735064688071350,309522350427347330101252791,116242682556,2822658046391908618701372396223,20528274693979708235415436524556996,15659604967093457588579049094681286,301058836167914263832040135,301051014117890070554481352,301051013685478532941746890,20284875799048671740443613452079833,2505891698054791874441326793434,115168154331,30830530399284500837703067544490717,2466273990020489103136084234975,2466273985887697764501454623458,35569466286038946714341,2188929472002876404135522210535,114094936808,102283776745,3773371812585659403318149386986,28558900526089675608296515823440619,28558890615315806407566541582209772,15254194488525728526929091183088366,37783417958417406104304,301054408534926234663260914,20771544739177414800245473228100341,3367337155091774904431989625592,4125695326173926137,15659842680596105442085650321675011,18256308055159443653868521228505862,3260977809439724297,3733767407458171298334319973130,309521760131561166825886476,2505891698054629703074910245649,261158970269176840963724050,2060181287704392399250813883157,2535573240645719407059767661335,23123214745060572502395818968093464,305894982168248144163705625,229723652836803212342006554,111947453211,3724005336778040008708385936156,1053661210185349227376045365359784155813661285697819423,2060143812922481758209747194656,76513317665,205375867702510263550828125266090529575,4630261234711532328,3405119383649784617,3050432971794649077610860647210,3387150241382492785279350117163,4486062470865818412,551988664079150,3387186512698874105117072888623,305886717450398385488663345,3405132584231768882,281805747016070815818368521879325119285,1377628528437742151896590535685921410192191,4630248025539613504,301054408372735060392055617,2466237714718043650172706362182,35274390528624593081159,28558900489821458297999871284515656,111411499849,3773395996563116707419159270218,696981374102783342633197795423546388779851,3405119387944751948,3367343204000643734258934485838,2466237714718043645774659851087,301058541290275644221690705,33945288105427861017427,1938453072505084509250413354152988680786773,461828554846755164491027286,305894982708768070848746327,3763492480381300654490599134041,464033369756506,261150115777978264850502492,227301668694507496554763101,301058098532389076026004319,2069121502376488532259658396724028643087200,3763492480381300654490330501985,253902021276796855387788130,276877220307995825177269098,3367337155829698736959615800171,1851340786573205404646491160347910930568044,2228553227175755047148752343918,2505885651211994240328923124596,631625224633317973171051116414000811086710,115706925943,23041728506157336133355975471403896,4630248007016649593,3377240671420984715371491234683,4485992089236018044,2466271568036058467073384289150,301058098586432271553434496,165507141783267514213567019254441710469,30992789678532008598214867998970759,29517763210385475900296,36749247195020614603659,301050276302176912354677645,4179382293777139200836807955342,696981373615767782922593417164850370843537,4630230441943569298,83563917214549372840470090788968896525115799857244948486427550,15745023091536398202709564798879574753651921830,2525669720921750189614031704999,3981527350535787432,94768239529,102823138218,696981374102783336587683127520880899265452,305894244658814945802490798,241813648884704646470439856,2900654636356604850,23762162853617411593140,308313424697861878548534197,309522645521213707139388343,2535607095586705494855033197497,309521317409670403855225786,2069142770024421090913625362110526580724667,275160580959274943605189786606227821501,27585275527173273435013798521607102,696981374102832885625458265680313627579327,85080734133502650473727616095751115713,226643759113131562415362009980934689736,3369037809536078793,20528274693987530789730627412202445,20528235079903912113953252200715217,309518217924320462598312915,25476241661386796118286134603125717,37783490024808610927575,4053593749522486232,2535607091159018465829089350620,4486128434318414814,3763492480381300687475947508704,30830530399284500837685474016793569,30830500685096632955806379701867491,25475914766627096899847910121706468,208709485307637860243006869684588811240,10884026937243248534613395312752691284942164974,1137490388838973866107058302700786323071342179619050489,30992789678531565876357098164425722,2387020436816935488611519828988,1393964077190173596047091837218573157536767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6627931938829955011364261210964930448390499951079006854392335389645358478698866436724867764309757653684836071088053828732531815377020902369876962666668591992635575602092122151805525851634848514482017813418853013865470460274084271292869948082244020274336187677593392162723320248454832542886794393550127462758775222001598829628454347777674677598131652444851743775968109033877895292164559295148188450212631390673096641005418711621415990609544086648798432406381536944969420455689189019000982479556780677612017968992555812106832646434621993749115634370478943227776210171220616810123791890822685971398675882648538551514673087728015893378121851657679810147868069732053277638840857233319718694161712352198106828622627174307893656133117522841755088656432030913584264974582010886744580237539807028174671176865941127823328421408051076121856253482500319174487322481675771996842060347576161799925814038743809606123423033962943182218266504328024134770557791574096704622037792031445359394765513053824650659729171338618629485605634320720304456311265838306418314198647456250210164098137136505672053616104444222316488185008394107952492371512730636236387832479196217764601262546673607816160653962667430326196527986319980876612612467884057599899552438752135286308571833008325849909291728006902809240653725667343347214401142210236376884816812334945495613065202795069528040474214871106554383591508171482565786479386939500500984719360426648137306299319463816005042396305776160911834367429504554872536988959370255861064426707866947818416646458736618756013533870697936895146618530023728858363338079139485093530139495616923591137658534913698311946025636054902883161369638171434465814203917621838099611106418251069747556049867479769526067683478949307235476537508769553760641550124542685267415861014139036317705612069305353984512152463514158283747113841322706181224505537144243621228734339010152802680404528286130607659123562467675668597212621656652674581152563216158751370092103293945942831550524212912582171014722236741741676215847266083110791807597968287739725430019841097532264852807054293893788815433635858376674623775650675872662231259654572095267781676572373410782082472348032728719885196170859092544788323760865695608543690560687050089622389164445344816095784173580542234961295492880398024696418845044024282428512780999103903147450914661336909991087349157620116444511542387914526830869847014030999046157989292926079049925381933698138928518886887345788241334092796826220785458209381879933652124727737481750699063450904402050803162246872995838364429421097019912342397715445526470404380878204146153068980322063729419480023223957156940600128337763100328041416761564294588176506329018723238412491056848465712173765954402064892790524210320936712938267396975014848946701407278157426584763351498802066911316102139524208989069641289136692994780977564803771814597024645098691845839050412576406100516671048847310065583466338855903679123820040239025205811133088097282102610941370030006844613589437431538921823001219395943246862074719587152803798536209607307326521569574052895062501578195380333371586701353949669623795326567130007584704621658769848250563255883781372148690702977483740444102573662353918097272560215997789059667663148494880403337744943147044041035266207235340346692316436910901411433980949675510592839379552225292165390681214034424622408353469460485248354382779480869390742249133153860173031311561990555976199186634772634861627701304899068195698421188901073601108328386928605613547814716724122504278713458831252760714097850088585685860580459392630121343373879399794983399149337457437760049369289110428817334913611243069892802232176620970286077049195523446623284500261159835438)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [291385068013400438760281088,199393368086580535796344335724540630019,3119722547176363657377157420038,10304702164991478401066422056653833,93179248945156726300979949278492934031744655037485,69792279033161854935397301016094347665948659029041,2535609509748473419240485950515,3367337155829698741366789116980,2535609509748473419229479867446,37635573774458804376632,23041728506161468240077075444700218,763324407180285253885999581544689934588876222664053827,11419310163534727928392218196675337698314851418,162184477164676966329528653120705008732,7700179592930818284975712998420560121403154125110058292319,51227354421148629341869851631004975380723703634172073015383196,51227354433116864421126325281508619509669097254973419056403631,251480184870609704674923701,37635663831053085709494,20771713134087215055784415351215289,27748544965491805048157392490763451,302259497341747723753034940,37340551996411657491663,51428270743479997838819843187676236007865879743506146632537326,35274444571820121527536,23041728506161468258095874416710901,170161143768255052534732516515558233459,3367345621852282965716307154292,170161873984538946456008863840242537846,11374757671803362417160810786128072834818905522,2738401902590596531,102822352308,696982703330798934589699265315005591983542,15165884363526664913933218418854405305583408572,228897801135689203860513489048775758111270433375741505253080551666577656387023,9857626360453866207686335661676012265173292502,2466258264834041876566613464536,114096772569,5174360963117194696409208404110017364249679323,2436534410725430145578361460188,2535602259293131199588660942302,3458889872374011359,573444107652868056178272069494870634512358234707953683270469222166130701387977312740781951989363702896127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 156631137698400229520129602749027415404498521560372077109573459258905413463042082660666140216619987979883842087453091161564725915347229215324964474484770772874508522401397385140932889332225476704564538361941320793152422475613364394360401398679137579537954183085858037436179343153145181530173579701334413972103959100544768012074072014074075396762007939755779080843014939754949946788073477196334696772759513717833309675914827447296152826205529770258144089912476700722047867924635656732794413204330842158508412933937943066265085728063883972373182333383500172156184888157930147008239664580221115030458292873035507150895608166333297568108155587824835453637440703805141341192618923093680408293269571455710238839076863344491035007957455506212280942660954198722653285580044742013226096893534746295591519691013926703960975775457949304314897931898306041243213092834472051107315904817443461965860162788276746985532987459629328610221880024339444074023145638877261730865163838377051277763122081875727422476895613659503993776222702342467763849982145141206936982521640695173162533047179083961621714402107384754777651364202366136112840175428194488035184211406194383041016264204520956661335929797362642949651613577450630311707778681238188951165275568048725311470536924315378092398355950338268527279175736732072582067812648769394493121203011053620744301368141570668221308615823621894199828117712440300030005233182812349526685031033195294024411592549563749714970556441368513672311524748228707923823127511052214071620398243911323004995982403672976255240882788507771559008510169775387883941129584322121370579477741561472868739139304558976123052256457355124174383976942142126368234445702663185811593292651695418261591287729228881485691346273621378109329235130034485173230487795108267786337968107252783509204773742874853058520857148585274837899501359882917701437558896520215111599393914123406184583823449757438570884308794095480946238775962894061927271455243292378727646000076395822759422443383440987550663431646985687145207934771300963444926925219001973645283298620690754132918910705880941583381407366219520926863177650302793958004048577183996953381056023244935065440356266341511491229631979167984349945511751286484543064859101497985363589249445954712105422081870040552193019845343256264758586052024913066085017158678434307465394805003464206270081076443342432061101875528882896634712081654911504209200374678952608589359494212232360380834656753824074970374276117354151158350475775080552658873884244283719544770361067411665080416910720652742404533935360846829521215719531954128679763177654008672353863513041463891401525789855508550048313772242893257094206154356079901662381303105625472089744456936703416693548610581293433163863635979454629373311635182734572943807132606811705763303731062469912931561488070100172894073501861034446414863636222605750265555602627549760336731693391250848270861060411177049867043416728952414375519590088459510)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3486192702064917774345849050718,170161711725259698357772349279891396212,4269801720039970423,28558900526089675608296515823441528,4558164054496515708,20771653705711036570010122649638528,23041728506159402222755218484401793,302259497341730127272023683,23041728497696921485452814261458564,3477168185886119637,20771653708129330787032541903132395,124604433789145928289377679669876065947540523718394,309521760131528181208061735,301058983327531287866414894,27747594227541633876106269963261743,1393964741804221002479084519859043618002752,3050424506805154581182138685249,3387157494051966750919270111042,3152895787706750788,302259497341747719458068373,1377620552744614977594467077408466768893848,3603101826064488345,512428528080796,5040556489931438519799631004124939291076368289,472846644156327,23041728512206245416510369722668970,2535609513438380744113234319280,35274372443847674566578,2505891697021702139907082590131,20771653705708527434285004453877688,416362674760789321413066572958187317288539742241371682517824444415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 193900144828804063882453492833969682246201532852599195810180831840153115532490944949281283600967084820087876087778167200631267431807467753017089647731990955667033101546700062039023399022284108249071495218264597405718988051581825145056549413438032749189862280821095402510479638314787239165532361216291886498061434511629169564361103024723542772750493366905028510392905422551366923256391129752223507185997887135652786324700341363291919284625322975400143032316564850624200088581414050506875847078550684464296218726887859974998400046598544765342684019428588254337396189974619661182662164178451619007319857196655954789240795773388871043039586206687339238820149478191127910335696764048689495696702516902037445082473266014058742814545490909352365637457424590196244158599171685543834221706803857758704054439978935480707224376559295017354326989748397177739743136811766428587760974788251345566142435793484382195395679357019264584819669713419313930744358101492020307551935730550590289674420090167658563856413254424052779087394201497731456962804992403315969047032613136467693022286907715069728770696141180188437909475488818328926959263656452434702919375649914858692722733283434887018723760698651425158219712751990581152187161378810042872053766265486927489458166669549264821054935948284209881317552322616235063010288521762876152324688381521522565512169852315251353318760087746656181793261854168733896379211884430213485925740673601822177494181281815047365998288076458181999530676671462550584421037592064638062724854745633940540160262099153073109085965544021488006896418543070551853778167654807549474482393358215564366123506795394264862311732806292046408233051903296839607435781866416578466862738823407940635024191009912949909349041892383412258630303021373695019812377174740478186922417722394918037578250978316056051368206502829122974379947108925569732562413448790116172409893710853304841594894745659919540887559686460036763159674487617185700060384136191480434633966252525863500150860549700872034226387310529439575034542625169986575702293377320740494715183606065192257328022793654297965122324480758193820327778657979055077447733044322937989524966601824630782750675358065257495332559307148903597128951628302488393363063984651304859040567355880633201020156789274020833439949008285087058993477626112033082015600781651573397638972995284612916818392683322290109486045896918691828998944695381891162763268029105848235096958470100323977555699586785093404419743775957928229194586667343287394401431521320989635276805284729611466278997980341935038233506840105321062265541840582375972447988130121124135457614172354385457722173884178673023567491591710503506395302507117593189367693904980786384932806036208739069486127681812032057277743284120382434820821905136012885128009726524721895538164119890503144837349930006339109223056032091946208944359416823193685478853151008395096895708793944280927528716951534500820782261507875213701311000398060184006915901973121175933960456)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5040556489931438519799631004106924892566886413,115707779114,82218789905788782762706350968488053650607573997615,11285467568080964962075900414740935732865144965,11285489356786677784007641040092790576164509835,18466410986466946747511967977772481083840534672,28558900526089675608296530587424913,233954513109726622583165178580992694418,30992789678531565876357098969733267,4594223630059444373,4269832506096916630,766340221563206817309468222900529770442064324549286039,27747218134252147841177,3387150244924393752633693903003,265991427100954327112652957,308311653612226236653705374,261155133526670056931203231,2139353838155034741221621405857,2535609513438380717723344640162,29856974738307892383735692444309667,25475964356764217491943253638813862,3477168185889265831,2179007819424666690570567653544,2525689064472805861821340194986,2535609509748563508813944887467,1388520222635273112263164740024687335872729,2535609513880561791650951239901,2535609513438380735317409568993,2525703571582568847682469271778,20690563683795981453724519863490792,169497097697633707674127224990917892332,272036794086725628999670087,11374757676455985594521953296523455404647782815,1328619227943772035129683944087328678746533,93182014885527433665795384226379136849522322971099,15209739850620408682285936955627833637412149733,308313424697795897379822055,44215598803099344802281912329736067651647956457971,295012731618618159744031220,19797969284462345950088678071245301,4597092194687848857021654854976726678958352517099188585195758638733823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 90996003921252664940289026788360982322479132308950230842156889954298540412674861920265488442453246651050787197049622441950814300415156538159561248907677857942930064372187635524718778387030748909184232564895849638558765924045190017677677318290643761343796662539055720775691456400817772102874809787086465286841427768012674185550174496460809958599649075486469495643840334657182176788231906926961046964574000109462357983840179810084076218690937639337189342511839004364281509468513816518012739413378144799844034695605234304259200546453057785170904819100151329404129909430493967989851334309196145901091953472101311007990461616656677245686382271937188527872255323805150721062674963817880489972618383918519172818944703889751255515918276509195514892369363382904742676405903986019813145228842565735853317923326537869116756113469426507525600997711450561913916083114681451290877194719433020274171784550466973368659206129936389584852219313275497409288410140377220477995760278623308768024151575826253145042452817199294746984136845447564808104972454253305266552739975329297860036673063650565532724463710315596593831083192373812028705176852194839052083525278510082431974372144390997757762517118808925323749993613519602136664276414848932191316917371759478077325846472402901817888383251115585629738539703632863425201773732407476858395108918530170862242881721497029259277270944200379394956189386238117130485697946447920068349774811498471144654532684329270107907726620835100078124993284026212775901502774706285649899564447441347531500622974294538211046815020181338687626668227473836064956552209409375281053787844647810339457037436116449631268742794280204258076911208402686692119598715796445874202105112652826982518149574748776302106682617260837322912034811654793508821107717955829912186036456865529278849721968451229611284291765358527210781188361034095247991890147636594079729707956411654204808293792326194637388728188478062741200540420020922687094018500645643390421154218125755703671697450162260816964468575251173712037812761264198242119541419578587540973309915337899612851138467168840960974866316337928876305021279536570080197568637250417079470223967426830506659529165082244325280947714179633334415526110936084067360105043765685717359470672436277879254101944570932427331336991594510746383002639086802560847468424297135508627657935266632800780309849604247125098806486192562689859833645854515777969384502643070704677626288254414044356166523458302437986972734065144271403838810784058482520127242876112972336059714956420032502966082299850210087318917976012450202641717041773267490712754259749401634094887063186976205334426612092606878680962684305135207972559793794164647838672107133343458825467043881324869132002859542482219523366502230642662166498317894810516205365910950339366575955828095991146108690059253047124294869304073480679698716995203641103006836145130073102039025053422823031048)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [24340010744287881665600222415854150,2594321892443200226,1388520222635203666710819136786669966596935,2535607095586705459666366143305,5709649635920062280537047598425715604206918475,20771713134086034446171294494169933,3377255186353266526451082468175,2535609513881156660471224081239,170159439827955186681187678479588301658,573444381059212727131340229850794474435533209339243243492668722048744018303081186244641116154819917781919,3437809557915138263964595984745387059185535122751652007922177571167230,2535609509748491325873968815103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9948068472118707592620425654379180583405015166404920360909009713241173781470446097514595708306668626674898618609929969498067102157626661068198896010436456924746930990211909137950136771136806589956596301398293694836300562416924009661435600130565346929767944652050990442680694774846110763662155641160586480874163987598693097873271106790802779503103500659133049196555371895232808897932690649527221899679731073800783101226328575277173758714217932868469553324090392466963195107710985603541853222413827415566338835169496093088357470275910116958391354384781726211220143671123467003357202743026165313078621119197293289675864449617605079483982993608184077641280365648781349960895092769131069356878443103504946370892446452072069156522845511580996832039595692651661113324121406844388312712408428464776037217282004419215531801779862583167631382865924815350767192739064456415294756575096127682796062110170863819991044663751461467974316264161889112220293799976830412421061098122130919005533940932123147419585330536490294117336281872993122683348087005897753447033952986702376608997092320701625884575562908419919130864877147740081041626676367232861975216595418808179832552941686936200795631779661121694926953450165449767517043776533633262874686886156868891206280744127728965944917269917648788001778642726470377093290416755306961878771826897761479094612250650549351869156463470639333930243448409689092275080688248057392429484473790391188991043591062215135422004114851497094402554966941343212085150307527144693430652726009404565015367540337087594382981696996496461429895786913366479942594795750505113711444830028772255412942222057745182718199191319058126719526111154477452839712707018445229266895016527254398717246763839612577094081911422628755577788141365224705431070122953643493639140524654058433187800641209272038566488905010757749734728588001339545211061430161675191986367541310243096693044976411360677205544460693530886991355706856887386639997387105588923994634138979519067882879585696191451548416468763113776902568705335639034002970821298598899614054487134243178083925856819375741801825217426861484451667161294871998063361045354137948327826969405153353521791398926372850999923885198257189256018894949760961080900939116638306452742399571623084916856063679872047024177009975005305743840711620919609621215103316611299826586480177922898163209649387975200595984773748490672113592020773161783982197072255027411420652269862957295927328788405544177022564616393861260928953024649422120297975683558403686588233898573331367066128252508572700126068571530954667169960629082405610043495829753514058756472808900479073623773031237510060416817866032747297338488255489422267939556679769593907284843423147506796477524274223702694320864422552434813570026075562919751465228275823404891066567498155813496548377961648356874579261911219675452868883136821462983756754210105)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11374757663827588863583884715332098914083544213,2476109802223597047312802487447,631625224633337783838457141342288332070041,2003732131537542069766782277191750594862369,11374757663827589150785973829540322690680364386,37635916076618324090214,37635916048028336594313,93182014782075610485497974440807686873631494348266,143573987109859426783292477270082625005,763347066076045207773347385189313248846533631844916726,20690563683795981453698122456210943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 193665366955125878375801151535668579449424409472205232664395870610845716467708118766573475673606381542445133950240844882578368158520742783956207015357826329311257856379684174455884334797641591108653077374549001185263690375737544281507073901512926500791628836660763860897592093979322614617502868275571179964738100459706365911870302363967064724134283030468247849439583543582786584143123023548201050584681800326907067166899438289168346683635995070937857662125651617128578748215619119633628138608104078118820017064744020001784128467609843379904878685128116062926548564028704374690305699814763139447672398387146415713662517186828383248891917043194364691138014115892062615605225237080363714411199998625302206738609041670579359584249250271403160049296040889660842472535034952465724997512760333171513769336292246773973198922449289646108763437051408594384296588455404817058911460134052439128493785490948348909344605693594749789766923548200202731623442144911353632890972174127021773559187753667739940675503801420895565114344518255031325852452468563427186123701727334395450220190238918836676506508748602225215404378408449279289797271324232440065974821678706690988831008240759275965325296979924489205843448072150474987671632812944965118803038408241257175046731862240712516219408458397897900429267378085899418804803017900334115604660868209598894408835380414749304744284920530746999071020532636930052428739778956273586764874687208278345637774082278094404784834465280921911630387811143914596022175003523200884660085808817657906739436641321425589384426647904124105438965611388986257109272950109863200949261492499709906214086976784284022657591160742652833454143546205419782703625738917593039794065197022799397103507763427980411212322729412251241714160784314402621411502024162377907971927867729983903832441245948102278245013339934163873086017007932026460420731604376854924602867610394903393008776926913431602074055807086368945283958515274094462125807138626062399261186653621189689745425812996518514731759374786227423036745753686008628431045572035894752111975842209683764420760899300514809690180923171195176135995367159368377957806253120413479666174855022096381196678329040034103489167580727482710040802581078859832244089864899237059966466849088486582213669608103714154980446623633450286865775964474306888597963747555509624059038349187150111399367172912035741280641751662575102974356341837052130518657275810410260516268757599078901869829840940221919667780424220205184921138204403105476965538628588762088562138300429011844075950551384433456038998772851087554391576784829391313407704670868340515402901049484852341019915308571157291735456523385608035142624020243700604685733725345918096133084991862796894026694904187858525534239817292359877587946551328074066221503373257030322325791222927101)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3260969004756770479,295005056854177621121867447,37635663806857926155988,37635807867068273139413,1393966071762452872272037522319671197081372,20771713134083672740419935598288670,1393966071762383533127007692584784856620834,11374757663827588437695030368448313975248625481,36011359356102146694994,2228553225847157128276899798867,3451292826074526781694703139611202439546672732912032804474619087658862,25475914770253874358691797645827952,573444380124579863559104017327836081771508772004569554006573694513464276924046309110664684419004737625987,370281917236675045944190789607358473382248862379893996909956603794,28272990831202523395654980741108012385331784438661974653976041705867681722,30830530399283614835536776303386556,41525516543454031741221571468863558953422530574655747078279141074633891792,16772022499487229543104469770582475816322146257,25962752021863695313028309580292051,2535592584787088904004961869780,20771713135295107641551540827725784,3242857830970859481,6277775276464138666825560311807999554786241446042468851695,684575096274971881536613797314808525246263676026654613520631439353,149813954337895049689486026810032103648666352132095]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 35865069750794551556710446240355401226057877599881650112322446106919653790793241309338036751421265882415980798486927616968283346972825944721267639060899860459497220766491708066919972553380681304017983973866984324418785692223934843778291770415645727322105253423040320615411137263426952365635375356968393950069046374437741170881782879008992030565237738441806673296489041295622716324064142208081113456270166158701147921231486438012961862768223229423130641241305069928013467570862216243996073919133138857291125987604302974693161070946587251952450307416332533015040424030441877851098547312100663027161816756589976018770835617007601860636779425055936040305519365876583828378075717098598429022056180072653578570577971028634194694791766082882832756237780779432703413554259242093034631869192411449310207749000010078328916908918797139115595626838570327916762010452796522619197196420027285096615608364693507590099485320355287279746887491246453664848639878682518683031446820098457445000930335700503423916845394059912923767214906438367081138882785461090493454065289192261729055473526253820556149810709179283908528660525992946579991425749253178170174681488710140110534431541291397374216483354926144541686663673565184049782280698690730686784114101693353289659813622976738565045784537138885748497513230089601302035577125815249547993749347636942419227094257276408264238123405211403238018368638170009486334572785051471490206393025470652261929671596532526712885279473337296282602363555635299616673949481856262101234848596437381587212860669009632511997398561405785265681874879816763989586633551414776868853432385931448557938055977534590066018092797621901910904581510231533379209889375585876369802255557493200725696376883915043871196235947305221168004915131945974905596470948872722862952368729255347576260413502325123306038250457629446954346323088997467034161749060993904891206772524405499822975418334838979216011184788444946590897255631514445153464864643198371958693779974764656226272119883895633424027557835334787646527316744518389914562389766491408622866224417242279189537374699213447971336090566300285342995395179072412829472926772467981596238017696996935861194248069822235695835215068118326500929748154114506824373061699497284386768018868454042954880664136120300327125809289766358224687880923009068259651883643400618450380400892711689322963227968332438718764224549967474923806896818455308572976755825039312387480744164323999288269769473711291828930621402836016591946655243706900206201029275040418920222442919733150728763428060627005600866715772841105587766757689025155299088474941637214842746112629177345253246221928483765436966497995796775246876324878938735346494837463059056173321935551802491816762139050844812284216779538520509579293159251783759458528390291384041577022972020181788523728178781735440032463823244626942)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20771713129248412454085742837112881,2525686645587860679074663112757,3693384937730351158,3377386961038708142478320345146,27585225991437814779633172836819003,27585225991437814761618774327337020,170161873994446093104884662605880500289,5174273840196303125204644886426800130582257731,35569538438201992585284,37635880019229707378758,5709671415985387214280922161650049456648626247,3333000207026233417,295011697790203145453445196,3763492480381300689676313403469,4100212171066924124448875192398,4594197233455865935,3763624253738522689202814820432,218001829662727834747721229707197784145,2416724947079145512409830957148,766340952046313091216270054278781241049962509364731997,2535609512847940792173610344544,3405132584229150822,3333061792829808743,37635699906023689298025,1393966071762264641311226637231107669401727,626988463497596319013193768460669175013077793146256065298264858813,376352563012112131873286425121265779927740394185897790435339241921975931609307,2816371211261557320111350111254902477097329291200299231904367775365681387064107253,1239234649656232314649227126607506184886287383811465484,421300393832445561184901312090404505028883997489402742787921256887,5608090207161165522851923905591325639672359103415687442948618816430544,25257519304850781610187686223925128449594638082172085985036932159117331021098646086143]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19715524852707922711128005007724166297596403821597205368475949194444717635156028431422821984277145278920929425212463296750980862381069384195155854166313830344784027557539496204470220006869320370385518207981525069489884954956733464884798199266160523995914568803411943498247898389017333257990694022499052723769273598652949933398124732128891021278177289241241071944582555367490182448786264206605167604446332913803964031016928521190244777679549924575429859299891247007615877273409598806955300861929397119743411063931707512036489734090690132980940315199774170991854297033635655072332507591204557575966333834262992371143286658941267266744984385234983206220502350091537771848703563891161228539296737245035967026476993131605004730502709162152212745497944192299913853243463490719917630731403711276066924045783955831209163022139425366953991605941829550658807027183292706218560876227329974373752822478143269558754557229539041280665921779280802326358300354305627236458601586131380449675816000120664992117600874300549659601697568075972893157163183618666506549035781291262965077967422834147483992110264829854180305988069185335778670725463540161471108720414240829949575267899325198977721812693920781273045506652398002157440000064553951798722519314902198162365113111889506741741778914899259160900656935699529818487718073851656303613063918277863934349841827821572393289915669001297547676007451541927626847320455298923385464783136538324858133939661383640187670765971972839478120753308886468562390309768624746780516626331764085177538231370460153329126388481444905525624606252996958449887885810111121020403096164880010350141502796767234378070763992287951947083300501514343076319973064450530039551015901608375978377494157784499513013786946728047236563529345594917781248518509681400860453276613931182014011162596667725951552250331170817661976928487468307629724680887744519836960169632339047406416415550201548579750781680766074890680230947312419733441006966487959972945310541134815750315933110644308166244997982251998478189124070441206144945840679040552196499705149893326909994817956618926199821200878966826878067753040257421007600450606840623994604753787881360992486013127575038538893803892736814161831478981701041333436728187664451692477935669183400735977107294919777877019395592361036688882530039214008277364444352589030463319292577682776522681398966709097746389654016513620855604128369482255138495321881166057081014677960529336301544463430859583061293501248008831317083387826830765770307494625042298044344759410417381083625242958397578856104060776150886488953130919205468061956079498753994221314833349819411444510533561719040011814064741996012922252248138708806237804368836924522506894746479870579545151017420578999467676964663626594657423148861790163644868195866827371884465692974799203554523073925234130887381903965803983428170803064913083682152857078764)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3169321156518168462776132444741,766340951198835757059641384320134072401516195094307533,28883300214535773545686455465157329,1137490388571315917745805659114979001291262270352564948,3367337157157936372267916501717,3525801946881099906468215399126,25962752079892577412450061363225315,51428270731499702293040624599782945564472477588523628718826472,3763488852275532122107911185385,309521760077484973330572267,1897368297227308317042708445345994158446985105920345430367344609168692665261892607]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 48099491474422489235499674838057169428098376556542326141383477498288892149865384851574585352159154954509035711252360543822180570601280429313162393675687065317214027160973041585353700910005752247291771976814786553961763005560124959208102108245245986853665879065881893230691778176486160294307241629682918371752284982397297476546058240016447359617771685173686909650754996872435446901957801808361173241405059018862211744312077057885732995366599907439444965823479110583829814697974851348862116154119012629145407180837108563210900037618933612070493572830574260866582020595637353468818469613824811980626573903716906418766396530370008062304872095316837953318048653143734253386989991614946414972923442866193722124279226571043968706124907525605495465100380814229500313362882349370736728403111936994952105717825768730517942832018247510302414091737438388421596134213489603905147525406734352098117223703007056238797723812653715843093327682114740653381406720451725044023049274397513653117449899430129649733313644765834184449685313802721647004599073397956733068465225156802299532562782267411742972267920407514073914756546095582079338087720378785530534949314277817715920457484846562585086538161883353154330642222406712733592612110453097954312889021916169008835787991501665580258520294539320799188895053160395894365005756207478088893034146651030324715859093074027440090915548350934285185270436064460240251806737644307724297927325499397003713642855150621645034762361082921551930112024181071395264265897494929514661073335361032413898479230799611474429849784120755856170546507883657341262113472256287520116105690110690208776175447208214290023933204984063053378774155726086527536270249567078862048748340573628709350453040388783032090515400499991061963555262032679860989617163476799425251244487726876597045818900569568739338582302456799285977240064148431182186855155800772996400383316395848356824699351691862033785686098540753771954893142897689203049239240005103212452026086322661236772939170974003145436653972695588263804146014780377826821877095785626384665907439262472664567546392486132411492226891150056731780066394491791497465636429021510848611773894095238264549135257211119032933005273468717563647362487074628126426583113122261304379890765604715589346381445894656680495656529675665650572291581775306198151742080595889963171245174327010916787060956323514186493596398583309447122584592248468355446233908807528537572573792547927083733280749528557573030899300513243811121140521891430064233207545963595865625044734120084495293522870982821310575553269677485063018573117669963055874864420471890705036191808987565398328895103859808385516002875069897468380521010031188110558840052927949630409556359605114981475242544382346724284261475798242299061755864499383475843482617679002298488317)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1290433822012900027748731151259301368964099,93547479394389130499800738620630309611815387636885,696981374021653712680776631060793294464167,5517630535910651772382718169798828264806402659116595946668,6179752432896559844318704536020516196050366689178576069810,401548312415724454345087260062239223844749944267595992130574656707,295012141214655439283823812,295012731618552189046367431,16949894967452760922329291900006122343737730251,252568654493521373645191966818897372368,26713858069393738998995,696981374021653712680776631060791145669845,51227133717841116519926175211474324631223573746924433835664645,733369835175393600529940290974443184804871738035578150,2179001774795802811204803110202,6253294262484032396801241798115199975774073265374901151154,16771336538755502952091869232433750848223094203,1072655101268941443005573813787960853538236,308309292032646025866487230,41967417081939278712494461099217926791528555581618691188762854569640830419,3621195402294601173,33797804233620110845398,6253294262484032424039788053899239190279306108329192433132,4120019202840080170389483824621,327668424517103,2684411477176919537,261151591571659518334739954,6253276300993883514258425814288861205402245172556483634687]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 21470825375611235897510055217203511866170484034988434071870643947323228027536084933322960493574482688080943048664236978275201578873407451663124302665162816998216981694597603436323664360105301945838491894772686895757301952986448710135591654589145860137185828328996105730667978774990140092953712588023819851957306606367874381535295019403645635075289174043976299574786287347125768386107897674595130159822691208449260136406954325614727997834751858223870857016350293738778126986985757943087652364695681183185779640684758790373918433887385187085299190866636777865760430431677119536615869358514055545049409787602878495853791357549802252105361930548831039136522829646944186541687068436204609148844170441050941588004377887042924059883629476200498098881463009016365524492665962783066642267654642256464251776097567782512789918025600226613044087925477288669367490574609613002084100558014453283859002179948402727132473405914126190270523964667496781773614558676714934081094572974787252927496516567437367261187530490957967545702278817029180109515813108459662504283797231496291896967742907352473468598629698573516357900484529455311723267985690407525943228039582296043422969103701302115430094692446591274915255878589504003230939392192495885509446356824687334940513855962578190394431292251769014539918212333589293114681818386787275390094951949107058040443725346278770303880182567865584606020865963971021374921385085065598825055849850226860663559985674893854238589186071938988818165906116231022918499851304258404651919771073236919424011005095067325628506733356591131482537594084789836626678851173921205057528925208752958977426883983243484193213934462774371894335552030588420419043471629149264593973702658069179477872990299043501500219511902564620912711230071465424392522693452829127552111801650596169141858180378001323668647822606503193147828481311648351513616974998172446208514726791068120951682740725108488157837339946005362956184719490020540859858746569751358911110061239242407668545651415421771701993136156429996199643896065197257445986981253708735111479150267231290585181213579847572292216260253332927673316301724349516105864590826399344143412134741473554840842972407708129006766309256270757631231093768851053100659592492917157008334272595870633152647311754643277360107096171842150911142452719952896790190476798433499901823051769613186792109489136674548825523339654960970396257262734170210315106119902788410266486410737852184079632833898902156825445529212363290232386230350177950662432872363218459465057028687599612012506405932328699893544445581725050731469939421389457479304648160567766391248093483635633562700773452273765202795150849382554099198477490061419870321049108739775008226978185387623434735443015454032405013528315314472452957463752174130562584950850378449671767021117629202838894035699999849456418905036982564748427819201295161773)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [29856974738309073029393002677151267,538787542869658,20690543876752105810274801710049099,36602664210315654473549,281711595204945775912855376,265987294813891301225670482,2069037098021378679838680594260784024790927,696981374021653712680776576962610640594905,93181345759719654729063005198029968812610201167839,304686203490216315744724977,34831632655246777526259,3405101791461582836,2228560484715800064346817079286,151273493030491694141312339676225566779430545270782,332092512806911]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8173076539075313651856087756405061180268273150359792789250081206764383131615833694939042023471223408881338572961023982102739780314462109865197870863925170895589381110208303872807039028730377409447250519145840027148139385685512299897713854772964383718239926759209982018624511851567115406562153285725068906960273745845461749053803769985945756954947359210101314877995454440891513452632002659862010210035627549893148661959806219894527293129662478057272513892740594067901181835457975854229179635905076817725154632837404380676038473251266186178641528247002940098132691655422000019878827512352605661571413740766163660259931982877289202241483445262258812951926548247970225152673315879075232650608418654054585578552496009708684423207627096357112588234597789163072722447402479112601705978229061911403694289083529563358646388071660059034873214571142449068753187676393201711352679603610175311498601410437809519715570653130262272523088270821189830925912728970773368173400385114116515855908410143131082871006019597901266807082205653648800238904376288159321892954296942188095814729424271731700889807267427985807038079652413914894956184138921109608085761599936408502636859509722351619488398136897937438441300687002065728631193464850286572136657259671597001488670670077070938571419061573792574397946400190566498498451321357800774527329594054958267167629999029479634090103110974768353487487185318127270166878503952609007700062790715190401954692570144684025745292926407192576926840011645693566017096978453701251890077838261200375247693835740599351321957586649641749380944389596937454134691034330062440227081599598832655819348570182963603864889860725001559948626533090215848843465409380310872510945433907440105727220099570526504323027247389748614683448160333104953197877364633493407801249998247838225020604492377780582121443682359171304970018517114826515740632092603657172155256494663152360040635065548782645467335645845126863166647381954465098473138360258966192810375306098943389936616980312570924785562701352766338120339425652793773353296210306443589472536916297164013418045694510907517325342349952016485777321584077982366434964933261275468855797854804598263789146472752766279645769684497340717257770289883520678016055851813437174834870996250975096048250858167482128353837755012868836946823886165010271204303834404101483718478599152913344328229510502282661773996806889336093219148513734638732748404454081385033936222005986583200191077321155151006791513348690627075413324332221728804113345362341935134538285075086548307147061311602787139819795124943408048744081226939838658015670284747099647024394485091413651660050033022331805875367497474248546135806230185340620354455005764718035516244576844957333334853185086547482660858372577615030373093903305030292693357977073964642493428126649676019759575877898938541797519622926471828714)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [433248119990272,37192869922289237240016,37192617700917553014994,272040188702045547884980435,1252388665944710725471565893497861246724312,11374605211343734764909326788196353835704887518,3723878398533872701730648795360,208709485307637860243006863087519049955,35569466310229545756900,696981373615767782922593417164850371111143,35434113256,19797870205722820133627166364707050,464029343230187,3909335605877942510,3909313611885717745,3909388382434502900,3909388385120889079,481642735675640,4017487970317314298,2720464469087758589,543190959204607,3909335605876369666,4017688096197519619,3549129003306854661,30108635455094245337351,309521022117658833593444616,538793987549449,4197618765568026892,4197618765567109391,3332927621004273936,3333035391398324498,3909388382436075796,3909388378676406550,261158675986180504375535895,2436561007091605847881825429784,309521317409705596817254681,538793986894107,4269685152475916574,538792913152288,4269863279803902242,4269929250501568804,4269685155698977063,4197601170159839530,4197618762345883949,253900693057180352771139886,3404994012745967921,3404994012746492212,551988125051190,309521021829217316309444921,309521021829358071515523386,20284846005062992234076530401061181,393660598135102,2792522055609624896,3404848873453005122,3404862071351159109,3404848875600488776,3404994012746754378,26861179837974454249805,26861179837989486831952,340889142700369,393665700833618,297428516934245598341310803,3188794843964254549,1822441184408178196353467165016,3404994014356580699,4629973125887437150,3404994014357367137,4629964329794414948,4629973128034920806,2900529283439929705,2900529283439536492,1584749446703605406305039690096,2900458905031944563,3332927624225499509,3332804475701963126,3404862067592538488,3188689285478361466,2436561009454662877050690349436,3404862069740022143,3333066162691516801,2416674169685748197033971165572,3333066162690599302,3332927624226417033,26612115992504192394536138495109515,4629977526081431950,3404862071350634897,3404994014357563796,3404862071351421335,4629977527156746650,4629977527157008796,4629977526083004831,4629977526082480546,4629977527155173797,4629977527156222376,4629977523933948330,4629977523934996908,543192569817517,543192570931630,551988661922224,543220756851121,3441027209423038900,222465965343991384744143285,261155133346521670568651190,261155133526670053709982135,295005647204031185825704376,295005647204097173703240121,27747218096864454388154,295005056800169633320151483,37783111678449780795836,309521317409705588227320253,229723652944902799149246910,20771604159083880686265386021038529,309517479982482315373717954,309521907705524752689801667,309521907705524744099867076,309517775202462693835418053,309517775202445088764471750,309517775130387494726543815,37783219778036588030408,309521907741557939702278601,309521907741557948292213194,309513052187373504032680395,309513052259448690256652748,309513052259448694551620045,309513052259431098070608334,309512757039468324679854543,3404994008987871698,4269898481625082323,3981597723841145300,3404994011135355350,3404994011135879640,3404835679313471963,3404848875601013213,3405075402644662750,27893656907024627018208,3441165772315765217,265987294922175630145366498,265991427100947726281353699,212794558642941571084331492,265991427100947728428837349,251482546378114711788464614,34831632582670418061799,30108635455098540698089,267204780931709796950387180,267204780931648221076171247,552017923549680,552013628582385,552013628647922,4630252431102323187,552017923615220,552017921386997,4522104459341277686,4522139643713366519,285334240503034159461444088,4269929250501962233,4269929250499734011,4269929247280343549,516831403190782,4594197249561995775]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5108819992511114929056711765843017666075235765771289857948046501854394239717895381111296731263872225707197185153012018751865035567457700244046654755226846895602799086228313259180410419091895204133265971114307128818407944446640233522506899080145521919290848146593470220781755040516488538667082171822616282702780347799905881848583333483108009996714250206731904776043986662586511642141934601867205669167317203552622053368904463408634618317284313717673422583289885849212552531259238021462814057528181573972514113117588677837217791195882388640354552483991440197602760927468899760663144906746706122055785914317871663966870022980540308571135690784900114371814949075109339688719136326226525465170231382175771113913211755400882093202813657949845310813014103707621649684270914649837036835147239548770881234861609835384733628868579291235401677455133107094243768408391112613731961596460078487731331110443715945222100900558267861592633406659459083761086072936063215753606488573722743818982037426165504602555854299995089083908414294364681088446099087394928180036978903788813855534190678532927174064832328835410104416496831942290753467266118998038170831127410521475643824005647265524123214131124395655098820661758724077486236538685519721621403824997368330491868066779331337262281081209745226605997569483017725394668174086734253715287636198447530385495999736318925134521345687295101233723664339316440964554611015052955918488255743425299108599866007959129596523256515069119600543358334530055330184455287815453975119976182499587420073200812715121030869321409166217611244112403334990696615086062307511152559572389213879613560944847690132418328649938825078134366001812370936642973347240653507779177196015295826746444021985437733067022806083656631800804111886024581706525062357388113806888584553469760061956631386770594209047413403635679213012041065239200967420483267866648171578081100714622289425231191956008681166890659884011414541385275411266799880885170707060119918855377479635052085017666359335857797724968682999419133928436494884555512821432235101489642664786998690704435868797367199948483405843782375703212525792271845924260633412252236099765688237070703084579523223105809733694473511872655491554968538596045495306838253966587567624536496502165947677375055672091515453842620435712314648892430244800236394201699810979874658395517422993132086258021177658883646361449845606148146419827032203810903636931076004779547616796095917800175090448488058402836721065081044045722545952661609518564287317945541186988762244360800107833158135248957921195141850429759753551123458622674574857506089630474162538707465054887299231501370916167029609160716059176305082203567793040325877424327399810462547756720749847133600946614025148778286726151831385380638643751897596198539756028599868663009586204500103261509335300880210238666088151796668155551005730654269987080273330816892052712952402257046386984943912483358337708605725730273653753432103393234609634478929913056551597885603057603550341190637233677791987604716193719991235195728767095448203821993797352839895602182833435728327572455814524932298781737663794293185573838304774874706146062353890051630047124021861979806747871196806181762636582172717580207635406070665427866085908644674238277956302229346276586267166762503134412224695557537438920297586274123872069296714295745797205168896961491255211682395799423454578222423426252023526761683124533100996739116)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4305958048057797120,4233759698275674625,295012584026615990944999938,4269658764196850181,4630221644776745478,4269863279804295688,4269685155697142282,4269863276582677004,4269863279802067470,4269863276580842000,4269911669321378321,4269788524017232402,286545526587043738820192790,4269924866682530327,286549955228785299640723994,286549955228785302861949469,286549955228758911361657376,4269801711714314785,4305962459794516514,3188794838594628133,2540322667446676006,3188794843963337256,2179001769039697793960267754027,2468265085219908141,3765255598414244400,3765220414042155570,2900529273775860276,3765255604856695351,2139341748600321390945778543163,3693261764239567421,2900458905031682624,24794892297952102754882,24794892297939217590852,24794892297952102492742,24795396701117885098568,24795396701105000196682,223678138114639618760288845,281713661005989281802791504,280502669871779273676958289,309520136601859309996354130,251482546053851139497536083,251482546378114710714722900,280502669871783671723469397,2540322671742036566,3693261792425683543,3693261792426207832,3693261768534927962,20810305314711457540702,30107626648762680126048,30107626648766975486562,2540126954376931941,30107626648766975093351,223678138114762764062599786,26861179736819384494701,280502669871783687829596782,280501489100014571170835055,297427631382417280946874992,297428516826132819005352561,481642737183346,3981663689977637492,3981663682459216502,3981663689975409272,3945494157615573626,3945494137751349884,4017692479480081022,4017692487533472384,4017692487533144706,302259497161586142177208963,285334240503047360043428484,227304030166014491901700741,281713661005971689616747144,281713661005989285024017035,4143749286164998797,4143764709392558734,4215875087505730191,34386910944130993793683,214005550966207418919856790,214005550966101865803590297,33945342142012089969307,3134881389465741981,230931693140413786476227232,230931693140550125918071459,3711348761387051684,288967807336567059718843045,4215751927169657510,269622632606972250363505321,269622632606972247679150764,309520136673969689182349997,309520136673916904034282158,302267762383909433500445359,3134819809297476273,25476885430105614927380589228993203,2416686261009979831313793166005,3188924607005862582,23761586234516103375543,32173914188796843174586,228505427822304281140046527,228505427714204695943621316,22286062947366245018312,19797870205722967851824703669185226,262354761052225875018033871,262351219097215336421567188,3981632903649831638,4629973128036494041,4630239236962790106,3981454775249939163,538793985321692,262354761052225875019606753,32174922995128408386276,262354761052221473750297321,262354760872077488655477486,538792911579888,4413934498418928369,327661982067443,340888605829876,464033908140789,3981659301863238390,3981641709677193975,3981632903652059897,3981632896133638907,4017696910007610108,4017696907860126461,3909584125302156030,3909388385120430849,464035518753538,3981659314748140291,4629946733313403654,4629973121592470280,4629977519638981387,4629964329795463950,4629964325499448081,4629973125888486164,4629973128035969813,3909335602118273815,3909388385118858010,3765255604858530589,3765464512067808031,3765460114021296929,4017688098882202402,3765460118317050660,3765460114019461926,32173914188804359433001,4197726519855426347,4197862859297270573,4269924863460911918,4630212847609850671,4197862857149393713,4197862859296877363,4197862853927250741,4197726517707549495,4197726519855033145,4197854075283450682,4197832090420259643,4197832094176783164,4197792495115184957,4197814485347740478,4197862857148476224,4197862859295959874,4197726517706632004,4197726519854115654,4630212839019916103,4269924880103910216,4269924875272465225,4305962474826902346,4305953663701494603,4450068862515030860,543207871753037,543207871949646,543220755540815,543220756654928,194651372189866627919555413,194651372802360576362195802,310712679785004512639495007,310712679712929322119506788,310712679784986916157434729,269622631183768794732407661,28188912916191249410931,3909531332636322676,3909531339078773621,3332995813542210422,3441165780369025911,3333066177723902841,3333035376365022075,3333035391398718333,3333035376365939583,3405128181887937408,4630107283754331009,4630120480041347970,4630190850398169987,4630120481115089796,265991427100934532141820805,265991426992848141084928902,285334240503047353600977799,285334240394947768404552584,2900529273776122761,2900529283439799178,2900379739120741261,2900529272702118800,2900458903957941139,4630120473598897044,194651372802360575288454041,3441156977833552794,3441139385647508379,3044734649991179164,3296967015181069214,3296967002833038240,2468265085220170657,2468130931916417956,3333066177722985382,3909456565845633959,3693384928871066537,393660597939114,3224940212033039275,402469310049196,3333057393710476205,402469307427758,402469307624367,309520136673969680592415664,287759176700890805498817457,309519841453954130643528626,508035310169011,3765460118314429365,302267467199971058545208246,37783183744840985619383,3188911412866329528,2972668238117612473,3044796222642990010,3044796200899718075,2972668251002776509,3044796222643252158,3044796222644825023,3044796213784882113,2972595670350179267,4215745300034661317,2337513710559445538330243378119,4215751927169199048,288967807336567059718384585,3333066159469374411,3333035373143796684,252695900208876776013212623,252695900208841591641123794,3044734633616616404,3188920201175378902,3044734620731452376,3188920201173806042,3188920201174723548,3188920188288904158,3188920188289821664,3765464516362775522,3765464505623522276,3765464516363561958,3765464512065973224,3765319387536960489,4197814496086469610,4305900887143361515,4269872090124397548,4017688111767104493,4305962468384451566,4630190855229025263,3765398553447902192,4017666091201014770,4017688109082422259,4017648513778920436,4017666099254078454,4017666099254406136,4522139652303301625,4450082058265373690,3188858635233537019,144901349133823219849134191889670351871]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 12234738958078447850994028989417788787020053128884822447863443323895689575847692972486948620566933096586875209382385824374931634839129204055183296831029563691356729536472301273693015417835620901941013321854796780790900927432925924751381913189229182053899101188217923372895368637427048201650763650152981692810766936117932381270846761740364179055915896203189273027214585193074083091876507353294597005789393598682524248829730487401890493748091760018248070842052561205169567753582495547143926246237433484823571106394501727273064848025495594719123782607868180730721757232158127608352045849902860141245679791139027426452592728649949873196475972107746755834023716686262116388984397848441573016109105041085656405372534329306295296241361038732064484320297673016925467765010513679290907057993971590584024916312311254570739341815634920633274879066788746933524684585609721971676456632820631994361472991786117743019400349426423508593420490347086950378445847071682182747072405192862913957504072323055552630541828852894249975027603630305432931027781631075172921251396954987733936717515703330062668009871113496892442873830226539295729302618572175631962334417571293062052602371136129220744701582952122300273134642236547684149887831671438712652580973079116016523634006286151907568462202884330235990080406131958175188722387329497205772177463995319349408679538647367644938177880707321946582070493145765345037027760352412591699405353282474717230421914799255724687662316292107544912416021186830841376359525988226041837958499889583785815900258824159882289302447196151055981391515526066946950067793455274987188569111339268929119851999465168306519710283003791224336185783935087354680940780389571248162283774391495149365247987812165131018668271133813728326160436751746210466888336803705589351116002397134666765566534550004804729531645981406612820242635339341155448198664117422392937676662431469763276028669235321223434163294729317504028031710048774131589201598506537972817024414612014182615698542946319836747156719457640005771509803138576506526216377975156414234193644455146012796459535902849032542715134660152629819954619741954185427718553073953541295378390074643357738883006337606499626221248297851761749183870632918581831092589671874865642954888380118305421227506960494294774248523864534522203214655160309339382319970448366496039716902769431433425300386147279096638274611904772363188262111075410738450098874066912851387747177887326155907888355544871515559770005174283156072254849704638589839507836707307983242333701254869861671352543342396305510037155963900735267087533095097872645043800556137654694918256897298246248910021393555662997653394396776989561921473082156962730433438870734288532747840854983982264888982667696839840238596034476681363784978289552055243805227697195484574786874262908525487920126597850028099484429501402320600817651539849994080327513654808098649005796730279223747563243171020275141209331616866760985845584052412652076137260941295438711905255949431878916531657842569168815911140402192750046110500687938857552141078936174733617182076790164214104829941722801727208049367237689244152825152187916761439482746195013922696693559157608093186514056803816007324789319021567468535189687746630022223168078713203009576233837622564855949547436896331207359277263281933183013667926917822059016881728033082762473191011646096651667727951372622425228263204523584884282194480593850680081548465881227044458435001716440590750259412836201373272021294660556069794902104438810452609347327230450638597796089826454455102991733513340324773907061837532803202219026093108656253721398352583503860011422156346652117262114311470074780526353799316567488724305787258228669385406811064029109878506318025811043003693445081429751563669202051820983239359210007592206391351771607629950241332607598741475469008288271658914184907576435606804658257279184915588355779739645)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2179005396702870815664835013633,3188933395314912259,3188933395314256901,4630120477893864454,3441156982128520199,3188933382428437513,3188924613448313866,3188933382429355020,3441165778221542413,3441152570391604239,3441152570391800849,3441152553748605971,4161781306925263892,4161763684406012950,4161781306925722647,35274102256442300443672,3441134978205756442,4305931677227494427,4450082049675439132,3441126189897165853,3441134961562561567,4305949251964775457,4305949273708506146,4305958076243979299,4305958061211135012,4305826106662464549,3729365358919298086,4305896488559979559,4305896475406642217,4305949273708047402,12982267467400806311717228552006700,2436561007091750084027724606512,33945288105411482233906,34979170574622059408436,2436527152446596538720227437622,297427630913880183925648440,288960574339203587943443516,261158970269240612908379199,1916636463795692325614072309806430837288000,309521021829217317921041475,2139411874859382312565744086085,2535586537648440792181857594440,227302258882196275537259595,261155132968157723046751308,34388009956585591942222,20284826289905448847676945359842384,222468621639056402794032211,234629592840914357150179980880563907668,227299897410698060177747032,227304324917506126621846619,253896560878381844193487966,295012731402221048802192481,261153657138559822728277093,2416720103701300881718806064232,309521022027578026697698410,295011993460532464421448812,297429992673582371053251695,178940503226575527728786547,215210638998255837792578679,222468621639056406016044154,2139341748600753815682359766142,261155132806010540784626818,2139339328978659500904604511366,214000090081355298722163849,261148049256180663871876237,27303343091059478244495,280502668286327467560152211,23761730499256014089364,261150115507762287208279189,143567333845580147722294597092966444188,24352170440183073254558,17931472532025100451799034669968548,2060181287704068120257170517158,17526062023222714032383129681833128,2416724939404651450613618486442,227305210361248067991776429,14929438187508089520926071361907888,33945288105393228623026,2179035627817570763241108286645,2535596211121753634608466635960,1393962747637560196879402538445858148461755,9634608017438489536647368230506760996244794558,19960307770096206695849335431408832,1290497625118956961191865082606757901642946,267204928253599367701540037,69792323650986470628712592311656961430253956902086,28041321078955369508042,287757109908769475543444685,20771623968550035493797628031806671,2535598631334360073257549311185,2535603468218824695829374119122,20771663611648611601989458031815892,261146573588835516111662297,20771623995127216659456479262944479,170161468177813165923924059079623650531,1393954106114065040293544507804626042170599,170161143768267149908631502665356946667,2367204931050850553443844566252,295005056259511152869813485,208704292347160039917571852228042337519,20771544684763355480449786313714935,18466410983133816316427000628489457990424472825,766339125169244630901430603210063214820786202408004859,2535603468218752640433017269500,34536322565486465264894,34536232504485276036352,11419342826653051267887532238575831983011671305,297429992673586770173766924,34977260795473318554894,10571756544974495465731690970282043208414932239,10571228424747192403343619699141473499823615249,2178967919116730649118830898453,4522067079435595030,34684058707055683251482,2535552680641041085551484874014,2179035627816958242905461042466,2535552680641041085551486446886,1393950783449644545547652123200559959682346,2139382852079341359376980782381,265991427100947724402306350,2535567196014765604528758205746,1393962748205616195613820747478534190673206,4449939106989616439,298632867258570470497594682,170160981439526634759410255400004005182,20771623995146403237001125813038401,20771663582629964478425108410543427,309521021757291681923476804,2535603467923100116571523132743,35124870803259837328715,2198842661361722366229431201103,20771604179638571621174652308565330,309517479477901026290969943,2535523666421370264075031686491,295012729672812405223927138,37044827386399963753829,15165454163532204073131578925150573191020293480,309517479982480116350463337,4269801719767412074,35273453658931121892716,2535588959633141468272687066481,309516888839801699788664180,93545739397189906719887605804473865118180086230391,16949894967448704271987055250708890649181695353,24351954225629182438778,20365975776477002337445484609940861,2069015164136825738992925721650736446188926,34683860315545277476225,32617572777710674947460,261155133094205713235586439,9634608012119954851776510631751860200403479946,208704292347160039917571845630972571020,33945288105411483807118,332092513103247,340888605994384,233958488471912458624851263858265599381,29856974723800044570442618959867286,281706577618392367849549207,2337443590943013993482053627288,2535598631332954807236491750815,28558900509164714169729300489088416,35274372424055123094946,28558890615315806407566541313322403,2416744296533735573023362297253,2297877871589615669211180838310,295012731618629163450248615,28558900509164714133691718383447464,3367337155829680722554127003049,17850550866327872476104103329410478,1393940811561922637386066330777558029446578,2060125674460034647933258837429,2069153403604909313644324564816467725266358,93546721076488264604156801840809511795058824621510,92082712008,28272559412813666203430626646399243247479925878895681895558241661068389847,28272559427623810949241277056460358462814448303558469832140485671636446687,201755827419449330780229701888205932122923464448321125407835088735309864381951]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2229457301325647114421464257864925977049621951069727597009212156600041954200166339952660478865427447364565932977550720945546287666824758466772179350692906911318752698130235621320737323189105725913272768981178599626748805831940898693691337049142802443082621482965090866136521688170678214785692243682128427115046732773773905067105582502134421798426977308670420380261753301560134421036234189727900074798114669565860748563581274563753567617551309615785355649103712690625190259216868946912993668942984732832080894475216789330908560838795923995038456240053442249938986691227364234281978552080217908618020964921617493299827592752496928003628613599032106972484074206709414386903030794031071557263328790044118701157571872289192252910756546447603767850059073459175211425829315725906309226619966362907556830666865815331916584158702379462686220096923466393031068430960652775990028788091204024844509757605688055457221046533953778227248961978329598335507635117724715215165235419784866337808676234121425482869911769746483988150336475552872324702462660532304970113165215220202331332697577432327283990533280244438833475190844802466373252709650967123349210961500198693049668685599675690168077071210698818478660539692401067934093524968236159363801822589978821826011357102865993138817314080670540234367820877951553813181723183975858856710878622498878618477233902086892639195058840966294199641466695197624327301538647907069973354678426506355339112328119557105408357371752356426778941916891699518496159657977909307116968482230133558744248387176172029978127839502140062761974650075898649345643773968214927610319238137406018696552612518527495932649425544591600052897637441377738412787152793809652576476883369603369177891685072254613444094146114783192865087562438795591392069735913825595174046440913561232595718788007150825746435282609233701886922025254620057258006941464984859476301062604779129083492339117371686359201618296941584948672462602358890848166824970214683078985791730128263700430518552575200987706667695431095245802985128325906777864924873659241797857747478937948268254604228632587610016495227692486708118089468340297046264491621167719753784891341048094444844266036918155427609300058287393584632046798569968502223563246843922771238629056630333105400294999195072113268771269677460277398811686764729125456327620612366328016998239631521038311391349373494904140412050475685590812559044053435251194305703310564888125173864997192437009509091686704735323947963193716630425242315283656190195765587284543999286989821260793803810223966631369744136197304350324451827748003380247621252581615562221850978232737089656361056791332369097309687753839015054624506110545009031593420579179185331534331213667691518590818648667996592281414690143798084455578648234222705460342283165988923295653339656384453219546144227710689483157985858177590679068787939373507076702856863461629588447772720560961303529784237798250628622579933542656477047169707253823850602319420393613758762296030707415183427257411943730746404098599684470382153453068641010919875855506874777533828455269657217751723765897745288268047821279955918006752256062469302915334652245214384805768778835615382538907477699625182117081108088627512034416717832128029218879437114255390780612012887761717263624288310045493628757500082914821266706252453656000346410088691832999572765097209471453483718375253469595872688959271370745938911729370021623647329792711751942397877983552947645641315638184144582224949466588954210199672318)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2060145021258005555851467173406,5709671415985387184570361218836958254500556350,766323777662349509022188151624091960906973532580753151,75730094260761244830822016936976119068847497915735387086270284,3451235226183308672337691137448508637247373382534356087542514797096954,3783433712218764044866278076411,17039163282459628611705284053396995001164509181,5709671416650001251793506869829960263312224255]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5689023153631767034374801489868603416181988153432603686686284717927027989905674282200009681221045776392907282595741436814777190755954294950381200059580240532017170510037557157752966367451286112968748054731280658779141489799554435956756481686577058236048087653070515179000691233944822415570945060959222873486061608240473365692815613523001141380238058721798582292285343917582235600096267833089025177815419435168664040210904270132239272651932046329153230809974363384904861271070518673313726994670017997613609661316656925301167632038543031752374154726880174826917487534371564979933529287052804732072669924810496314348036883638330245715364837508802252402108198131287636028163221445172885043471808003958232260397159232095266975412478028912480914773363934976410518492170065994239822117363495728526481161943348816805386091479221107136888940502361263145796105243233250678232496197566316691018364507707712954583280821163579247372804265615948614109201139634605808922675956182094311547255828272943436319981979596996610731124318065316103158142716514214681410684551844247776808536960776312263675362398919757613740714986772562413176338657038742324598983562863449714433827313584200937376715965024559036570231376189434694534507583232004425367285594233175030466615943867677229061892892715722330253695235788431184215946489506657698442521886688650159964566696063123988672648497959250338074658979062271733553140953629048997485730328056971794666606328583324756358685553170609918698170361401797548871080582172632980981860692800232750893989729527028329143310264016221002204462093780728047906130991777464573415077965212476974628480104606886457501828832975156860681199838953120233521419238545354707321964428574278212968906422346083517945229876462149642241779014458978971816441247496009658828908128096290096238415510453499613577261870627779200107750317237982734470069328221289563997693566639666796858193936149610284519967562796044015815265292390424404848438123979666783141343629183136974284329497315025251553702444313395685277156994479972370002793095080795968548391810781341092144254230748142851771517071671839557989884361074079821689805596753386122893460270479533808580451487611064631111946124212558806568413556458252178340538529354499406766114935500450204176159226590563991347531031487066088983124073495914954147933206020863200141316712051751355238453522953567445129780551591210661642732392108161371630818202374020673925539558696220795103712858234724819480559785858803246713836862586777828374224402770747610401891733610314679891791601075463522895818524579057661856421130707919162491841376536359223080289648356730458527375425570382361820402605526199311372493675359188047035245996840835932062729132108786018923084377876881809996862926577049386562988333259099549885350198978466052703907221612)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [288961460539537057539698701,1916587937562055419904715625452750540615696,28558900489821163078004112544542738,8430378666418597201213182283692141446311850006,5709671415985387214280922161235669910001889318,28558900489821163078019504096719071,227302996751809671010332897,309517479045548845933932771,12008493896337467128834206813794540,1393962748367885433997987246779476648931566,3733781919438559667073521168624,5709671416650406999043755440906961516223017201,8412652143098588672242,84416120135610193865603435252910141687,3783299521305050677263134077183,8385798955420299541721888074350252786235257102,14929616412183102225111127906201872,295012730825764712262676754,20771663611646397596335467165921560,231611788776407318281915769274237528249364045796008320302340975023447274467626,253228318989209752806616308317693292848,1862077027363117149589393518901,227304325025605711818469687,4610189620690503477140161041233108333593862301601511387453,28559227342263588813632045098971454,30992789678531565876379088396988735,11414543470511828497563837727187836570582030270867816506024722963224100803787378012503,114634502488,2188933102911955516578702471513,2436553755900015486608018256218,122302606976210525231227183333777125725,215211524946524076824605023,3763492480381300654491941319009,2535586537500866839592181182818,2416686253778423729694073827684,4209121874843481996410426241381,85080896402660028639841881043818787176,28883300220580992939569960044343657,114633650538,113022579051,102822031724,297427631382437072156176750,2476175091301586310109243388271,309521907561303985727091056,288967364398536516628853105,696978715322273238487904572326184027173235,10571250204812923044729704138868933948190634357,2337511293888632119179957645686,2060145019929479540642561929591,19960208737324494362259564620624264,2535598632218290407782499496332,3397062224620361103849827086733,1143478891931747131265361611793079270862201455909024145,2281419161134938358446809888973286359970219,20771049441046023515519247469785518,93545962393755516363233338126114548567719243690491,20771049445882908250351186981171711]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 80728442248396266476884895292613550616682135662631911003743897015442162911439967349182009972696832467530920506446684276980103021448883140846524240545503979408926876825902372059998574418978031093038258812519264263387490999251501549550809171125138687060905879091294398952229295175427914775404233563613475142525701488604040500052572628721598288698088004963907084400988650116095719925682046315573999450625353349723399494693507515611814063681958634068705078434295985175116599081799548311700640300613426888159367845403508870199911307402909257620005915800828123909383294532780949066384997772570044051163864398661443626085807278210826190345640164776672336688024324735470396087962506145513178394552589277113236392491917766439416541091952478490049122254847614879812844905718173051214511581786196024826617164705418244284574121679498111054895430501086337312985559507164132701368924187259702411060449513938015395069665078150412130071380214347660012810673042321192320621847508325005941110828992868060717858183556801280762542216877679476540409081509407027535760666174986394855373512527364384933068090341453521802147124972716014410686051305479680291835508897348730314049319397211507306593809176422844996619174130214801795008810972807148027396309791561342018461416583615922243586987295370893693846650970935839293792034836932593697060277337324986748587521989320644197943403883079214900947751366007178758606485031778412155244028601567665694942947990464533799585032904074397523513742440097535442007399444904226964701976361016425390366621800683468740032763505546273880143150312112258871207032362416843442783185596074456995576148130828915440620671316364120354358853284783185476694859308442401068574279776926093794437712475992984346346006091404210591428173251975404496311120875727643971641736671374327790187120408410368290386636346073324458963443304408519812008970767608731400633348922182968834369905395341308374784543453709869878617040650376353739596197384853113515703971795743964052385608580941236061042135931284692368159569874811641479544843165613511799583257194223884096114083304115011980878920286950088909404600084015900137729227008236139529674935327570537453701849082986840357343506369904361221731125932344427855307783071735784327634898989331886990366065105608192267354474710749491020304493601129232458797974269054468781405017262775485617947369797598847878422198432188520270159372460518964334238688133490053611021344967103783821521810225430555895986537726606451682347060755309032834742282674966959190925379921541341219772553328797114780533853389310319576007207552690705583768467658846620572150581166725507558102732522640658333065310821562218814698506607152558915084913222246677808504477234568563905062593941762125087675729033299982548619708273708920128249061450212641161090687991645812058441940967412426280108191371943000738055526518192367990870197861140200344785426335662814432116041609956425402062332241388062433283402040758112164965560976813667440794113045419939810109691168347933241681105167517)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [99064263182,3496097430124626995241842913807,37782823236946188087825,261155131941134673973359124,15745725476217110841745843048331392524960117385,263574018381736817709789858,250273620558495683493507748,2535528504485741876639500743343,309521906696472113339314881,26122913731888301880003,5531216429805414476656255416819660316411016155,362035310393234732349224360777798615268910945332938350334852051948,1682781210023308028076498731400304110451042104286522455898144524772762224559998671965767087103]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 74466944452332907468929860374443117624108033963644936664857905246033409364306274074405853700469723347568564514301211415628074084983331597846494883343506243128649545128005952729988006696475977531384277737863078376921778276706910868288349448657712207154175017899987369892022012901263162378768402346625133513395129863844906057164432013482361839884942355330165569894941885736990541697940020601956191726903233036185412543515196115140390029223547941673006091243096327481253459764837835731180796508353010370067703091941583345693583906696110384667375589242162626595482164137771515179116988660462143599180504374317347502491700407265113652648655043814127410391373774151579364140325808403107311027739927027220078124288124679589225359104444111697489704779389611592464907658102556495068796635000383365728628947761020687709262932551819983229650709168316702509162721474179060522872206817969905217891365633105551022520146181701782537622960260592437703686321986388885230750761633308070633769381980131473727252331955547904599090006523350473888329497465614701009466342307356026629973124408592388140160170762317426152316190059383893981837726997700459610792724810978662912690943081368245947724036283021944352048261622352786650874496093370486472839168549438419981915150087585460801769777430655190551022397796093995642884790270565363487878620186556296257754208543424933659493432702335603751462533154440923374031015525927358810837840781235685622447116798430095202603383935407170928730562106434104879032522657342678113804085208514647113065581000639325022114084336027056010618289752428907770241670544596754111673660456923904290399883795603525397410531454938111552129002822223150908080452484062519012658608357342663088191216180684288118599738814607198443784269255363863720721987911357967023373324962859313110072113221509643509868530649366401890439340160949815377774718684791882503258165720814123780468553032709204150526152229037393180144213904808272597060082811619685177402546263632750257726520382890663736128113140582989321097979702120885004818862709305811002508337347798319751070008288521987226862492304232406913296830435585271488515944005016600891325470893842477585765857020178000726976515152711560991047824212298890674257889428586897256772864523695919691971600937859223365461589652865911204588253979503952220206538802374194429063298756666286431499817562279927386392956304565992714037056185910995248804758480645838526612188829520696457777566971367331664499134195014422811027040193378024042546310598978623093947633502387333354963008982135587202242159558797524666175762577643641786259566217300878207488110173520304974118499965014450110575291969945679454543574431256327120011604084642785145116172044522856895101921573709274346943309876020180917450667656583370963338417958440906483595390165686200423391298677728417122065900072804373326751898168471005661777642)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [288967364488604090190803981,170157735154665437418877463789403124762,19482031767178800018464,227297536119247087384540194,48235263703332458374488178221816482599675437298847,282921259344760264836658389,253228318989209753544558128860113286358,843988009397500809119197568887322565293301,3776512047921050794838470911364626473595733571995131491585,1125505339844492758779790771401122331837159446693033275,1465890275757773586184419423636,362214186331610227965700664208880550268603426956490201,28558900489821163078034912023918042,359221030086326730847994592010048871738413616869258726,3800984080242621769537607620608887088348608435290618050039,15416493375809273989673173392963064,51427314292636830771344149157119576358634249966972697022346751]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 645429767839316614403462092710800170422179490234714738164561153104234809992847558858519557371008925943512606748237964297229121910503753457974095029046549914613816937155479206979229699743378355342244305090012811522612550631161473451413157385063489915476628773080628595410452569623907150883854967108996211690188187260713260891019078191174150187994788567874633851485567952445752071468089034454034037321767807752588582753479816549241066504461597422199769059649116363098489764734938097210698164157828666879745042480526438422563737131124082788486613602101226065130048206128373177715681561693559016997129715753903530663012597365221776815144758736261575761893660567062262137041284619376600470643563262568741962403510763191232145810123191445850461451267119347507174409514931450436340336531060184612956655397015480286834964372652188470320908423922793700688742057107418213353822791424682292488724811658241857037297046988942479920013936746310596736190833710261700395256143347240851358055841692287081962808273972237563951263601512042458991107910759621100965725101965418054867370401915120063434252182095896783294278336134957293264090197494661081280589840632095796633506649937745909085400758657575251012490761537808871857631584984171408028236079514253819211100074164520795976479256109852254717380782678063434729977473312146598018306932944482136357356479955964574558319021011446703094321966482847716505776962734469309609086993198048666343874550387116285070228248034880741279480868142120539110917366299433993785140578079746394837513241225604260689176448585486097663961631357948420539529215862691534253676697192656194154482893209023817021166216857144041700528492620097393731260246487898909291720317299953831359515194761247588830009344277183765272247429621215662785118546661327507378280261696690460672251751168235181377445562916020570687403931597436406459690070627001402843124922945910300031743947506229805022917450079764372800096992649184183714869446665155724883013623083506134297802111691836211510042574738079627008196024602664271437905169425574907693180849827306213056601669764315052779055814496849071569021967014368442804631365752475429072077313009648655791287242048602312977596826002280817489996519320842705407443228607485416143866055872332323743799657167649152264139809993784340892177649347584176448228379978249347453477089427204534196066102340623376522273925654910468843397861619598827180787708325710332234001618863139626455440810427601240507045053425092436029337319389304387268293129974929706013854942212670874478102003061230690750486845152486404044525119221066332072782902305017540923493032227021508374484945755576488042125881808337068768194893827717827955100332744803738824771648435490149470141219534355087341364050700498015913761496770340281653004908974843497488994565154715062090456376301931590952032125)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3773388737842498116878146025164,84416120135610191061536125089752266467,5174235712618037765172189425162026242338830053,2297853678904484611162687846119,5397411958614230737807041107183770147375134441,46042654386398972118692567930575599047905020327658,28558900489821163023960917016098539,2188925842863928054217504732909,295009779274655323624322803,212686865177167964631703054566921123574,309516889110017677432469239,261155132914114527249053432,297427630913871382464182010,16949568225922994958217794577350031076420761342,1862074615857860480610784917309,46773226630297523736295732088727507234051339171703,47139003643640498376474657732680550742497998518139,170158709047117440191325819968521385854,3783299521305122719465619830655,5174295616271509806083375644582908366487664623,28558900489821163060016111441393650,28558900489821163078034907997386739,27155877354625513437175,233955243335930953367348563525986170876,17525824297635235219383909435881469,70713120971153596562559387897305475958055201958970253938046975]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 34635910650906237939782355940814258313648505946458008818588216203796481627174925254130033947702589890078308688187356337906784046970460710130079361570381110131879655715326762353846482784911185503035637158549646701426093473262817017932128288107748793277272481228416338258580241098367344114101914383659298839434758340000204038414334571148922419522108170488635648001621359638646315060753070124926989485897459287979764302955552463749915041466740856250470762782443328403912444583122362405542263137295165027917384453610428075823858593427423562081260777401915629041259228884914192966175085541784880467298049476567732569685071420376955878132130785116504482764086721403500034091535069058100194219219170687005676440471704119020855909723355558292224943297949064110602745455777312653252482964784914726281700356410035043289973198836697944875524570214755323636420925374765816772678910421138737251845593242467016048209361003057496516852772695748926205491925565831359810202062142786707283863004353902597868646711149040750664023367417805196486690484238735369688728639956875064282934839803337260358816884360645956182333041966486992364329464751506480883419903338786876194209442816913536273516614081379409462276390176037137952738259503141881034791018065938603602271505364011520106439787905428895665690183507509505051703900530719210931703189839842771954817629369036718014201728953225217717783316521588205265973796697670088246854087388269459279694361039254642491482201371716018812207792858056057024167765909395498430852214468168202857191343126970722246516172860946744922326810387927007959695188099583660264603258406730682136613311085351924694995174046475995648296465908365614752329147665907047902795332962983196530070094453436601085334394637524326838321841923313626880234568297553538695186688291604476798721656560902672184530359679734872619426658265481986403344807318560169782295902771789276544135645566473308588071644559605449469830445033973931472603672919969665958620717064872438187704993343175715467579658449925815841015649285514538291090643362582422764669158023705603856707468196019764782704825830766193465275495548638194618122438464484885999721675818521544334714529967600071017464568767884492478534652174599287504782520492536015956872623328023855636836731589138474374272465324411772648080531885983753547689650680354045450805700981392621157241456262449728540183642445588494246540921839761754800870444359690166824493713001164922731489112808919471962100744057854659146315895838212995289957773427630205092911789570417351174080138642343010908145906669123878512985281822286826181241997825358898902869513955200966932063087845497776731928479311272261965248606820299952114841212747571170590225635787894753704320935456532043555565837621516816275108229873702539783118556802581758708422273096865668769730003155432089081859161057234567516338194378534183039867222665021)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [631620569819937555397285202866662927874102,1862084287411306759111644624954,28559227343473400076962212332156987,28558900526089675608296515554818125,383169562316939870749730877199037119381184643211049104,17850540996659252407963183596746898,3451228640146630889055723849974229680383480347193023161943830666197152,146231631844632595875175642670782003362,11419250258548051806451735543653071702133880999,343941590068181570745804934280398732522063902487191212256108525766,95842646215,9679176835411171119644632212134686800340465868,19229903306032594525466783772096718,135591316833763334302910348138618861801,658863766345693705949001741010332718381296,45311725052878916543903811567836163420316164995351,1023675710514405512932405553099498145331486,27748544975168081707646068865153312,47610541973859074294688137860721351383328073499750390406101368,27747218061667197401476,11463263673881595283715845865686753212476832148,335708442802237252287719295500905681326466168525899974852213258675,20770772142470139824442782507383236,170156112898653103745347337465875020240,288959394504172196780882385,2367161405736433252528250468818,766334008129285576809480287614196562318130034286049756,170161143778169461150926210684360341982,170151406745724802009860505818658388453,15543174381972979279888527165928180161665065967838189916357490816525719239660759726584,28272869501571703781560230091474382073791779703379588573334990498911042047]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 39228327086005691518609275457546713444649248223557133722033513999269054707853142033753969406558038387894898606209536777129964259519475872756271526984827049896413508905080168799130521353817542287638943670251370586257202331028839629331861215874084856322224203488893938425182451667911886844239208699664947536962770705605664270803797510809183364959756749808322299572247901699644591692110399677968134627110160084615396936455585068025691825460622815871399070493575592268787606444675798118578702073034072670505693475283830975700399209272280939131792297182893568464438344035187043174437527196582799469686798536071051722557735845158747095551309861363832037492277565409064709062392278658736975595882775950849330799061144553342459663512597011740029680225412740752180230635187703244027164791536422182398339403837617840474804013643365460477195537066077880063631929597565887221207187332944450513106334905079683950295811892165181674410196716080720710893852529829287374358980805382561450436584080583447002004229183642171864321823018677218148775698198856321862153396444525011294454815128426764666446095493024623256135916084803836648865433629777422160982323968514975901029914817019292466116338613525390443895637944948335843806175543946057069326615279531876052701549548093294252033030097126725707957768421660189177665515992056536905377617535526799818919463260177940792155779991977383234572441197732182917965961788157497535543909697916981809129119239894520681684030935711292477097965331454875430255186411902109173357746375894959046688628788196776840960640936709994184917798883578207202732265554193678647680143848202660325206086220894449798274417598902763093821272455689891294698204996347678935204661341360983945599063543603529186291061100472654337615021059098758951541394542922167944961525870276949550233073964673470910997557596725905838977085536192603220751614251794663191834021392725174396075339560280177036085292768867168965399015336531006306225230478879482572100348625732639104257359059844675519466341460263734343091389222939890290209014750694691503150537835355526696234398266239862635973007922891268782921939695135080609002857342011704295772762269616245341399585019472681861682753195870063316578797367290096168931678481594293191754801802446626088809311292485983706051555555919295938869129561634293551729327539714529349969618366929697351037706619864997373806059841921313372821544336799940644755297380380001760749444522729645269493267557788793939284085157002985593006321491070261500868312416392527750939033430492485888177418907948884923373060848918592864083312594542515098602019735239265795265381724923890927348346160033586879855033216933979698780865600062957647851961550596634518120957811384151117765207127146194259995178501981873161635619795107728055698578104558232650721688297192816105280169840704628276025598598683224854846927363169189261634214248314921684965)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [347241101120523829230417790674432478244440345382795870,30506011840789780536712614140754528,1125484878598530002393701526003538914682619600655235787,106350248156689607299379294258108054245,93545204495116424505623576088810207711226218953460,25513108711219688105582259206178260468030447505845431329930008,18012364437589522808855196717824794,309521317247553995839912732,83751181530008212172321735553003174695,2070073923553399467178153261868,421299389349075267984132935474863579123764506285719335492242914107,4197832094177278810,10571832766230843990059566651086837385635740516,309521907597321788165471078,386718883310033794921322329166502639992145613743801048079299918738,20771505051339579931934955896978328,29856974733472189069180194777512857,3644784427818549221701916834714,134469569977220532463045815274796621343597138557855,365326319507874150913117960889995047736509154485919086826014424059,127328288036357832551918989149789453925806885853115552659433694896385551558817969282333695]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 27085946354902041846453809343134219352603098042368760773998707954839921595907729839386544220200783664790114958172304797796282227823436269855251676763165913007828944126657675819093342270730568114317501145555096099229768354261960867242157519041182155062402611548514740923752427426650042732650036051549495851149722635626357980472723698947387415018005324703681340467284495016210653076030303575078752890343107084549245069425534282702828418441175829282090793026378523370091621091942119605284597630709184909965712805791767684730536291179400968000232547267797298546613652035371255263351168447202701664931639698297970226904196742565025044259557525358397218721231245237900597379952149647386456097419358828640521771043596715147168048585856234485854293227416963375279506318900700537240068733438182394935824832988773438192114162993840368617884997011370500140249042482677844016046872229452464846767110495911493600474798780372835882571477031506326568466697255288317937318116071738481623327394197873646058666164274841502365968817105013996094319227354375667351457318050638090130560710682151417125837256631148641428812034893362851516790881917616571940026562796093342075674408887178672043293339205510648558110083569439212722850987702288129939487810761209969595801905832392822726779800469694939984736953097423408855434356899257061180180029730330147510828949732778831904105355392824359594680548413451724003375329036389780432722778218128444354690599461319275319976105729873178988229498944250137171494695750373610575711259841479097418787142474573102338232615537930162903888085530838638710479908590493962990850827490404056777510521458747495706990801627637344541226985445822679844435912344030981695804832492222365446623379661690853655306303824606748924642119793364313334610439615942238528798348043876888808959149794682735237003547138207940096399423415309812527007734531022377063323656039168822154940976584753535091552597734392473577785269024488465406054801119949526626469585014524224461074126420924690957786154801163566950058717842120214975249290823780335410940363148990474120266460514062615619985437030563821954891081264455398655427793102041996369186651624021487970903084949775908331776531854263789838821804984520969062310792628020178757391341244769337861118328422026934999537001984845187644634597328308884805871326559715892929824420767323107892390304235034658517051477387716422841225079020501559970245482591566934527676951265695611018274159495658922288713172245920262216794032775544552765343625188443083788880754000704284758767414725428758953385992374870436785536125827494052920588623824436111266225744287263189195687188130520588508646412917315990322732175855858713767655302784335621484373962053146959735365916198708417040602626437696546365460096175045760532609823490707729787721137804376625823960549455925186399622120560649126576970799460877201782598475466109)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [27586226269962689858565979924741165,236621487644028318372981568469512666200,29075095441968912055385,162184964378315542895138662998074637402,309521317193497604560927835,347241101120523829230417741154410989100603047615708305,227305210901653616742775955,309521317193286483294436586,28558900489821163023976308568276203,5688997635963559656038861751375629500088668966519076306228,84775302320069925134352934378095560781051101756737,5689174233956457098111538126114287068504755407351278517573,93546988576486450954930387053509363926747887320418,93547256490364370028778215140838563261353988603235,11195975963372460315880752048850093076843642236,34643504541972847946087474830392731,359221030041725240450933345728186361012722726670482943]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 940939690609395101448681825258615326609642300506140599165279860843773185235330924188355750564570964940876604788815562832828060159647396796242929479305941193593792302780925564244777628785667435007876287014057853465565909913495160440090738743373075775147020881811722317036311490974970837207191374899413649775869514323555295039492575845156785714277155912269832613297233365746475819509438901190206992650496246845552975702512275623935921040894639368029529179315546402030634292178663330887561462892762805547505133048795885504880233800877279526942509888366920898193071061030996330543026388552693472886463797199851227960998277619798271824103746680920837069362336892584312541837500726317114231316399281553052818917920108031003957863750291350235434931541723139865813163540314774632623470648108161623325704962052043813215280071035271465623203545215987813981414040701014524198633349373309080342342540030458326590173312566876927432931351073636256038022669183477390951585959877656029772754497327028650387545656863379230207440276660864090074831592912380410831206655527835591391770888503813129863351828857931491263785745441715951110539802513842732539696606552857262593661386683674585922113803325446032251618573892927756587085936224128183529716462421705531378297490355258627816531396556085239369054791577801336157642444093492421190202997632691750572397414330084921141392034486612094075332669868858194253701909149709920100296851622450313593426892027341329642648535938832307183712784044327711796929486455699834225486524566435442071605960589559448171934943531864119288166687828949447735559494699655708187424555369806933169802097481010735390563788165542108875407407567491758085845488331713740377927280621792160626340905391505138317321091287989224447539920260683264638827261676683680275679079607003247983624811096573241922270372331186746682294880234590334485992210778502848387940821538738765531579903773548694804944160820485295277528804352580123373712926764385048471964029299022129021755555752584779739083502211747744499025190660540339183791484713417574038202519151034230482798059865881700651761793621955461863075412201015865355755837321706484689181440631095631469377705245952897583509088064512467977134473022144281522528724498029014856269848072625287193984603032675995213765773683077529808869055584438303555860355308153512258185692342368130474465522208885545530053823992750032158965901559862029400164846962140931885821742785030857035276456637160107591986969113070946601426975593486012795380388417113371137396275215570373957816439131191801520911571742974137477550768576222112603455651016977328526965797675779195009906912006679678965316763747464797386762085901238621700603410883588259945925779589096569516736043032270195515767405918505202459007489239822553551475585458744691048325915588915422846170633062219991971175281206670336)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20771663541514236550072381660642821,20771663597138697861373962836721179,2832589371556780384488814099996,309521907597427358463639069,413485543209087237142265382,3644784427818549212905823813160,3367337155829698736951294279334,25475964356764217491936660864548549,30830530401702795198805484865240779,1862147413749195516107245573081217633107668,347239639306561726020162874363490541242301389478608631,25513206790932841708507090929646333642444078340082687522946841,478947244171872807510179207224304265982936720591077203,3089882204037086678447584464666901112326887814448204529546,3089858250024938592737904194608449730736403701019575893982,25923881374953515334392336666346537101437550130278382480670542905524372902394326466559]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 51611226518922977119458298900105933976354948908588980444752336105157310832760528277655258121956813043277170555309603056015063557539939336051486416654848250733398183805722997899562234879279236249403474445220464237266076786821283116815265223697967909519619875298834699300176028999135317845159818584225070491584886113556159198734682039779316347550449986905381965442722294239744925717994171680611084041844707502696580620319946109878425034910419727276993221234187141436612951096812480251727670915148575051585428659425530239961082939730173138725643237790897286600599726085121418168832072914206944995336297027396814451767985657175925880671782441483726653419434697750385799822290358961924273854797814220490858600912591757725305490457095234034504823383877694169333220533314318705036216594745636820224768005812045902753527530976536427697927036498614198630424691091212886476004171164362848514650413562558249955011800718660946395158396147420909417853764775414639506487687546356325144584961167742210576509466168677772187725443109691598596502022196065758282031028720434003091095502467044939569263396868175872542207090831726346862493721081685638126530014950438374978031554685685847742573560163005479293570368662340714301137256913412144774917155853948497127163855325555191121952568099193894032262241547661041964479883743627337615395876045525259612768075226170119478180059106941715939545969032595077252671150485403536574312117836818256006478776961302377980244205292848221370079231087372252963720622379961305962008451768652702761056947639898912072574948781293780909665028435391542901663169751986959721297503429913701684771541780760692432949302828141224520809331472672045130918624952630587236866604155547161157847439098514491931843875437685608076130000825911907250465340573025368821531625361819112676386682957759673399220808209213202750119619846189490860151228714672560327471602614084465939554661794946860865682637180560209798521609960100143274976528426489842187114608541361115514225633768723289354371325725844913126323264758950963834707518910904549100443542640094455513513135219328388433637138143433104186805740774683670988511924779947754205235369992245179223405998802900848469224507263784777582022497157693966583607986857582460151677533134760810696966936546002079830426871169976918620439836829454258719722777682525603457449593653894699172008061830399941351524499790309270887526446320946391996176696043350973587392737665857259127098317117787331344485280601631362856232460596600994389315939186222725852918801421620663737608710609953799936681876180172561585939891309473342241334398367458795383932027339907294841443581555208785401479305314997074417591754149527696723299279538716075773546022245445835503843364150103275039124603539230003565280995465100049353099679261727154889492122232345335923532518703398401333718307881185772114101974530638644184264482)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [42387651282539273195761239832646102080744908701726,2416739460829466498525267509292,28558900526089675536221329330585646,11419310161540560920952526444180803385414959153,2535598632220308038011507196075,380173117737508516671607602905364177108993790666391724,10061125052635147214813601842741424,3114399139535275321720499137808108684948766789737250341117,696978715322273232442685178436080498786581,3114402132690628575409675618954646087896391045087098356144,3387157494051966757516339888581,28272518939974534495375242338760128317388736139735048645425569821608165887]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 953111473755590497830636454497367048601477719306279439040740975106651776620442748289615264294058253855020698480077353574076487496854736346904764002827127119864403472207933447749574286585057929580932841412564406787265235108620264561435180066763457307012023290325402155519226887309054477760324867168303671589255501273506196112597496215986904027329625458287484821453566429567189257865218106120833814402577434692323662147337644121670472843131592783125210980035057804982969100207450409619236639203218832144578750950062429985078545407380239534018867678962538791519470140217403672221262260938001803384361456746607294409238861930040747700209014788732454909084733711188995138114042832549046505974757810212182386038292369763796792606126194064615774400761468806472120261566484488320620195819565812008687268360249623801910102234414183543511229189294866751496223448043421592348195065589978640157367983302849576086022986840046232973591976507831971952367017487802740282249719576042954365591642733438867856479417096992228092047960745943491866062024982756439586158416359408079769495933084725435587075156055671883676621971995565208662544874917373163131716459172587639208272459555397186805780842382557906080987879468028720769941950975349948678620908367655639606712335312267847125846140012763030250919589702484823518719064449255347452542835103318750660203094775715612707534384091739387282642557196283132513781137144634816991109064313628945214397699408928971316709041722981309520854004710116541832683542132758756094074306744147274184205258442575988766627223485873135332920403786033931635848903550513414080340924446795181660562700897908250146484500403752316898993282714425591966164004919990671545028448450607249346503436725420700994671800520232128586995023091834435585051936072955671445236201710824944453268455567368328762357452169924918990524137847729464111349323336495050060451515268502357343332124780960705634989796205273181013979744766563281045784819395044924000675983015483437160383104955296231249665633861442717588004731679712815455431282392839026629720498955654961275216945626211744336728646276272889238633189162224266834979899873425765490224328916954539279723887191064912003334889687482574237237690584806684925725309020923546511453434628670409960174613339242232253850095957697537487835157868942250599583029238339217981805627511927727198373336202064860970220639083091160069363946718006078877833248032503541083545877897067270134655668396561596484625752209449584160253241128643192632912713994086966317738642982270069086948446271476570222951897992130146276869674741831197349307757022797871326034695728724547537470500971875117717085943972603946262991045993819688220693250236718620903014090320186258524699404968778370712040660178461226482592242162393125942021862836502159143610861555345745486509308093060206663701181)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [144231542195280534395630971005241442909,17606389428134830858841669923029602,380173117202176293043903224830035625985914859562779317,93545918293216596827508197420268712624887538696887,5575817930838815084378341715347453040894034627,23855253027949824484880410660563131345396684952361105669717916611370336967,380174580086574165118689485968554187752651183826191108,265987294922151439010513669,691536856232048346562072438830242864874248,30830520495764186554722439661011726,36454765969963087643408,388386284457894010712829241262725012732876246637575702495195874074,170160332115212391907878313500628927268,237276609157276134076090985359933588261,84415795567535306351844551099689780010,2179035620733156281831045219155,4060590835221856577763650650968,3763491271455481086040643912538,709424226572345303611722461531335679916024064989774756,309519841453954113461601189,3109858921119466423308212683686,78347302953164131860394493694822917392048900392183908998431659,29074789135630457389996,76536211441173128655812187823327621878752834499418740543603670,249913767681111685130969939924113605593,2178967913803419855137935213532,17850105160760309445463618707538910,309517479838261557001700319,285338961932618752630604769,14758548305830533284836,1254931537477452978884834389938193459830413563552280891948602661645492474639043524112037757951]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 52921164000481306696432569237080504612822195038821005339015037818418704693601684758158732675967641477587371927065651323070667524801109533609404354596014361245350820568467980847477979091335095760986014957885677792076939683950521603095352183576576031750216764139523249477329739110109650224781481405874870138892305376954538016891136122330126743716549870908933422545011509262221718706980733430802130911763003715164341456493262045442775990813457119729805640173058865413411780238443307230896786161694220204997476432808978962601776753541768310976495203224697280866011527508735053573087408624918758888748087848083061528022119422237356899916041294024550968519524730735640713103702319123440851462044792896540551741139831430186649277918267637809480236283976663731457136084231444561935446113319418960469230860872925636730672643842532352644052517750004044863177520065353897624266200877205958840344864542800157955096107994307465856293133130896978330224846683324634868301388655341286367641137478766123327940229344197997095002033777010993162374717483291041186103073863736533353172028938746058745926165367092915290959582677260446494365804917348841249138761325690488275280011584897718587819458712404781370244336880256228990366870670609673695724965185293139010192880692561811936979714689327623349654558179391381476139028199247951235968555606776503509039159633238193039069834156546191206518766587068838749802750391915105265709320619265385986517903157658224008160246535936613848905117439208525999386816207782336284046999938540141660001727667036847201020509282015690867067273184982013836642483489345319689825540227117007240861289843472435863998293649352528711325280490840915142465317537413588685916604890407522706388262051209752553089780251418954013780085630507494307291560079907885782548628901291857872075377066193434092469728316020613791656206184403114015157583310099313305865260863228693972918510808556485022403399714178014610267592913396997793696392174857460944039689190396803074998830850906926123550736141053190788593491921090047240177607635144882562169952200666675026787835480380847896738158535001361145286029182685280988976350249298177391597861215580120666387665707012239769399805935148689754124390520090799283980442355298601593953971544144361821350475792286451391514224483440393300136513674472482477428049216624237233217372093124179143696107874507643519217561963333630656281632512880387762304652230492387925929362953750093323331117911736460713134476233926246320161032810538454550374650518326786826715555031893128185440305808774371645549879005931333542264724046926794609708332573189954392738458990173977932512847534501878901288989631183410055271912314356961561551278598606956255310763937292166748547907088540325711299032280056713919575591758602020252330762785913996261291840113405550105665921467757215283336981939041578882189358096157911630740139907001159594149185987272489713444)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [46407851220968785690732166837092967506151010255904,1393962748367875472442148667154574142260261,45311724992970608502079403212555755241409060848749,309521317301526822622413973,17850590534816694935412564659422535,68695751190265055193338360536016283555903981536680,309521317193427235816752553,51427706689296137530251206757571229835543079116800985058133422,649560389024257834220826121529673230242051499827447221,5713792937102567130153537504644143360273448397882868254137,421293362497408426316198513511114151742178724515841471829861057979,613653120404279233559023647207062190850235547397965299,195422343219337684869584281830063103012776239403148469584106563474505270445567]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 17700085069485247301133374104840094974916500157394821615535567926655293412697596482706429093958629474272683531188537603697308469177559862141337885910144019389186555110176616611271041881727357406964077076290896288523526164466894337428780500539077066827346278481691161327296971593492613877937179640479600927797898023390376203571136272160641296755293196878967848856741368649828693444842387156792271649770399641826265156621353254420573283851241256939928502535556570498514157363587127919959894452074637327424556635500965054230506389328897209806931902268968057526862661555520361485112961374240611711193554708005243941877523250220730046761686426729257923578427717669886655257764588038530803312858913409746483780753752269779941232741998568262578755456877536340799714080465154367896438767460839328728806599381703030663006695624817525467994228877405345361130506391359188448649759117967743710876208502910817329582429022013242480234992847651495199460734245830779912448905477910980927723190017833867913993562361044378695016418221483289790697860723150184799239328779791938853691643961809454997303769197078541072873196202324673215600626344134454941399199431474724897440403576874520060807063827912437424422803072389155093634293026804097665254406117662922794102160420909509652422954859652606522748335942584457753781702960190073817245125971966764240622123536571773882585101350948048112221836668258020737738932051003770757838558572521560634806509948134054347617539886554830051121881034345478359571023304977503893989429437459318728116400249559765910906597919654622073892120732602660209748567248455781277062509946003185116917630267957934098686448675027108585912696775104932392990499879569925971607281844388861712729901270428355628083698523051288432482256409140464891768079268699433860305751520848510299187062741104852810177856057216173620834472937867804356233012576417253325227074318275525745163766937520291762030004036674898181692852335947179120356628398199368590886689001267026512413774939742841047328889564924106342663852471317110541889610566882227990039343048518210834951262648433097907925690715030974160704005971329183674409562880714066020812854932849916949408063441078603901937596811858218831907219585077972551789555811760345768372977989484991459179487935949208406299192775573984350289208319364216808418975961242899376153752728931365893784327118686224290396417278090737354205073164020342578002997117871098475340676650776344707959981605955545866362143455514019427363442052775421261378325671617894888384718975924150872509597044314773743234793352292198168785957848396228275969008585189156092708648796276733989210762910267271550837857246106098705199736830831292909638552221040373861615639396332225105384249147629490645632457264649563092434786137697567810066387079299390921039537681440428769775395606160)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [284130922385447976535475778,34388009956583444465220,2965951248857063851427601372626646138555086301475530465784409583404667,20771623995141681014752196869375612,17850679612090334842163211281516213,5174235712618037765173398350981632075152017167,20771544740387521481586836091717397,19482031696802539783958,2139382847946568092348486043417,696981373615817339214071695524770775615258,2535586541190810320817108829979,33589205502847464287865035117545244,1285044473919315515213890987942162798757665,309515708374264179492046627,2535569614457565370476894111524,1197932184255255158832721918733616949151526,30830530399283615249898735058962231,9817567764243519634663350095857464,20771524916418241695876078283933499,3733781919733707576651456399164,2060145019929353439854069303106,222456519205638648858429294,1198433564971132767903240701846,45677100402303334231679844442223969833620811139055,285335421148453955318237169,1938453072505124126963317885601132298520562,1938453072505124126963317885601134714439667,83968790560857883665128205353010952274606923972343530946840573,198285677884097350955354110,83968790560857882594474652449606176427397313421112364182816767]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 25040168309936630576386332742789904874540780420772827402792978882054536127045439909307619617039705261880343026703359192083695392356567580487886041943256095777549980042813799513677931975590910640409645715060871172710935794110084178725359861209460379903616411508037600314613269035899757254704165057403757366437964022741521586372641095453745244842391354642613420485597930419030903857120553415366602539548563678396544187783422538295349127797045537346651355506825324055233719291692589068107966138888090183955913921548789914131922301225793385443767142605805432525532033462923110936992265440127749041635034431430417710102636480385241910629784835854319035844101744037418269460135277414059445679380558465664134348293938835259895774044380858228070409961958429159431901060093995649000833961116932739500722750313659167859682103406117749031981835098605107458528975838414352541754913706913413907005046161924802658975092395501890159988563568156470497480599867416993103533304086771578275218524157973511629151212693477804055752069734944407520407597444332247304678415952473165650684569638109632900907772191898336577928215185258847519919754232878316299135494216184425234872679124138649345186068028808083886149603429369955116841099349394549252103920410414519764741978135901582324508618710979884665360734693119821279096721673927984515831433166304228750699022565497971325321683442461499142389606303056432471830387565368931272704461890743474377817165244102620011442245581701340662735513776645775105743505323200452556424043411090465711468929372501387402724115670685153911766382163428336453192582163529782343272768722226543314943972835611857394108607371144207112200531405974826203581811746851804106873487026208913238426083848799502684349118651913091440588812483887267407825224685869810294224506758123666988256561556159650580743794145685408752511766588536488237210554143743043617590123308839919193120909412471888919385383049038181052413467068521865353048470229423727199036600912475895409515000740000900846174591053895682521656682711186309885999817702235266350811685052186703493140378567682439850122204254336650449938644458272910406314319723152417263292013838147553315588531368087366014017600705436356173935338599612133373870490241891006358555525978903261035415977626764394478368256407815403132712451859362027847062974012617173236507248910093358548657259894874700598250627543764339777170779117293095516011016262494433579552545827969105273737276896606453436025210874957773362481940877680835505540280381284940334536293158619163296529304808035973803144981109215663131200035482734017551698798525802849142841686185979228559305210771866345741968572730583761586501238141131190461255849639708119255054206066507071730826871980692568539424050542522721787823868496354896335932460248961034848365456868590521979438729803480217055435287323802789227294457283386478780638161303321603971521303099422492188120976673113027741172874642857124)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [124961793134527297363079825343017142305,3367337155829680722554127009857,3773381488715303467118207027268,2535598632220019807639113582661,76536456906850493593006364155505747831083908448254017940342977,114739297513915163111393139788377184343267873048817,9342467005387838547339249367059492983906260269187111438596,374188269380104912348284300249798163281065791881595221,374188269380213802705699000558106443155443957709261192,374188269380066786765808421569785959744884566867429799,2307751163739633055309863340456,2535598623364970281461831846313,562758883690670624112386912214480440993368093263251947,127328227187079399487756532369611243720195955790658794821443019053399445052645213718825471]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1217974912336619021310466808286094061285329570694087145409770260111373994904404734668466622414940049221388540022395038433825969672086952243728147619599146817189295159662209836412448137344814256449984609970012346719007827039313542667953498428712060826077324973374365420822301784972424343491676657859458473895525987680608624355161820931595440168351526452583462939806045461898918475232278509966051516430746981048902973693313721275401772047601285920932672098482562240864889259039348527009940556371577842919537468049025788676306179463573544600377848474010603570739702120602946308048286957956151299294985075622117959697244327931020592766537084883860288429377226764691532895904758512976232022747196461265165313034810543311383052188433770022801300652828831524185104441527264466854864483669782903763684107461365340343326446130617961385982315363885305551954673843329949489612612640688441236995435499719022554785330901246514082610483221329669513592215394409582017444735344003250493645857638986078338241500384122934175902543509141880725587217498004947057056704510894670492912122500386250790195129196773081089717598089178445626035555308607110866177234106735371951610031882804325109222542379798776178585040511131303510403294547125345546498586373100828434755956685775328277122493624756362549235195309087277075112343904450490715584674412219752275841998548022922831956288926281561487744525301474969210283941214574176788616806804806660660269555669279587504821803464144322008025027483807942095636426331018017866113401825442288757377634421646277824766231535580382454819164137560922642582980607920441705565502868422837654973326135576700478607143040590396521965602942198089431009787206221105145082700274885354597950597170295963446180443164995352974798727727693548211046620185466603895702783796332826611694573506367485261406729461995022080309034577183048259992112071629146513282203718210711862823872880160325205279033707949357643358117572952263471282041857751693043251459707585588725436133143324821029027532291299046683139086242414616903759374838910663046115936793744224374831242554176238445092102053970247540767657722081597436807302512794529295141583198606288531826445817352822626729021255161620146413794598696086312737207368031784463398632553185552197950332052775385569177848645677936911086198852125927771592456568940930371109115120874662331281003324187238472707228553777273207560556292971503554887911338663751682205171132344389854310633772323122009576660787571521093057642868548195361580725108281133854254573422354173921826475201530615229643122221896866935756253980830731918842140927917932685187404727989047001688638439823518803318495546678926739388042077205652091321518956123572756684844884977173303006641415012396089477173647513674513842584208323369567083850672436143498581752110356983244877644505985685512152617678861573255433089204)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [34388009956585592343138,30830520495764186554687263879350883,3783299521305050683860203850340,5575817920203043729447061086515481689004296984,421286130565233097545750585111792755062220070461052075278644923164,680645826161727565198400144518654738713378,500954136062493824407581913666524193278798,208704292347160042721549024419094907787,69792323650982480267140126902794356066846771923864,5321210680604259420673278669014746726705682648539408747422,4683692535604049655596206305720218106320287173711030242258,20771326824241697713866615808117719,5174273840196140836217252664178941299060689884,3948082700077516115126536060572866526735837294031249460193,231608696389643102160214600650021620241836005788216051602927956650358718712812,127327862944076419819311811898108983640017369216484417995471240793411205735416447464229887]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1179493223835183510873479157260553781164640833040343087662395030156352939629028567719061644031234562687281395621519185936728979317407969881425389458083481869942643855031773034922312665097710926364388644531741769548847671106350139600876794951190514641869615231348789245438790968677976094867640582682607600282792893886922163367396290272616587712617137706507178074654469479724975061044852040118335168742448119766790811139378611332123238890981539941941392581538067817635650781885883704444381277589106058044984940132735649390734355906879874169637779229748215594680193384320813925216647861059433668934348138874904076233272353982002529275208118896013654697550944635142556122232795916871366679092263658878049910478277552458957663876847857352082181207609617348315208076461515271419764488048805480679120915534187924430847241332360276586263347623831099939821598452515835940497385529993964321933486895922879535610234327088323525101616113370504840867475566632897705913122688116102397467390459642814821647287112105132334951329313067165861653948792045624038853610526825377199962232697016882731180458305762396907951287795353427206060061327488338933156274424643381121365170208998349524763424143985812625245588126103231754857434417511499004388351139277847028559494279080915302264619450403404089330849377589672898538380422781394463428983527963458150066938778189125540430411277753655539868386182750797802988897949307558985689352503174632636199598988457962705619323633254038975705561821290369453296210273544652214449283522849246173428117280836686850836987727602912039489239699882738190752479446133951394152200938603734437093050986602239006028578145065393523267932827890473134053173564423353604347206550475159744258605758678212139124408352129296231707970824862898603899915584025915019492070140447918481342327264829825941090693390013629745781385758115458441068732682032075247423494568773616004826353505659265212597695267105237628263911856690754010648084136477087553863803883404442338835267474147680102036868587438367064283339760793563751374556198237312410277216706096742279966844093031707573675333476843190423174470562790396965122201228521822866276535639897046427829501247540522292617567346696450639823434157221893809370555496535820804027874730774641300805860025657854612366353522798704804187640846177095770664779798201691783135890304988190098446582785827365941093441312467490118082930639611793442792812625667327473792510390941905657045915400483265326720802100331293485256075108384632436327873186461868131750190082077908342424397710710456653582738156519651886023497327375120877923990110120692366978103537184825399189170579110158613396525756392254129084102049580912201616486230735094226855100350656196349842401901594535632317647111237633661517227835775907461080198021721956045113800578097097275346737883886725770915945419540835396)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [47139003649085016247199769627780513636179392449633,23041728506159402168703226862947446,230923427017410153710210167,19797929626853561205993386574236818,28558900489821163078034898870520996,23041778062447780691442246074551464,625328694986399882200406112560146166451483914755610195387203833017,421286129314605985796067201196579326253829873597898605463937338557,2535530924109403565029295934692,2480520806157041089337475362798185985945521824182829576199056917122286,5709671412662073766573910312643140257355255030,233957190397697824917944151030761278745,2608730651602999598327928245808226498392697821982658305379723448489139902402383135,79292039670364880447680835947538740068609908395319,18824235340775347997534425465769278,265995558306801545015479617,374188634755536023145496791232667998326689741960498539,5575817925521659504330163072023876540887059820,696981374021653712680776631060791145680242,3065353295917351117955421518181393093720811276153056251329,3065353295917351101613227193767668476015740742895089077716,18824215495042599661584784279752153,12282870748671242771786415701406384923641984344939594007304218903616004202564659463606424486661607,205712377447669272876753858765610390652047182695817880900968500735]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1495356579658372393049706759262358276365321787367202014469477584558327550802320503986534271167361116824835172554079956459651584595861023398347405455493987232200911447416013270443771089338029344529345554974409902488860545163175424552475337604376487803398120830006487547970347039306152724617570655908073138656062342454211635667821911475774651787420675204725525141345435672089431130617771621853282253518140518659859402326426780589833111485600600006149903293191980497621339520763046263653566021091818104556806726509839655657429827804631104232941215856786534904958649950307544557597930256776865155922247616242003195167406099768593844287881663178860155517465014730561432755062819830408443791690422547641720691058730476243025674309612265048313838440578440446387413684691295893305296274953141439953366993679908938960162882134499971805187602471380863228552529392690477425465099906643689012832402882658810550861071181520040010876009178178529765137280011629711537080290968436589151007049944377756944282523688786216178516479093624393238788900693610049409047438769876823410768022509141664954815002383398829358487169352117828426970856093159539177630638357444205945365749720784537578380473609928792312894255102768460735880199738348595667976219120758387851250158597847274715772485445967924433716749461551288380265561976282283740368813597073894495834377126233410014252163628329726965370831977651265054058884231573268736519753145160706236891129886918289749188699549321046612056321011386111338432227041398033293972119724163647307757327820739862734118779151458966247403540326437051907308219792905034889313889327903670047400547445777816711021925342478645290533529987037446380937265109458452822694778952115538327143046739451853975802274710851141052542977404175544850159943400919579445790240251393390295869724213140565873402221838182621953993077745682179919433742870510184296088304888996334861093423580112530376999135370393472201127917395391611930069018006832858456010136373510537346413387918198505695451947865617183927877713102484284197704725159124776078575706205632977226443650164700109700566811101038511930017981248868206644021745838147212172936126800321050595563864849030183959838558904961323038331738710443718094671207364027653651873699600586594850462682633183943151064326600735701005936509118942523569964416814883946009928883595639589260880720872131934068468083951266815150244382126505339439994206160385768128502066824844141736927856315753468783136453011291938418656501225000763474046325359431251227900972582500863182129557755016920751029736915547882799742489798532396123669065960292002646994868316614466792893102296362985860137829120095454888575760583915310110341942065648051622781486675831384570318877177012057580740105316341971201534523550933749835590786059702218771784233026840985339831605902022171576723478724315310770291851529318375184342789981)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2139398573428091102713608949267,69792323650985805608828789443221358825381267394070,2139382853850444941256790134297,143571552982918521759669971539892653603,1053669613641259913170790741251963410240296709375413840,295005647204031174551424622,295005056259517751550955119,5575845163397135130933772680386252275567939316,5575817925521659504330163072023876540887060213,10298744223618904073523963248792231590095324345729750257450,309521021180690184077528876,401546503825610326139415312175381966659536915917735657039987330893,42388365009856058952984241292279078079973869375310,5174360963117194696409209141979780315047677776,550786262099141017456348426045086927689658837177585619,2535523660517745673921002000343,170161468306616958448945057085981216731,277818063226809448945831058095985020893,1897348388172054787058735723182516207312470152331380800262257188019624912695709695]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 40457212358531528720153895792776391198655986415107346613429341389465175607447403577426995688179663078021961257733826133205113177572205871916239478352907220624393787458179030755845040180342922680345612221810324381339540280138264497520407426882695921878368112479256056569904153661474211029323538292970387135296508899447869651700044160669877949481391682542429631795947110621600866388556043954360741939877763865468000682904702911872674754084697336784629220743514339433587417088058770156136709191144539407550248484197530446423291812862110447634637820609560466472365969647569330996111475345867660777438559224801547487224833622446297367911910197327407683510118909794084858813545397353420707501942405810513273136777067443780943079292671312089531516725998846139877493845618516198331246400033159023515395301751719062065810113464986360959079310534140851846044596377251734343359721595173372617981476928458645803017005170802984781754652590152317810139984082507359636325706589818760629674019911211802136023672806367386962022332951658384793068774455916072883493521926859442516253518998945889273063845480190877548190867877200596914718096404293290175521759664867271059305711482121871756462290832221180070667228623308006847588015507374119324862080105848258506980451004597840208531104852439298949985624717935864372172875474841294681555879227197261067225997477774210977143525495111036285646780229308300788521673770387233962207638441287095468820571525869541877843848960745452954065198485627175634169002869168870758859027851901525147173526370808126365571396376604314434590153086969933543145416317478631535804110713091759655159809317844890495397278312717863166388006109341541412078911959023868893211670165062127013954857211201676213062224845231813524451532903166224751963507277876908198151651490759908276269044970887632759002242149370771247154632337997754722410191585859162097243082459226774497477953685626279099754306864233565068207210484005761638654411432050949824342768114405274371915988111816763401299893625137706286068227685513984848141320404902232705195615642869542305401445765070350980031229665843230903252163840570254775783984157661476045149745220051097325786580461803394869697043642511681127094459643123713883893231165550672628798375042899859382566741165332772756969543830871082797354525246727878135933546511363728753889592840012131841198013860096976693122980821942951327090521084479611271408971822359578953912391989383604262007018587948034239579694095150625920725074849848716956279051231321251629704021437074923340147611702049230572058984554916141971758885799816065774746585278834747447270734384183519127685245961227780701356445856921462542473236759527314736834229968090111788381352875349377739414950288586480967080912979551446570554941244280765147323877677475693371849700413597510625811649338863667561098530730742590286945)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [680641838234242345602581349947332250062898,261145687928841642823143489,309521316328595364503638125,3763491271455481050865130688622,680645826161658229675129880873460645154957,30830500677841897104213320446431375,5665069922263714396554970917070313267470651661,680641835962285611504768199037532238369105,34977260815278487687507,309521021829358086281646420,309519841453951931620282709,73926850215449485420106423442337110639410405710491771424362843,33832594418091284332952402132980060,2822620569248778707427927282013,2535528505667036179848013304158,357111451603592892494680419356130050004234111971635204413834514815,550786627831498404914771860513589911605161519810892187,3181635743038627616784007503668231456035879889227494615401349851500966,93547256435940465460464673011314141967551379296680,406484223584105958807416950369873990851242815532927361723488817588,34014798914758628524179194471441352464822238996581553411777332718087033288,5174322843515676861567346148466867138154090955,2535603466890064579184571404751,2060103913499629170706642129360,69792323601969191764565031462243060967450004312542,228505280230275716007973343,1546368697395332417187813665117891214332384,231611788385483158308411097222400666032880813421378201652522772008052242010623]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 927041675655319126969809336019867896532500526813017180200732937110003402523108983600394309984083676990932517949200077834985873695931978047006317491029402963880971479418809833948379412664162093861565976572843771443450942865600794309560124295796209005877670137038274496444556737466281648580113599689314024192673877680163138910412280341089152293943501198263591080090993472042964831662613091585522653031771790836377344162032022235557221830505485023426326534077431926993285616688170226685288838102815314508888670165705309700191090734508463071647833480209513652237996611261774372172487418632806741226195209760357590062507095880119436472512575423115237295264100724337826985810219934478208462145023016745637504298776379807342813134013548996628137580075494609403792564531452236407542501249632534577798964631219451207471038275722074536582548074962317003623760026262751416611904047906356667635323225441852371215564350001584332288303056103093489473486708973327206382879582018114213444745049265174163336829273543210492343854392853771043748708552584544192377912469462583042784491469040989830774725720823648716778332955043345500918377722756071572624604370685011868443477609440562418803546478975191916620305692082947926657232362132838029202089348856750680709569429115781041365888124788806072257547577393859285743153211506236777369916874089837955322465112296781308865370815106616907517075178857970421349373681116139274671520134107959829762905135656871711270259349657150527859356617307342436992209857755868320569708152939773479323571066885641948185595907630961655105967139449050204912634080467129140401021971950303443503401440224283822403162435425096696101240360001923356723735216507476756523770713001181255042364669429580044327150993049792352574102144912728372738385082072187106261589642603716523446174546830088197389838290093026414475874783374651023598744602770715423841144948115723355321108478711471961847433377484401790712279630476712114049331719863011333485890152263010399960377501735142856328485932093934390633721763688952978878528954367712655159557335559554649838649409643974648936550209453649275029943380665617122602834883906468800973622779239743293554016678889074679411192730758867646025730664242347989129949334192143199097005160549036097135652466511969820059225800842268676836238178125043803122496902991561144138443090304053987001782173179138117270652066128717229333081713971179683526625331472876063352893589186965434244348491353239178544233156692252354683895251085447005240658909199145424897789333220566203965687117982227157732769578794563403270060680771206283292681760983340605539564362135221451095663956151209440260250617494896668589333218008688887259358698514137192981758078307528657624818270461586985112969226085325284354140918856993070319391848513897392603932094435626212007396627745738359801779870865960986600786109864277653922235629607435478723598998)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [5321375304514063782910710861625225097004087447695032701612,26173956684822514923368801787283902548795444215387517581294596228601467572,2476107382896074436482007126709,166172729059495779901203433767468192439,3451235208705675053616458284027182310175826410186018691272192696111922,84410846095018810516747552588529292089,5174322840856977451371709639765039052998988604,1749122753814253845354312510196354569492151446523291456784621654579981111584740181,117381641005026243121553217696845225476915829199215619530022011544966850571765012184552296,231604499372872204993767376610136401847935579245325648428343471329764574876532,766334008307615275266232523261302918543643960833692541,696978715322273223978433319515419535102848,5665048144193529580234013366843956884308349830,5321375302686963560007066816642933862641066246047665869770,139583219716643022757180121281525424900231462933454,6277751317332809543567235598356182399239884871493606822911]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 39724627109707133653268039801580310675099476620229857245491415728186424929435324215737480981836746116212140669215946432801773764675893543766925472919740236697228125033214024368568591695524549154984097098551417614377959562457292305920743810115929582904767884769649032497811896851353496664944896444322855284092055248291408910899099506177461746791740505799751634010545013592492483629363840350210384674898710990555887028351002972073055819769881316816004147251076223394672396175988870202406334682640060691198996357805532404642552332950258337304257296639908608514037542643743257676554084174203771727291841475390873457943873067684048059456068909616868201823409266161315851241800982444510150965746682069954940705133064048331257108238082364124788990157251828248827235244735261213487021834560824552153108150640400272880745136590860063622526417904372643276441916270514515369936836723541720823633354132297894595730209757705180423122814417756107350703722094695051086604218627975831794802566804479805487399931719872122722917773508523789090759473385348326816550652818458948166360598776200836744702633902831644271865619789119570100325344316997455034800354248181097335075708900663443405065876572045058395461816986128512484250255541819684283861701587681707945536896623464878942799759738584552354840336846954808352703626926209850813619482534853790100853718006501440085215277147881263934700175390635085143025293991613569505042483061420029367509413695059302526563261101274054254476894829179632568615713354037495174804929385139180238722829549762857681597893015447717834555608186157604265995941537254280333502342218616257675653574101561861141416241088161749485177456522240825899921989279744995652074860246464753096032754368563604333634680463405334873094288286501695311576202426893183615364643283034810447389186693582294402441655700958333785457456978744330449519580736944961398020493351348782022812437626080187320341479104067697813318423266564715435922950296051053664313894944700863457499280205194043849117702786510931612058058128193728771834559332695266975467309613386137072473092000404373667112269713484127841404816147324464981771431181915307538073208970929824336233136844897660360144390139443850354773269492629066267596985211424303985514281594855194412587496954971954834436107667328163064642876844437788290310182511340192191212302893396456995806232537793532490309120105288182690895771965380167049769531727787086017842667652612712515048722332779518320707093211644072735352512324770442264594721032379710473389620039073066632731578838927301642202233804518666942613635527457120123158930264821369906701279006594559632920838133732203180219334522357320440236380723586699989294278646926378359306891065775205753248244314112214820684309388298798471753183183335950090388832615490658419749220998366814631078531837318395925697962486016)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2925457011536510315810776945219515388849308327790508964533785269490720,6277850114117916709369285306512331933640334888129493652543,4152193823056050649395673890162580425910210515069659452435469804622942,256934681784767951329111022793746813207254724582047237168582882738883638449251,188763438184444053616819042146467861605,362047965300061472037222324589332614904834687020356965385550550195,199946244471657583352534656026168506878627556842642142101503595387775116498109,481944785591270343652374830321489832729025253353346245,91515186363365651133140097694935197830684944981636089237644254513232723259278675627594985,5321375300859194483529514931203809828871147414814624175349,93546988228031987800679496024115074232733905081590,85080896363045947382709650666073937161,24795396738501280453898,20284756968898734161355306425996555,35126762262324090000660,19797929617182154649078552199845144,696982703006072396123011457940192861410585,170156112542091316681658199807118726432,46773449817457150932455018066683779756039619630415,295012730663685696769381715,1862084285050087471287615640984,34536232504480978458055,32468539656637070857674,15254035992299359008612283017778635,47609659256433381236973835552758248362668736502671767509784020,9679182279926769788976344842553550792668337621,766293812908756065239134744340804994849958095886079448,25312315030446360381283615039400304260943654478588859084592639]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 54063933681762929578583769037999553780221558569240038691666157562219908903867516716077157438475820101324167867267063757940140096023792535320180614635881684634472569733176239225947429148859533976276724403355971529184911341597376733832743477702699007814277506112687047358693514659278677895593434618926351221580104224386132700130010544456675961326445290733529322975997651474829962021306387295427120799257834287753939555534770591833701173744775898643063696018168090361330647249411411820367409492794200561303678603123183088773075256658515431941808939238246987813315466918353523584234789320265566942974323712861269904165767217443849934152597921276446760249202969420085381847674703314215510171427984332630257327722980545988089081317592863033497686922777486365519361026604101538688060864340838341560471932948967214235476494376272278067759789164079810132030019597136319903985656759724541550830426150786132747059759354868690201577264088905592932903610547235878535719977870162723862931155461028175701363664493693703853944816502436864000884766395549696991949344246430776436268120633378535607900877490629030999502730392038741714091186296680653415956418884441956423802147229708013383086290200123425799043099512205784614590918900054749445519842839624858641972746619628686789252348660696207716774246999834421283578519506082251973820020997136801403213917448035473851079133074462719145878914284470173411899033867519563989060400868920887220030853484467292685105065518269064921047786012508475088315156132729233519099150078630659378468292071894885820086436541405805696330300838932988379339173761562965159543774737443033405287189160540544552001673361908794265702951722242001573606090329270263893115767570129376495976022573765134901979133949169062998902346363262923122580497801663395112465399212515275479138417195568568719869859110528880301975329012226675197926174856100848996511298749609139756863585602516968705256829674967468998627585013934414371659456199077770941952039438449206705875518066246046973006766560724971273262996142537013298376967655418691154241577474416158861257107575109133277929983077408228101603256560818399573259352030417631521665264059933893004033645231798700346098786566533606532399423080867480818091797691509984153978228563970591455616433144312469208831381886120034553802673253141291449276263067152555296748555354052790762666351548214980291607095039573085383537407081147331513777725601738347531828682638383704565331843956392665344180701852177939769021271789058414171190233081207455945771236925934342335632959818578322158017969731977648507213325121038420787339734171336335761671496785917792186424809012962779613579925201352674198461025019097667249574930312067334652489654227005326051784174327496356576349499421809276951622175465253732163106471424244647132295224455126984011332942105613452672877825168745691954157911918291216931422859382298)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [85080409377235487923263749020506183201,1862084279737208899713297307291,20771534832029731627527569276622493,170161468306633891232992272972762732190,170161467098244811510783239547822200479,5620446653794196377216844116931548998579902223,2139382853850444941243904972562,44195308264167660160793740794596246654789332435434589687240472,20771534851374907582130056791611216,170160169955086836293912956040779618158,362214185573384891215659477397875054836190362460608505,33588581498849345023593159978506236,28271278682043630874827698234280421049104505556251035366021999155420452863]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 38552087332765713995512877055021440794606149061500207346011772304830975626635914418777958955190348845942382142481386383244385381497092769268435558987098420980929934767745944153164476527080956522844465992909990272805688321826393832065875190766550543963015811401334558271378128229921361072135783928926574590816691235074711934118118666384111209316306504746513478859176745301550179676708718913099516164645676867482771562929965466246544378899238915610762259155697068582475563094538546144411362628658556058874523568346703417772455728030579806874482245489662022259664889208902061779364586141908210182790853152165227010100619437497280587238270259361522290218639541244402470378125304592968281731446688210847285488726627008979584623754121486940186820354535491480974343060069705004950879913421061078463292420235527417267733374640121880240019610271330978416675554940645192342401620416936652529381154827175088370784512289768806020325922886113921812276986057896961663977424770135742970877926287006369352955469494878557720351916791095646251040418542493984482260575302473727269426796626977158914992743338174913514555213196337124761825477981962925417466539627350111832881323074321773606613733193045441488313509748961160374434352174201778226427044839276407701738898493820033830310704259600314913549024222996054648359966640065891465064796031450662395600382230663200070278785963743732888091367683408320468602926718284528503210250675805083467145008382346829805126714171572970584764312589554374575998224153024938903123262057765018995832536631161360442445436977112170324461257020420567297335602199617310031566734513491990549063235351857591697568981226685306910754548269328640520264175488078931346325268550496079708507267626832561679645218810740015866499102027995366136648201724387546145383177581135555177619678829649372577794102924602227712982550409499307903930958988342321353739559240900532062349781345176587020885025712567771140547983080160553457903757999132758326783758441305718984499967149966437267926223803733049863057579162001663371677816673981525245218868620493395212833897476346399653978980266588223037671782396425051296639289342970939860564227273932775144199066305200186327791458110369435335381780132190881529264809608981734152790127537517399076943221314366221961186287155219351475639190574596007946573365576351699029553182972913745700926820536947572933750406732024665821477069990652357097891772764081434611468069722987988787192800181487171418334094856597986264156135206996704542762090192803514975526538490291814090118313934660540251643701576805580051494479354339571830211568894157882386350890332327558316518093970481083055726969349188378013577337959391905949698437565679912622955962824088761681833179639445921415725257668084571876580582872813619642526043554380026088229499561503444936589461949210067504108798083524)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [261151591103100416586176550,30108635492477640693799,309521022099644417903319172,3109858921119466429900986964146,2060145019929677868381021690338,5397411958614798744314775340334296995979713003,309386998578105282994141925436804879532416082153385253547077556735]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1173105391135232822839869623420150017520735144714733714962181518180988364736632725917864002396936173194156727085191122396231539899073607684863045517522708250895136394597212130020981811411415500767019711844141200497883249944962410540102050590759340719574201304515803994211368035573559473726280294475008404375119808612837324918484571587158176872482004263405912793447921654092215660992768234155467946073364901661967662635572888990602458108340259927366155536239419408108367916160748839163924292713950142550842359574650916182592891917409167595234606083583270625590525983342491852852251707045271912642243615215099904236654704547709766253526252609826152820073666042680288776554492378093154351195277292515936487877224029598826665091236604695353738799668631780554316051277682906010271913489803507573687711911233870117907668687183501751429140113482325444626519598239982112936907310904871733075377819640658731994063832124757733255279514555136442727002067336298474797352704779256854339505343322975636402102367551288805123445467505824084474140535530315338095633282633020093749943980866448399431063655951412710399843505823939351657498933899038394975394924097836158909027639487055591784463892989281036688797403984524797915535486893807604481926819826784101166055292212032441626585962905894983767385767730591575121091223511976454920948364000213140187742020080262899635626022813586948061912402972979614617641120541254615551634572807584504990337848550001436023266909780331900552525618971162215168419458681802641934146710301700878705303473904008095683611075172337088986866733914063808283295501019005791238652813445802253265247753710278777909137882526532983052496089708747629062004177263874367649493615323543619365666390206052547649553771028586346243765583808992110485057024441644780978189441356252193732920229318121560918630024471655887238537335217760040912704737417074620380805005158309586104138064428791802742824540144060673997495458724216718634764421769702641189002270171460013055335144837809717862756233750207983817646619668858775516242188998075779240914658092936278142703281878337049618039118087368049049541012466479373687268259945156778130929716804792127251377257895822334474387059323370689307687472560727225988715110137189015451841838982323624124780514458681317223288920647116872300278288989805157165236033672870701111611369356119713523604313474681552195463466775136373588094108027890503525326342990370827231285204172547129384044504907226689863546456152861688483020350143646453706195447453143916973173712015604748069479481098521439071202473415208166742109843510445516636026216766496455872176518975124978822929030290301471523768102678991565511998956597156555595834334701219070981007815044507434445920901073830348243346610619986752858207480040105521480731809144727812919173286593975055156165216847792580)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [658863764479345549843112224161899072838204,309521022099644417903712830,92083706439,2060182498991701489093278456392,1393962748367845812662584252497439267773021,766339125258518418349693129643087976816876020432394848,146230008974524626888741065815195409006,6155208519169320919841711155292856665462233070163311843961,94768061072,80387764435938189424535633863437870736187884952229,11419163081788395774153060869075326272239622913,42388543312347214420686901261377026040599042186110,1328619892881912108783016750123855933528962,9812959507923862126344892482816856876569451405,5321171758987174315277103878214283394175123882871767030711,1363672591919212387073195396019366468274588242578869059673707602954384299820440512,649558561879444318580095646343472710337860558058576834,3451230272794703020118418480438100304105217552256172686945410565659647]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 28105557391571010317128826649971967552402535830732448163528672471549285569155508840915001681329031342309138377630979168325592988403280270187305163749029099775093718762116419000966316201738940539610176188574672121271978059771390622937305356461410836934213178614874402285033123337424887049125207887564111038070686117448054916451069455975217714533372437964501821561228818641534225238789788393600985717578963051355828151444646724250125904909472445382013089636795147052020432747391339247320745054150997420420726602829428116156177652106796869429048129057435095261325557801277187900235135144150537710368447941751308587342011777637694598802870856175453418330115472977365078497313837923635011723575372268888492751504685819769062182452992339641218692841752464046881771312277063091022014042293850509237764090651427991134789893818253138364226440109953065403067972460507092947221335353583147308862483584861120669508772659125796953397722130608392169631216215982635699835152517944280841698859179103629474101710308022386849219133071982579762547098464068316345933347759071213836375207482212241214492717346102016438017484619595416920151782842817026839475434641750918903619039086367137410740204018963875596026986577868035290526247424714922672121104339694437179220741383182638440619788984814608273543417843569911951512903688287014921443642859799901976481043116828462760051859013135280437436957450575668930833863618792269374877575550036052491486502634147911415979372008119569654625596688847073095952242721551617457015400223567622861286194342194389162910434971838566525786147893224838904618409883504728552929995215579346706870723300226753599250690802633253780949032658381334257484330929322281421163881093178976759207283665919340519362283698125817032633106478250830306430352920822113306988729189688093246893152487431574908880668440056231399164987392811626753346270991935748524781242069490922173400640256116430687389521706814477024796808969133329781111037118392399657466313173883101509198922409825077242065350540767303598706549572523945593287092260444300161940319362639246777083840230868691051667528083832153519823887812005800002119970082303971842170197162414859835033800483609768513338750673842691895275656275945147370886024386288333971337895274854225986059822097619493093821673600464043118472220285725648221662554961495011844336070846836977900975207684703322368150675514532974007531766848182375888501583746963264768430437020893128815194840324095143902839634777115429670227675823839439588347013982655310008279294769902694736888642225907465618444033713631398332160183911447062749508015197468023974650674708228587991842062541125256636551892255380034789859229268096235176966689516168093908353465630281911168616800379143978123914033958060473379435721352100684875233982713534905002701936922145072425360317693803781998146627943961258230124664169555116462441286560644239762796)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [9634553546335617141212606736635669984521608361,5709682301696517112872505862560440432412220724,28883300220580402643788181124832646,631620570387944063131518353384715439431057,9679155036732678387495678173180966707533569449,196317029201964927073343672454573380394319097632726506826355920329705257557503]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 218044500455246837102708807282621352999978201343994823990585388868658628318765883997613172297544940746735380696806391040645233133576028023520271445015639155682099413142383052583003295464779072566025910793239105484284850352475235116063640048350633541575851219562142049119237588499900267019869399244569330588049213843200772091549217108548211645183828822580502501102629285154566120074960482682495961388445489786135352742131086618759463037368737833909664098477574029198635961701697038525731981312170400549310125376615842152646285168255435984920322772454396443649451975491642357944565075934559392107469692293405530624037442441699133299108717233701059662849674858047682247426846390210652086492097318531002203113295930591425849449752138177733194239739446109482551549421093871920028727922924436724772235463623037275438950196782325585358756787320930592764810735592433457662123839627806474949052155125447006582162249874687836708268678073755087096857883592629022269102221852317092332544195635976610148126091080384208927422432126442739962617939054599800406795409110905132853208113266239648528724142828298607817020015066736055549806880050960644199681785981940485814862414611142542991692269738936662534218188599700840676797248489081053600132180604826638692447698236439147356557365741661641557649340277475619531203346460926395284468025699864601393230571607559565124514701780360789253798836087569722915067865864564267614368621174042328558727543872323583363693176057824575143317738617222023046757638780000869820240583702245396996936277503195832966601021496778725296484471840584825104481540267458707852658340114742476135401188030973823440033573934656310100221636237977422883341847712823764516846419984998192712944014606347590002663829672861126926159820735254156207469433951896248083042871930766738574200212739417946822472382425785090494219933641458662243744368053126179081097480073180111996151607782994505782559326235354946214865122003550970686896921925145445471446795749930460017936816139018863636435610298104083337538229182246504810777857942317547259980146905097441211661872716353306514438343001788513866208923585083234847605812878534386719137099129608378945353153995021587114607530521153244786590669238583581963514381087164569832881466268335185639961778747505585949089355884269268876255025141428995875190185490484774729779780661053308901738349521879779401899825868143896617183233373035085825519970399992326697454690081599508926648102292417423267324562840656174799621750125071800860356984865894019949844958768995922804192369489208740219510582002738761867004640301790738496248010231394063049078743253361009602565717476921914381886775245810990594296505530580305165659026941977129498331222476726195936377689669053549422773351186481035865267693725886672891424346782314181361380935112446562082530712)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [631620570387944063131518515527496164302646,309521022117447692461956920,85080896155065975563353879781588361018,3783299521305050712449117708091,5397411958614230737808251361223003478189268796,696982703574168031911230022007437956636479,3065338329044101793252636681384365275708954393897102597992,210650096323216967059919731900921094192503666552925184644602257266,2535523661108599963620461928322,9858110915230767802842894693551118427185897349,43591039061599573469898749997567227803365170171547583129444303,18596480000437815926736,43591259800827873935629176544129476986206171596175545033449430,357099600288381943645915753753564199412297595148647306526206844897,730375949026714308992658120529732577096799484182978559]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 865497057665064894628574807649664066276757776894409636296717794558721970305716467631685494294326080577214878735978582869985706932227881528075758060922489887440236666734009260254512587658626739104718646003157127695316118297998379896596453868822000579455132817273079123813011356368215471682893376786548764923946535770232878107371360681036620744964916350795376180923241824470683406727966103138026186053891464361565607340311101054811814928580552275424227758905199076045493887086772576066976822908160710364709169599924803238340145426661532759699469473037102847336017037330430711323947357498473639952009881625786076262422505331116993557092661052795493039398660978923825909125661987666390027473838532132820484027284070771279675114642367640406197236935423016345633394706664395489808431197314647903106732171811048643080746038790811558112960293293969671041204347669913389244069422050704629931024930870735638134033352162269078516886775225535189286715404424419971108590358801352996808578863447031906401580865453464998703493745192239311886551708563841814113347259015197291473707265774093095487813504223622579900996069297863434769816977922302834061314133805440453651520471306029427259991207341062819147518522490293564005645760624213940322299582611775995719876144439801097281058590247430306746596782233279788006055343969762801197446446303837335584222637135034489945152001263335734352648231573727068580474773196965439399739278850321365618789901615409929312541583974062637689838646019555341838679861783247549532232819079419797329119056033376646412228320638780596509774222372417596070563941866365926122483537265808925038361427964121804929286505767581553364786996573322606911538331423663793116276128289300144590512219823946207046609169476281314301905342445897076997124229635468775921639041478827888266302095691430614884053570012535352238595008502110693838719129672626153241970612517634083449390314526194473788907604125011391833521490358153722427775189431861449342067659150168696888629797505324557146606215169242198006016394590395367162259497475517347200075283619842548526366454011151881471137263271585429230067594240921734041330798348516639988378916598922083628399557260897432971332111000468862917464525730737437877340361545181552875460292847792169223571781712789261488348331167378367911272524651843927520843535025812847949289821937993365451695888304059860529583382371345158509498285009262790507626425395590546764119021913053625668562782406102618449556832262421895099820326274036535859897097174239760716327791353127557305596763180236011903818105274867987181093854500353768209508068677595708484250605058746091795673787122626887005003605806274684620151404992086903588614627192761361313009915729979953804379210753076173836535319464928688686352708136152516918691711104441689041)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [220742585700983304516368554696513822131507313450460669852522712375266804097024,1916614522040920727313632339872769125572613,28041825482103433355272,3763491271455481086040912355407,2535562346144171509243148296307,261146278368855160199471276,42388008094457796576430059967258838039777606492358,5397411958614230737808251361223003478189269191,27586226269962689948646768565182760,3525793483219698919150641635744,1938474340153056685617284796918037033410979,42387829688496208331444927681512656852885558649283,1137444711336804185743958013093103952416614513891729875,3089858257332536004146631281758057261967257853627030168031,3089885197193331961940049061437655507125791589506893865453,5174235710624195771496025869845557778825470446,5174235710624358129810476815710497540129022447,5575817920202800340531817266632530505643975152,5174235710624195830919566345214937165346759153,631620569819957366066757479319379584344562,5174235707965090742818877270584357554745827827,5174388173075312321156107154752582524097651188,7895384000902115218393427252350117477628895733,7895416668009339628485919736312430927377195510,521216030269944,8430313305614963491563632287544709013387731449,5174235712618037814693419102255706424537113082,5174235712618037765167353721883567725640016379,8430313305614963491569677949822586470651257343]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 3235229697466414873877834492528786708183036322795202763123064937131971153812841174386943164673402618641251761361888772845112486043387702939383426027061818348185893746596283924416806590291743676711040037629827033597514484491678255419420396925123380979674931769713684824537552600132672275447308943596599055402861020234846028543083934103540004886723581943938196876142989353614618952213121178842649995582916857654811519999233401399415326832167880894012382963361563413056484515570073358347290708958957349185873572019564110118520491266174049242303242276660570825165272264480476698582664622565091185692001709948678652867632314681934546215996387651924980019618335618010372484245632512138586860733612492854660210646911630310605841543719063375071329059409623497070648406738624661667750202716816242150623280534430596916867502768061106700753574563615132872817680378193644098887127125436578392471443538121432907301271492965475699668261003620901541327547605944478615260886752149083041591232634913462912307123300519619583588987243196160993904121100976212872728511375561477536714260628143899591814290109591674043792873144970324352312341468291357471424876404060281214637713712948149437418053224301504784736858537153141597150531485895698468250174592559766433560036035940569621024958058521078019417231479677170785445264573905822380419413562396787207223908473397242383946735890589366047736716597840234495054050775938359679779536491985948335902231592365547527896763667752635166929232442919345575239854822057645978641284102402421146252127859171761418947843918652191610905358889240955181231040076439275615672047589259167535491619772371403325658491553028874124153898624445449012882833805834536817030021235741082101310899142446268350338986167422552018437887388338906608328247196851029904901368804893162240807179793490452536797525531495490920612510291222322202213033668020451560972372312218629848090309822864880110147805179465774713429371200184369115368201861622762112172213073997288441627201433299936108305457520115311116155038981321321717684114114417029939448500651361639550143988123197967723041149890307370115636615965940704843932495065369017064368173866034572960038981431194373822773737976921563176191854227709762052455318854811476271771190041076737851212162938063273569735318678736569179686811316332371381522081737150131340994379711413949099791596400692613404501852087259725203068066210917254352855603653050230634219250515963702699700839979769114837105822578949142224400712180323564046100420672192141430259076339243975204764229913048929570791070909680337287841505692483340231309150764018603093076609635769410886508864920906858649123812077882619756905767422869036089615962016760414070133854541928719801708614256927571642969589644390986431457052287836404844262229376577833767282127595152766899244422623932459210693383461487268046347271641075652386548644238039111198885744610589998596687624837465020553882951785848919708443966681)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [7895095438796510271006578564875401217624891904,8430356882362667098096590861176327280660177412,7895095420850228536166775049001130744789623301,8430313305614963501479242893203701815717782022,5754272903056863066031240396573140027678777864,2972677039846908425,31879288692395890237963,730416140410965669681382354794539839839098793842303500,27156814112127991046669,14759124775379198206481,565752038865349554366098336431289481770376087711900178,739379166851960996731636623327362232363150954589708819,532837926312613323776099911169526644863717292313797140,34682941583427567247893,37783183533699854131734,17710892081741086614039,9317956058026921220467571138891140535325026011926009340440,1137445807864614410782473607615609447208769036938240537,6277760309225424392207937025831627252899562564250784883229,413470488450011326329348638,295005646213127108222673439,265981981647278481251656229,302267466641313578116735526,297431761831604795537121831,309521317301383885305700904,4512193713694003834693693990645112699689930264371543007785,9317947075272348949156247462814326576904905685848415658538,413471373767621662277952043,1137445442489205082044428044049148886849435303796138540,4512038065961523568812071730788043418826813523554915082797,222465965307826231103480366,2139411868069124898237791003183,9317956058027188911073068620371715672745586684865429496368,7846760335505906373889250649906704545074690461535767683633,3109852877228238113106425733682,2812711000025158366473415713331,2535598632217677814875058528820,3644646609242095470455102661174,3248549315490802066600730976823,30507051718885260993443738631725624,60263021309699444047991230293123447289270177153030711490961977,2070083603224962338983527735866,28558890586300848794992708804338235,227316080436573298571631907603017949756,17525824365341722594201208133280320,28559227342262408222011327687680577,579253160820191866158231849598842359039707043140538916512941597250,205711373037834818201622222630266823817496318408367998037075288643,85080409585238430661429841973366907461,696981374021653709053999154202508603056710,696981373615767781712782153834683137942087,696982702843813124129501373007130476044872,85080734083962077540762162490191438409,562767287548125419827020444898590755080334346819363402,128621779008942860494481291656733814726587444912715,5575817920203124898711646503835533929536414286,550799050238554773147268683113206777946943209685508692,6277580686285677225644406725602613392101782595972434092661,730398602525105836483935454283035626380638566006514329,9317947075272348970934318945833628490628488950546225029787,34536322565486464950941,4090301396164705704361229640350,111947932319,59769360522993985807009,61755045829429983746499647931314423001290310804131,32468593693245193642661,523862114631366449062809428732399704332654504768561832,706448610309344148811184427647269479190534899311960746,37780733498543997510316,379621450313938518376637101,1822363807399419796633300787887,286547592640418585009414833,3763566225299019050816625337013,2535582907033158461037272195767,2476158156303965974915583075001,17606389428134830858841669923037882,76333186425929616257722902206229002912162119830890255246549692,44195823179679524526402776432422466598342027913065505244177086,85080409585238431694609639687687660223,25513206790940515439645745876349285424542793301616449796235969,5122692664909508210280348040091185797406050884562948751221725541819074,23303078417978129925591186895979553506468702607608229288075971,23303250105375038831425960697182566105835235029327608560607940,2535598632218290407786259178181,3109921794411725509774216618780,10304424831359697510227923646309149,295005056259649692946293535,27666464563740175296339029747753760,28558900509164714133658722028544846,2416681417779997295628741403479,5174235707964928463728961471355217323754120043,309521317301386068491068268,5983239774426665207853771892345587394807208435562251412333,1862084283279145981625224553326,295005647204031172940555121,691514918939515740540465743231566949802868,294999743326995349807457142,5983305622382935004668811587607581090277151567427163251576,6277478916811414231327671603364677535360924373625539781500,84416120086069619604328332739973505919,93546988228031987800620073692713098424964281426816,2416744296533159259623604249473,6277748321619783823068552132630961311929088865450481804164,1257852265168070866125126951818,90255621222402781648280176492197134354725185643404,35274372417458049737613,4315986391785087030948701835824397268980882361247632843664,421286932808151037100412431253024456298293072787351362880871719839,288967807390610255246844832,362036515792948314852861074995832707299110844160418220695685292982,261155132878085723250516919,696982702843813118084871788540826799989693,46773226782772605764416787610702635094856084120512,86599681677824140808476148969511731709579281195971,127329684596434429764313630205748133672724253386446919656568577260303993354074107501241300,1043055927822996730052301879077462247966853917839985681459802985766320531792743680712330830824,3089870231415361338919236141983611550509726218624514515953,19797493857451737310724619433337842,4129916686052077215054167696372,47007940237203738055853783344842215272690176703972437419222011,288967807336567064281801724,11419310130300052186279552103596770290451244031]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 19719632338389029139725306243990325070040382926195718822392318526468635452120302946479582941114731321948573511678314586964330471625573864916799793259924126508849981562741837633966541552858049723367021922528377319336545804582819877610804241316171916724155972387416362635320573464927009746652043736226857185698722057403499047092432351177376341691414328717714078460767210641497837909619587435069940222937751290682485855192320210115624556817006736015830357790465603410673064266034843950656396834192420303300183722734591480276367670452101423728811432254420005706318992528058438244567756249636804596265783856014036972223121935419231292045489136151144944484388550972188183702846160662201699211729048282950582066602258937673861520173228164124078533377584758885578620010034144874336708017440095094907259055354551772814155898713681319993819306166422154328539506365179438578871892914189809818399275782545732711899437126206053220902096742954223246202365535306297021126927964552701453059923747666384085466977793563655946681508083739335538335609057630022727646179967286947028420830707533624356241266918272906452077342064547684711675914243365941046829369867523857477323913859444388849926454337820887500251701569521430178589876060759253028950088993590079878115449727438469748717689248039887969403666677975198901597443896107364876946039285471507064622070887262406240395295171963991809787938247469817307015707795300977050264589176264029132745854853451458293815644419271405571844280334358534181798858402740616994648841362835817117109128824468761979761260718669992467172066104189323999290491144379221553353114570135691751384736822002293130505636463149143325132140874366532125547468621080874496139060242327921147297157913166658063642502643027849906085405550502187156907495685136786643788055628371917654740907969051802621674210675295055930199861032382653896239968313715282868395121428452188156781454097576302821755795742657077093424991892799971737030740117781214018642450130913696973124689545851971661801840464943348256377921483940997619781102093450178281654264187420258258269854806999374564640529577001095620965440223023287265515462925489085247407729212335689521524511953631677021841096471002510260423002950414917736033554627226378630722398337117853259541319484077128018757229212565322488123716213118108498572257014961092503807032266775216173436736362318926220018599482069593276612282085976253264051016389386418103182666422748154123065588624040041726303146574117583051772494839477923196812609824235682107130815504300567994905212227828180585982771294327365500188085914390020792951930754055568178620021283034415330357053448193645788826808819777809481302998097576108675833958837838253840748003843253866919018525254955104314595496349244009243893003181818852264138600196533711232166866633322698426306694759546981418930642126243514663195547773524507858807979177533745459581866417991163427078091931636080873047789912888434257313767648038199047044835055303380916985743031700673611831550352411265003232029719095037586702343866287860498430015500530216024614430153321366107931018684195535067774596986219089922014137832889198193438772486698796030715018196201224677963943886537706768216247521919620415677217610740445547558376034222115514209946655193848698868930091202422102)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1897253396179392226391680272956874196657504175068755897089654794085710043997135893,189425375231147869802894231218145616921,295010369642523277441131547,309521022099574049157309469,84415389731144911881186995716315833378,27585225986601373577245351622632483,28271251718806356344053563075171027465705735053248324068208475527600268334,412262447948007033103246383,10304612998245521277973545699927088,6277832132529131512703844596066827529773508419709330678836,5738040487888122903404150436241297323876130604395115701340,49014773791891030000921273931555877325762497672266859883914362,3451080531879986790372967418372365058698830568603158325724343909868683,3163418037813378212041276993537563227189911880605364774068,23042411887748928076017101756327093,1017766366024558415000062848292608636744325694394885309,1344880994886811948672336857882233263514852,19797493857443324838919027503293736,377181790108729808667937890346314790119102995982050638,696982703574168031911229625622498611160505,374188634755476119491456743808911842494847646134035925,24910506944622566439929251114132531741537654046151340827731455]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 767667276423308798077758793690948128766952623018985012520336973380322806717911361161526014909639846362803004073033381016449649970751431456921864330127373424842290640678604257922062453750791058419536444255191181093179198018990404037618528713448141428725690783751331836405053662608915335551033372942929585000022493047007182068536149220113434317296257536677629653460896758054291611063393943112968556216500528236132594534832321310844620135987918230610304125143608502765056895650753445680997557277259063560432635580601081617359116027071636226535848974992283895736740911731529498980127297317473551408525902141456901568078933208271047353964048684935989827557036088642797660494687357235991206685790099111359585334367675347658563744133205109438852390009461453674640083338941453994635451381118957441317478210593342216344152191192857221620622536205507804382414374923830953394454923998836860333735799998585003387302751904498442685300930744684991418852207721410507894867142647082392945505073762152675606091808749679577327830511720644094485365270208866513161225769392455157135825049490327287497922630913330764380205655975476479893877661616684740395509880473526248281098416554940107240907755268345631347240672427966004825886143611303272224000158697033904292920961786261691834694288072752903728470294753666776321387330020206567897523375807981328409008403078296248344829347660870497550502010198822757238369612098187645085805433148727286034985920033718636223550279585761804010635521436216144534537791100285516061398142899980540309947677865590558817905334431044050294974787971887505720797355020010571949384412025022678825744523248759083366358279166077147754672910658442993867005748083773496252178025297980229636295312572791888186015309176682745613511783033524329689464105067053141727214366172540121833598078914720404079091186228831210564224428155627645578600715961779033529160666883328076806613289564011494447278318033570720813783811450830066563356212245679557247575537798768170269791368066112620143353583268215544654584455568577152090801735816550162618396368068220554738663762059225433861219064978612266293449705245391879675600610186943124315455119003869120380553073061880151296184499619729661669242181065132056468465665372243447185162957463794628134565183131526542741718149928444303015221397023517414486054452710003005022075688177356257765208167288738814218204787966598059163939804448120252825346309761079734377022916301258123002562893593122773467424405183349551183322481901938733031894749074868194741913222920836002509348850781008808986293404179622985758210330473712677623758388399608678012294137316920729138058829560068087748792063039263712131537881987291800688583892713423337075639998514226550403807777509722446968561827632064614918955783668320171301855827967306114618516916532991018813451688939622682870400349156582631368353381711712200)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [44215598764972431313426633543389462928915132179999,374186806986399647921584063541442216235138615979140986,139217710176162715795330746112593609479964561401746,377183251610367139570856094031147506402122651914594298,33832297306436342254753235008907259,5136291138274993509570106066910032236275071036618296655611789138618367]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 552413082575907810063471048193107734087489104305401689676863028572433098065296637343980441047060337974916078332610390485957877215529959462966953729836214099085338722427353047203437172591055558958556057440913432844192843910515309188180866960336549536235710499833528531806522267310702993498018442978573901940757734091111065589796987754216431742895263973909709589666691847702241398504372167263970077820991821963485271235776853825913351823037398191100230071786347886299910403593877913489167958943650489262998987799457152691756278628467425479679840164299437278640024457748713134319424220294299238372984397616445822626294887312446022146355220218404383825948544318799161927396909217344072117892348229653627304259422622726676600723568245306286804650610970466810573321027408226947343709068134086838261388850339064487044502206867915723826016671635579883784389311275754874581468707081756337230112723475979959356877437593736572733924354350457295156553571847900226015116078698158642381766547703725112387801158891803609211473371873886581453676682679386673419189946431971190916547526900890616979103480486897195540644774807764075399984244140462634272500025819494509905534241377178821671973299932552386738929566267610917282333739082735895774555182317285929525712589293534316195002045916929288943064094038911463165871269018543588043132328228641418408151488037072128252205477996865507083951365091609790603846001454042137326845718508357775630907065812284180145286364346778636639436873471329655480144574881720975469680653454506174719446642294278337842430505050177605016243300969683059445494328781754420695564657287830731752249354711193591990194413712827015444671308394984975418000580718331905160495202772065351825782064476048779338655475674311136750175196085474667585538283983635921023296825110680198867839821614153782282925294998095435033690883580727348860236223178621937367866598971182537482078633938914611223874155917503442844699446900389360050643619980405173507219541225404657160033820311866173546447402169498156048815243176829101925829052135774702107014019416014614794261648042529588041767631239654777416756490831232173200803425159278412173863636603995287617656828124283236614904295683078199092232278331150008251243060596863694476577818724073879181714300909167818273481040910962309642596365848159296337699590489397241515431219958344910958582487797032779112946696999321274185456512958844402299274489682980689880900538717827124121130809639419610570332748665894961375484509165022628657080350442566005593068711540004071167201433776079749324284405290415380656325122181199763430046193224009966002277390726747239723045528465131604300070328063329917596761689083259011627532076161641290068534013917163748664709436359219158070430325404005549393316770144751943154498238905724929221123228963834351807239534507300692)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [93546988576487780832270321056975625203282908702767,91546839133,5174235712618037765167353721901584323172755603,11418613162217498986016849337538385834823772526,5575817920202475722934491150104515120256903646,295005055827251350549719524,5709622410006421602101658200946478297626864101,121358284227432212957738541933873250195589009980730096110611395144613776669197517779003894,51625925502194170567022103139050407012544229612615153687849471]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 17620064388005278544830454216118110230717543267827328296175491672710818960191817003725590599130019317395257850663183588788001748549327824779893586023541103878158999122541730907344639581816672336439926200731958644367811018457677483536771372938836108964538377476482096550260212507214201618659423311721983480294717817973237517366173585064444581477266773797819200381486490112487189861700080785112292190666149252704311809464834495575392479022770944186609130217252270826564012450505673766832681272771535150215819984594702673952851961000680546318244797983615467231924626555540103777881067532773540727110546775572397928668110446828124295811216071395638175984191694103848581873852911094894280745465689967114129505813957923226623623105337433664227791735534830781319265903991513530470756953634261017015513729726362808917359123006850254785706974322981577582663901763560021125991432636753284465330788612461837264786872609533260102629411582713709507311030700386073605584946348528850776539959279561479346639161668395484999444417792010615830852874358036635894142630497572823568722476391379494309563911785940907011177802881685991184705465342404018069563925315688262130945369270623772579580005671513568110119818104003399550078299654944456735737336613981387040568565645392435367556054876487094817711337302098302616509965957537929973757294105981663635325160516966470501697058624127219999936972374897599568235667055983431289451567442802827095927984222162600822850371465597614480899431966347354994739512967262842463543996432584465935436283683298495067440409427576760895578591252687966611270173462512894552991350853405508096799330964323792253621150579777926332078026261050837381618031833267229047724021200903025287884347142310414021996488248433238486115342679935258567568442885370832170727305168277866606750509879559970949586898436180025561317562403506691383174789828560077734320462150382965789163642058484905855364864908108437247733486239559419131466009846924750723087306628206038409465974788542598961982571418290598600124633937356587171340780546102929447462842550267841884255709155081895601170246744276674799387910329380250659427304959045971106460279081166988628459314002278035390050013549841546808583161138162494691568897022855343254125769320139913534104942728464519903520350060719532774464307144155910626968724818959574577574749510002107899183705263505907269152200203603999117746300372913799534771582620889713730819525068933441841218162413465522788050302187028774244685648358358888000023266676139863877057994727280144663626308624573139230200924990780639550519148044206351914157766820061205177768935095161314014072793007548220847856184953635702823058244246853501026714012417998276909335504607685134563207634239405564260441790166613505086028203226226185533330057225561269668910099125505872738648415816301)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [631620569819937550561581942424743761799710,1039987329430523554537938241520380874255052,45677100462206988271677742131523708036514602150773,227305209928726561501768567,550786627474550348186532191545482065641775800620018584,421292759478809028024654524739181941937898561991122250455493176226,4512029086494750227468289735250279576175287024143775165369,696978715322273238486871392526272024964028,93547077964642003823870119361052698744842958040004,36963915416523622561585000205913723307674810888112589897329606,2480514222732250557347947403876564515618862273498965443997663664663551]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1255908511114647075667482075426142162294102956377827677646132392965802977989066775774675685285239033372674014464043632744785249993761888000915511518419144054849530896077211665851289877471030899018715090283816505491221527188828583133957368794533933416184929908400577311896845845509818696696054361306347869205424769604147351810968290572786676647473380718231703907198291673147812907374751864526060413662958362778578802739062304962940860091890220566409391924846150514955716874062878753679861294567307368934506005648962704531541649226964786578799584377091480071411028033199898921375073367132720593554997434190590404875484443965214156473293054489254049508808173953944411140727954706724581157685997949221479754102449731537301275618615950180888521357276336967825034007791834551083099581898394420017947123119940065346642078203471121073089300010975207812835029277112454587945437865663404240773734511912884753250486924283977823834190740062951197897257475128968366088279464366813185478441659680077173681051449035964935788441810891127970339985944558059184180673670770496098757629505541130548398670451125402772810335358539538995330838354681606269706757337455443507269025117271619530982859880463480132871877043634163327739475547045306142121396446143636946064231264683164802950802778718807782359041930308782467421482572090294172754665870395407381450041800869407142558561694029964078920462537554070585681806818377796760435974350919935885631548143441964190623315294084301426842048990566635158647903403817694456374254139406363664851273805154142374218870518159650957811749822990588555640815336799543580203043475790728429955229226425675510362621905888214707083114618294191627549524789436333421038057561405978814883849859943412614801039071969746366537586789783611115304542418268123656241467505688999968069222613875331109574226102204448659604679610381036723739153126491642451546616047303388932715770455324689690601625971845536411580415266769925577415537939104961183741303728411279904564469179191251529908769894687331852028436535936999182612524996318684067449622505020212037860809113342951467986296051521109821732998895464818969645941196360388430045543029643671833510674274887959934373942385598595174040526696045116958357628286381721661301415356383421393426034325924615789004402500641739917033548480399012250333291108987519028545114467313695619093286125365828054123947830125266951464699998853915288138906972330540386136734725841276210013206534061096702512863006415687017152469258546529201897895093971157890491129970163070343631723975139015022685879294453682190769634702111168823154547008267260523902695381314156928334007885069825444039575418506856553101484563965426951231699653555921080538942763796680837480487634691090980535915012862752719569790277103750662532418587123806512413037665425295044)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [5174295616272077812591109139863672266710182968,43850223355639705583925238400590746287306420383103,5575817920203043729447060348645720939645496757,4683857159513630857935152081282767023892558781927377202631,46042698987882056722160387005165379653209472757243,6277664515827342010335120153891367829221819881503995850239]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 44501695224074638025814000261352798447102585382912399248020139556289710722469062401470567776676835319616206531651216326500770131526157825933144619174515565001787061313856440059959948073252330974134149492565478116897615543114414074769620788713443373089778200278870477835409617570143851881192902325517427325967288206465008243254622142471041233139265381743121407505973688961305950873050687086424457821718393570595102470969250573620459922418068974627753246152929869584667829365091063034699818078982062428685843201738731952046894772816175547853514933333725858825900477026361833518927228843719160836517825500153758197478261914187235117136794379449285709811685326987811762126013856740570012580717153738806737616346459700307054828403972021397460321763138371008011216714058335220824450293079819824074375862722634264423673546290707792090879639505946788722810016472189808524269050533888545643203582535840948766150524059274804473631419468486953643034867385776477224118124898334447998195325864915064725470139219346182414427630076562637755363057045666237698691793851684189202372014103713376632987667636768185514422985809103204881764829726564381396107440420104177382102804058180788293061568139058134449807944219899055985469431813431804983962070088104698039417725383253078782206223260106903709439861931249238164621083586543675936057970575805725222642225329693334864523287523297059725237890697604156397099153724238130623169203633645519681077497186713781766860224113398409653627869048815163873322694922734310505535031213142930175507023162596966191526734655380861728530053901106318968129556242456250338991645577861210674353498157758120758196576676974823060224484966942394502819524529688197928266569799988553004933480754437230439150248372586589769990897253555711131225426806502073484185214272851168721499074456048620428097991231289133651720578807518115669838294566751263666646294895941370589520055151254067789074768314155632540404015268631857826068623021752851576743678743081791350866881807191032591409276331376273383119065291660268441425594579965373232545760840781895579957633388001591652995004782928428796673184108335283430908558118849797103590169636826541492631108470086238450315785577544408215567336805097790961463847686421319388573251464458672343657248833649121195113193337195432096278241559603503367795199044403228119169162973855867717548872746938759444201016701407186280547714023090258585540325737800496311354533370445313439890586816035506931338787822749757125216438347054210404068046077393312809293946682286258998003228650119085678534666435104726231705097343889861674379769057239506503537889187902572005729847752803826047112414017443833399987597588231304642928144858952051609083556210407229138176300034860618650139090784388138335595691602356378466193961262180505899101531079541109883360884391128)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [631620570387944063130780483630563150392941,19797454224023239431900860786339441,2436534405707068896059181264499,3179184777706134166669339160180,115804900401932458229711797509898918449794845192243852313601102532560401591927,295012731402225464567688825,17525943133832163980566098675789435,2198847497065253061516075757180,27156273680172707114732,2139382852078620761445294960469,67234472729187461493813040823592769988621144551374,22728766788543378649040,2480520805755306500448130312292974238852812160653813745766027879903208,44580974212432735145850534246291185533078223876078,696962762476675882247957647502127163011056,1725642299075088631097342485685570844231710730389986146459771896197107,18222403402630148627688627707607342849425045005976534606463578287358210037,27056571321718085135348400462796835000239029304901893745009029099912032250,696981374021653709053999172216907112542204,696982703574187849833224090389013628710911]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 120650415320346288751782869262132686086087075441340013718027018398123343622124619610662980621816561529922166981875582860915111700581684981278781983920787475369429307960384115057934978634013765415660572898000432294990278534270951787395705159756287106145223097865153374329267228711164147369026547062765041787412957127456274032885414694996606809689938486821189149517568075989935665343141455167773277577312965709036623575116790981221195123195397974611415846268737032752567371251304798954189859231940807852544037195135790481555057721177009940357195525539787528876629204711259702305720026229501922866051658846122470171986119623820914191894250379672143458163282255703976578039965598522268497438104167111860852900762978166637919009770464623710094985579416556367207526054898953513270238135623153666339730030771526589719799803562212162869556673775603959560847399736624973894572968576416231089116623163336251093678402380930497835114550880214064040991848085335789016461198617025992518351948061371898864488240704994419768965143266931922841259259137515605295893087468436844981541139509880198255283778427113004055328414615226953716787222479945790592314649249286766128333783778989666678645747380635580868544560990194090929254722198041662686906031267649135628104636846583337723671295062590690610531564333245537685885830920046606425078958799973299660681607483276958793791162656731031991311587246434105761433987976282925468067882318873930540589185536441552333510064380944280421312218875054660192477052237607422997267578258876950770491703485420623790301382734179168612244094222347389658927852880404134200724392063287449965396334933161705272651959190365209541666803351653381974353253975014033296253017090292570182796845181331752626485827271383962531944637246165498957669814293938932058581521369514176517087063620519394967490223918262070278521966395825037064955404570090376665950637598062110122599387226165783782392237853380660679650132219380687174672525411869135076339301335043610955631132930700442235014249331843588459871265426813345151323624062821338403628770091118602391996878241840129249175010219367130931058097140546823630619772265792013319100692011595753941597853382157251349399903990384196931500554329637882543229699417024947498900619562175860450323832976972481317391074893424371475628477698210219963375721344639292714847215243488061061881701443737954881945995208932281198105840228036239768882760050823108688413010992664646323551940283855118047325109421566727915450549030522979519819239430011399927768255170347470282917630369726000903397771284940299943136539912877650635974539591334766844588921217055194340411883208892512685754699473145271304657850888109291738379200658728773832024416105351955506510487543125419154248133122011873460320227942363476544942256275182612481923653589508703157187108536618658596224349880600793434330118713274494656022544)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [84416120135587221175743495349910630401,2844587126296416535191231849119025700040542621123903877188,230931693194456982004691136,124237987895052975458725127068453349768111413817538,658863764479276213110620776846108060676291,138848231397043692235146671563649819522706438746324,20771604043019327310904456864002337,631627882845643286874821770180963800314312,631620570144555147886960438543196134961613,124232813425186878619579170029632241115956737864143,6301998844002517826995408901017208180226563022063661609434,162180744597126237475716571027415822815,294996496465969952686633441,209004190129473399851433200548280909976145315532791731310037692909,115806004843145475747308134535293292703711260251783860400442697886758525858289,46773628212517073497944477909837736612019959362034,128620351630573748646313157450943194881916740071923,20320898284244979531732903091352679703886678594139743871299381276755751423]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 61950768595908701359132874194729854200884076484631216907585404881358227194943801947570804342968130894743319281951275703555650973173525607374235261528210695567687700364048026186410374538866360903747813936646174613685566897417845610815685694195388513519837523788416396389921666948469869810538727931394919441286672735896521925855168116347273405634562278308302926253855284828476336680083852453653662866903401897849473009888536409885776061866046416611965832704583565827110730144460888254744790772922947119163529477553770952779510720072383917106294112904799083102851989310780638581629638120488083519387960276502676871831083284096029726060836261770133435388594194259851682451134324162471802459082119738045005684686432669724938789750938536466298995429359577850358132743728704487834686378962865086246052200189600315589344065492274203027359355434048383332832162096050655490200248815104504867036029336664971012822665420930020429305346320630116411229417142385126885787929976585127909677101272912974922864481240757984644265509335038879502647362853761595174023374914011496682314273509992250743673712773620784539794587375476945884973786538264681887148533873249658057668436464008044609472606220064267220845344184776990325648150619228863930807055714745822229553343353582434376412121149396830472722784563221244654573084665028364355337607251818439244241066326067954059515620251942591810239111981786814873986516223506591671829501489242207274089800181703599975481923711097574895487191393615106052041257969089379985663269813515202583347536280631941438029442923364466769012499096813265527695350669448118476509466995103573635995150421321386518433257752098828196426179829273360662894718830475878430486844580389985444606421026980391570066622971697915979107844485530060169424059700444353300823880105162621990445141687145501036251643314154290471989902806651175733761099363651051911932731599402636069718453488202414411723323933559309881100258935240148780192425163493264571009539472590721699160585360835335322853060141449671643610406883487390188770549717936263338550419421763568562065046312666233270939646695626884143332918239758712245322538248863978722490766807446209891046203551885662326895737943877984030412267539041212427950340043320012593485499508385957537702655850719254586558111109473417931315851610314865589498617023022416412876291465382494806104496948197381722948659567524793051539276480858977964880579090545928073180019889890249629368951153854500737400500764173366415048942987232363097000951500138380082722947396195005552715575391696525787593727429272815397850971032189904800146693753362268013669857499535954826719640717747810797328777234609862766729423638305988211349383491816590780998465077228184676031196594234201646238029815276374698916598115663208838792882185725683391741133742066511302769043132275057286723372347658394755793847868933518979861325562372)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [263310460639616885373758887826983270579777949472097240458178720257,1904770848644209464298740286057649193538801860997284999880236517552773076187935237,15903231575286415233894889966694920,3923565767502910495108533873815624369486033112575622377994,295005056259504555800031758,46050932184440408006210759932928713923973113799051816104635170585330709160,222464194294377922935288548,1822441187802396988364280460093,28381706618656167957974100949180836845706875452393048089711805203623768906,46773226641204504055708854448136417608665007780786,359221030220142105031813756626874971573257218732717009,3496082921243615920857425441746,421275081591010813900218240363290537113887878249152096553317037030,5394743524877747499205194540179594246905259776981376562167,20771544624317064481703916451197950,20320439919075300507196903661412377333595620884057426970000058177745974271]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1768949817398786714260808923340023812549753065508892116463648257289241289006523527179067269242084541920302099952882474235751479161675861081666764861696216564118682189859658008103448588814396760361329549641638154955462513639792297427643264920480529169026807053759921860610673035637105404983691066330047120837683503856599927972869904270261524098692421689184782426770968871412315581062946542596377582043451899934197390278198209983373099262624476308419326725185258063867786231987406632115070308113875681965113631095002125268909440872108868064069716244183653977028076999435443435228753105960623846926233711794383883536123701280108328113516593727632273857564518759921553583855242731095013888980363584313555689710440372075611475570683001711320061212289706621038381162527473789907966246065598326880575649815459857346480055681517124401837414811729079324183461509569958683389067872256686919778628420294367241847129486214343437926479896790684202792563339371755115898565601115529493006484580315918063262898823674146007168398467410930848217866848247239846884955389785675639688927640795356100993804780680953512363369203428548999531436717369419686130515784334031978306135042433551611709619308294719199388127694711377232788672361717278001728944213467514077765039291466880285047522344068596986311986347400948098218602349070055897973517952965234981414155862883137297474797587069161876281394851406013077252051670626903295220640374470441897393927956831531459970073140336676424124333546007097061043851026660171517754664099423634160011923888240105410857563784962742326785023397161808080761500840294693121698852853816096722512813823436748765137899762472981645689268153862722374614488113121714652380829822726229645300171512692503275190553584094044371413235021571191117964055110076732889796375527120247488993511547087382480606476778988198927287191815836799276136323456932147359434688155249211208849453586082091943629574542163212695074804463819976120654918847886709614086237103394617992010572206059016470836629098749423173000768977599889713822600862222084082614197640957533726117576549809412066540027178860251104730280165286273663990965194595686321496914114510756774751578983169999746903052355658207821062923375476011527368196510996611684087831569853556713508745086216963797836863614271319391575617374998064324228253357743303058870071014483324159315479925628836034893725958917134613615880778878385164680882336197524833963994027091240521146622584732886954887875196860762871391010147447326121122861376570080875226458338304981934882491603275970147118986067990786832499134074513382015446736121271177568715519823828975965708406351549951916796599936662276705055817509268092910451420215105489408870680743997631222058537638979231532034687726835492450867779255222164526816588861666909287437912108782845801173238530523897194927846833652984043837887237172763812)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2159119771468162565584593777905,631620569819937550561581924408146229065048,461828554846790351815931310,46773405205057111201145584764693657559904408958447,3451286242650447399474423058915826242341905874027568578197244579837427,46773226782777258386970113329810858101494099113466,696973397598874842206263570364167988246015]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 40319016817704735837250954883283613952211236603776793813770470172306028408788365441110422619611651429330542454113239704228707986382137475582803411484257183783143082646845902835770558397645405019605947419115070551780874280307268442146543161249044717276486729173705782665307027044695837397879770588474563444150292391496693860005150088083023893228522061944002686373414106338265742065136332738090800643460920286838352658558047184934054113702461449983122831758206274640125567553353912999534276290412403045406342292612634995538177475474203231440653414066021762274806802058836377236317725874169960605345807538161615401502274781769448011857789835083801265367841934579793660332272190010308694742676835427393138265330241568367751049306440680113627452371653647701514249765269433856554096540345674824152664759876506668370864622719964237167551964107182428615691387562996660357963113117808631443847829860924491050495507532999707677127565176223550882623795425582794951228577369791414634349412962115564609852469240533079678767972239117463046221600970236272175621599239666712766321024211335206162262528762935679644684044055162105518291716963954234989971018053192167156776140963712749538809480445057132548780000215522875940677639746932966434100118721998762074592060938354260320469433165297290971254292957626019182826517902495332846051626769871781678957083499436711890185136349741201090737386662832423819555100589127614906968216683744458645200539068829472072703050342500965909734273252506469272477629757858503991170762406981916611096350637282432225744094131653412067007166653997075283526586524411517711814552970214724849001795806253310718153557632654645532808519931829719189891659745372280557170319334742673678706912740834548693296925587043911676268998329548524955743492521372839683677678263971369097480040612766048789738005136820155400038432173279569405197982885034203738292074198195194903766136866481760643389050930622647475228453872590531927872457266123994280312870313241475053341305592107407386099571492865308484456142965640689163506540345526182516496729665911245967615343041733865269828141499416914545012410226093765243983188127724307533943221785286443804529450983533562332150638932325989742535956709797325911079880618229046202026447743470689952555680874215607251719635477531583225533825214367430113067026903109733171644814657527664493968738418772666364084226731460830048951335422524409533449954565431360666339621963748323088851101919098561040799369654400380367375557480128978964316133529930875292253114603903411391647696154761846466467149439455436108584491230522872863592954287935330819315177596471261225119265894231300411952539216096815546400732086305672442088394212271486363451856495444768920187248453882718261410591913733173407890816161960373303952951691117503979222015107077403497892239882847016)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [5352810475530195197255447207205785526212360070,5352810476194809195147905143657689056352532479]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 45693788126004521256261471735639653795056197389417917878249335214736953988222996108082425283886903012482987848063548931791415105741461200335100389556892355289872218539236887550424182382427500276880156099699493498007282255377258024376724271084644007663882098568331677326433428240778811172068143362950480214966683951284247668722371073746679888693883377361923606662620929369113756324670714193821394847369060823128570341886221742900967874895335675523614638609084387222188689943953872309691418459957808709659253313472474346418431303100538041601553193160111953978358977671464083009940639085445872181783755441814166103469982136084554198619581332501141967348099748516387641048567877931539733661202118912465566444171834910376315559766392920586220643443933464090403807752990880558236492035097280757420378761325010870103054753259313338444375763106114776595498260907785198135114167203132058910712448599815901672780656765606033373359694481391447751258808304669078160149512112188807959232991105288106722861220563147666849112358249207508091813249923328282487757535498692698037866407649153280183293470667119489015575006069452726169831117342505767958712484917666339241896681950060491850924679911261175948835873908463027217266353831342774845644520058316686879168730834231533066815414987193252398583220117036183558275585820063765957509308383947515456410930575647134476218654619000115715919623735072532188198182822204677438072937722761482689124893518752355125111602182336760024291703074078296457075570568590267074180949608302118439704118082061192650492814629363034547559943320417446233636862757665175042078535578318356619626176383475586401731049907721460250120095870387647844458768545722418199611289842490249167064463340514711400952181296909333951571236669413590214109530737770756722163619627821500359576853560003101276173471788344941325789635612548636672636865024110736535812918610023331315599154250369510971491890509069350086527382777941060381728401971138193901080050576296369189403081291962574735280165452881861783049201832207373829717523311478380581386987214423898364528272011438279775049772584570877708179367837278995126415514990020404134023999940289614146723192991688109567847665250691969468913956886827060003605982622675791332457486624861686108219912276989410537031508029769055810423516815343200931382257620439618505631534806644417022136408333158206103556095685616628828148911750754882048432305395993731668487320509409361184123132360032938228392686253990736138207095456726576163094964979234496730686224642493631097399963759961308995543551514130932887966399157149082250154775116646543352424391187549248111465019975710280166299487804119428664491181080119714536100250746262718538960339535345207896175694488758206899995858532332565061292902542197806899777589412358688907466578124002155825368)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [9411879924236797549748149220407752]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 457 s52 30720 (Replay.Compact.unpack 457 30720 225946655266968742800823387856581905229682964825078367055079915064964247884612131115898054745898101500045683214244705827073438367248418824525257111399425060596742812834690688875263328686482540783721422483982004168356101437630141259637611908388122070545441201965301703797867086250965988733160457912107891549197275295133305502670111299529676226993463548254003304297431596576239148440250990631576226857432342055980402992639291250977577136770938492493559706958720031454574108625330630422301979681708006117640951527110096700475415256833981763758912760998575498929863894042740505813115058900139805206305111731754566951339004533923533703417137060929140158659788847366157560526272262315348891696112950304848639369787784918098557613209095471639953668829652163732067773250163529914254821886037622177559499727562134720597790647711964451094350405345105733456940937117500116126786680976146201920414310554302485327230579669273901525366741866866599151795619083135161630299463308906569549353676033892398635860850322788070197569535227042403314060290235807813891532293025894113886742029548823631913792872894283452403607076310650640919106193719777781866008502860315109569759257354341715214760301157795743045934364942136625811452309684969267382368038874350701004727330782033751139240572386365239217283803214178373115272072759993601067597563006224307141983032471455857106899821498561166177794976188478553443698997106775719290435913442968950682687052946961490071499890790612074057177439311771098071135319325472298275233213863435251530469726849563108623496328726870441429514779001386137504269900434609823148834889575063522661641528090748750757832217247260824602978848024041593135760998538521851467473427306210752319888878449336240926794657664281994928148124031580678754788380453950679745340449109020071214548947283863518938562210890925756797210501058471449896643560444031915483502496535331246251017915217405919245094623549271416084110971178491890150820581626718973640464247609802796263951131302479118290919381916878392723654898092167923097225370923600684846424237260525068455507583208418268753125285643156255200645280752710389710060064412129573425368344421318914460631635914689901366016470699226421887006851426217929881798818588472511419900808240493329128178553507435999658625611289951060092546469140453792871673495579815818307009358689435253748098817823955908659448331574709141441702651588949650781727396453376080001058601359832982961686907550549203828446478327964282353783840302132070555749432975908070846965669989692275087491326956199394068402759718700178969)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 83076749775242868428413102083014656 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 31176
  rw [show get s53 31176 = 83076749775242868428413102083014656 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 23 = true := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (83076749775242868428413102083014656 : Nat).testBit i → i=19 ∨ i=20 ∨ i=31 ∨ i=40 ∨ i=47 ∨ i=57 ∨ i=85 ∨ i=116 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (83076749775242868428413102083014656 : Nat) < 2^k := lt_of_lt_of_le (show (83076749775242868428413102083014656 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (83076749775242868428413102083014656 : Nat).testBit i.val → i.val=19 ∨ i.val=20 ∨ i.val=31 ∨ i.val=40 ∨ i.val=47 ∨ i.val=57 ∨ i.val=85 ∨ i.val=116 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
