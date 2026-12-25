import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
def a0 : List Nat := [39464374272,151735020720130,310099059052547,327691245096964,362875617185797,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,59379802542093,332092513292302,340888606314511,393665164447760,464033908625425,340889143185426,393665701318675,464034445496340,393666775060501,464035519238166,46981746711,49129230360,62014132249,49129426970,62014328859,62014591004,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,512419937161251,406864672362532,512422084644901,512417788629030,107764757401639,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,525613538971698,406868431835187,420063108370484,406868430917685,543208410681398,402469310664759,420062570451000,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,239714206650433,486040249208898,521224621297731,486039175204932,521223547293765,521227842523206,486039173369927,521223545458760,208928418009161,459651433074762,490438295785547,525622667874380,459651431239757,490437758652494,525622130741327,455251237245008,525626425970769,490437756817490,525622128906323,490441517404244,486042933760085,552014168559702,486042931925079,490440978436184,512434434576473,525629111111770,543221297156187,512434433658972,508035313406045,525628573192286,525630184984671,521231601340512,521231599505505,525629647851618,525629646016611,516831405510756,31947657317,33021399142,31409672295,31408623720,33021464681,31946543211,31945494636,33020809325,33020285038,33019236463,26577834096,26576785521,22281818226,3664450022650534889795930886259,66311590004,67385331829,65774129270,65773604983,65772556408,67385397369,66311000186,66310475899,66309427324,67384742013,67384217726,67383169151,60941766784,56645750913,302267762492004626020765826,274910391472259,266113224183940,266113223659653,266113222611078,274909317206151,274909316681864,274909315633289,257312835670154,257312834621579,257308539654284,556419732115597,547622564827278,547622563254415,556418656276624,538822175264913,279308438048914,266113760596115,279307900129428,560817778692245,547623101763734,547623101239447,547623100190872,560817241297049,560817240772762,560817239724187,543220759761052,279309511921821,274910928015518,274910927491231,274910926442656,279308972953761,560818852565154,556420268658851,556420268134564,556420267085989,560818315169958,560818314645671,560818313597096,552017925607593,552013630640298,3723878398533908750322635641004,295011697808224143180173493,398064284766395,398065358508225,454574999821002989960433859,468433028944073,345287726633167,252565733509590738456048842822395793619,111413072084,102286266581,36750057930947762262233,111950074075,102285480156,32470161148251430588638,295005647095979992025796831,3525793483219698919142050631904,1938453072505124126963317885607733932200161,297431763849446150641553634,236971304111765484544889059,3723878398533872666546276143332,3723878398533872686337485443301,249909873983393047769216939650610630887,101210689768,2828570663971066089,112486027498,101211738347,28558900489821163078034899139006700,3486193907448872443835126157550,3477198968457203951,20284875877634163164006128634532085,110875087094,94768959735,85080165988320244103218655056420966651,27747505070471363116819264557584637,3763492480381300689674971222270,3050483746679072898637832458495,111412285696,1911606726309908463647973576962,36749247256602929565958,309521907741522755330183431,10385811967347694962967165753135369,2466237714718169757560147808522,2468265072334999820,3855294611787321613,3098725050708693262,2828570663970148623,37339615071783410503955,379621450422038109478523160,3369037809532735769,2179001770368223919152820293915,25962752096817538851023880478265628,295005647204097169408266525,30992789678531565498054730271527200,39195906340,319167042423459685991584037,24795162540335207420198,324003336069786156507730215,30107896891158669955368,30108185121534821667113,30108185147923100733738,3134852824983638316,3711348761659150638,3711348765417247024,26861305980577678692657,31584104822205691007282,27451601799733551108403,32173968282603196322100,32174472690159508328757,33650104160455031427382,33649960036470056161591,33650104151658132017464,4143711926126645562,3351060798986621244,4215751927441756478,4215778315720823104,4215778316257694018,129756600832323,116561923379524,129756062912837,402469848453446,411265941475655,398071264022856,411266478346569,411265403556170,27452034198080779260235,33650680691583862575436,48110946184425621393742,3855534333513404752,4143764709665116498,4143782303461773652,48701314078768254816598,4215848693592887640,191337842970969,186939257491802,481643276636507,468448598135132,481643813507421,472846644646238,481642737668447,32174977212080062009696,508035851194721,516832481087842,4215875087778287972,20771713134087215073809799312281959,2047375332365407694500056957029581749096809,30992789678531565876379095108882794,2069153403604909313644324564816465576989036,2535609505025602480425011155310,25962752060549764298616001279267183,101211410800,111411237233,102284431730,37635699906033354150260,92082573686,2416692306082340262381890441591,3773381483992414502928971338107,3050424501049752422387882791292,2466271564641623431916009689469,3763492480381030438512956445056,459410703171527897864081794,3763492480381300654490598871427,3169357424292756897252252848517,10385851615283155049269660640612746,393640733708684,3224852227480261006,547623098323343,3773395996563116707417011786128,275160580959274943604685319674409390482,295005647150023187554439572,2476113429001218344078231376278,251482546378110312668205463,113023685035,3496097431305398786334775841196,218036108144396020681719056144184383930064440574859489677354201175021692359086,2416686261453242209024809800111,2846466286233031088,36750256177291491479985,102821302707,3793203032468739777818262507956,696982703330798930958641585321491863441846,25476885445823421776092824539730367,102823268801,696982703574227489305465317472948042207683,3723878398533872666537954480584,20284846161028591721209543445680589,3405101791461773774,309522645683396082896179663,3109856503267827194049862635986,4233764126655844819,4630230433353634260,297428516934245611226206677,3733781915305984529824146788822,166173703189637101787670385428721013211,309521907705489559727772124,110339330525,110874169822,4110115682525797128192438309343,2535609509748563508814213517793,696979375635865440794415236090391373353442,102284235235,2337513710559841927693408276966,114634297831,309522350427347328759075304,112487010793,115168023018,101209379307,114632462828,309517775202462680950510061,37783526058004213338607,112486945264,3733781919438559667069225144818,3486308759976618446889656783347,169494257635361510844028435956245074420,101211869685,20771693319789193640304440762831352,25962752021863400147132920974053882,261155133526665655663464955,95841587709,113021456894,102284038655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9228592903097047536549389404077390253516882011862591173643343754859806529752906985438968333006261487826257259819709627402487009488892265686634696556933605701612285821087555361020413289751573389171602419085590190058342696403133218299714366012290383359129120540101189390881962549415321995941015758104024329651152374877037183641960368289712401049884009306717809938003412020008732216406461732158809247768437974840160414369814977298749660789787250285618211065729945666709872411007652769515875584817681524286036615159279717992848621192965489302753143039099767922579185804028631214613039925751119458058550155175400425823095715832748784368141259260627286623138536491452836975308040631337832504003391117094464924596559732199154696011275950600311589586006331717878034369027776013632311841842928806805056801229503084236967737097408369019993224785111999976723417906545130930967318106484590400750349090199522499822165076748251567464878338800093557649229870130573157015474614765904556567096504564312788431175851738706495022905877757622631961351019145871641591920249798140899895877569364651874923532567259929887365511632158422089681388609535812578925216993061601059015233503387951752616976633910211809966963352945011748180972732272662440815189786353356508783299194728888642205447416804190877800295413598142492499665637133701823959764669201841613686795206127523997551440990311868784843006059495122676580677548199809877890357109723582011343595819534884609947899061294274196858718862197731649734806462560992257992238992006747301830046285167980352845624145099115275607025273518551904268985104079818047153879961766616805937419736123329409104723849496341577561943853647039681326085256962039164442936640137263719545804949371038826030455919539762030068947679418830926898371963065731812164925695600284439091786669517501476668451903111174531155415755281989690161231637244770287361382455900522566199778390439731620286058253038894436628204057572255247828413801483502004362059273995793534967234156142188039162867467879849007171735010231459962039714914281681894437533041982948535114715117361439561382422261825712755171860004202159736790972764820879184960521505083503750889652603815523482258645824753887449267742265248764935747954843274084447600763799021220857779426615893580125995923202637110851395875348894736574537633743106431410358293265759681956654249696162903083701531041556430760440902759375404452338820894693768600443106233063952640501741838749885853730084390297379101765947394535354879230989530731203083610414392828473075864750864705494299644634040709986083172582360139256031607377182715375090492559276381274469224749957654326248981433860694608618919641722432389604314689980869265229077929741813100671742370158861188980754280909797032647748813788412142034222598103133888265690826677361870827004781360002529277123943429972598761794451474793075899095537182745111901110884889175643109623258457514316980100437618873723035841585947430079251620882443454072917374572913807661099390194857825304632366736566453972246413684541480473746048444996093855416535823664568404505042447823497851118343819477339140411091705866101087115974866429406530310034426820911590882140315043043971311729544537695754257490673744945843324552779818161422457786844055302289104690187819336439338133870591231805795769888217279240145699453275364440213475960491486589492553609840309058134420693416977117881183658943143491667362075753355807802711949577783451227916512116214983065428404291908556052890016859192774138677799768333582760270913465749918328025351370601161972933109117623148340106559367603910499066854680790497517870428029570889428597560595153935001687080541607066432009458369863949670392503994467753348152162535999737106338163782813270772409048456775225687265106301049842223042029427813373039155122446194032216114561969735700895425747110267525333701273064610670265156071481289310492074090457565562636927020493579273117344652857348256376500152583838856201766857040100629663768298294753958793973786022746713416993266092081897788753205983568127848488105952718942773530332956050487312906898098169631113453862859342658076595108143651065040323625505676009124037894337238935762007342445090377306114)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309522350427347328489656832,3783299521305122741461758972417,3783298311640982981925326918146,167502200840368185860295686196086313477,2900663432448315911,167502200840368185860079440819627004427,37339615071783410504207,268413411801764561581511186,268413411711560619584590355,17525992690126003298043480203366935,302259202013680962824376856,308312096280054001072411163,1911588588438081488895001268765,2828579462211572254,2139403405146746744934171709984,301051014243997462827766305,30993433484732839216586597277995559,31732021037371931005481,36750112053307322602027,2179001774795568617424694121004,308312834257920928134238766,30506001942105612290022095569293871,3763488853161065929439659823666,301051014243997454774669875,110876398132,82955899445,92084539959,113022505529,91545834042,110338544187,3909566521305731644,3441099793833660989,3909566521306518078,94768894527,3333000191993844290,4558164037853516355,20528274693979708235415442967007814,86177911367,115169989192,91546620489,111948763722,101211345483,309521021829358088429113932,2900667845796958797,111946928718,279293744178296237845058134,111947715160,116243075673,3441099793833464411,543216461877852,268413411711560621195203166,413470488450011326327755361,309522645665377284733538915,538809288495716,102283252326,525612734583401,101210296938,2139419128709628192471013134957,3733769825604958437173826884206,2828601454055199344,2079929089491877701312470159987,278081423725371495029707382,3060342529211794655077980967543,393664624464504,372358007887384040822149754,3477168178373071483,3477168178370843260,4630195248981480061,115170382462,3723869932510838033847187837568,84567298689,3060335275214119078536250462850,116241896067,4053699299419361924,305885389230775280165589638,3733781915305984538622387294855,309521760131528172884660872,2386991418316611182935186608778,30505942512520507894589773817057931,547622561387148,305894982708713084797325968,30505942512520507606339600282030737,4053730104537191064,2525703575124884535462131929754,36601799413621196591772,3377255188124370147898277368478,309521021829358072054551201,116241765026,3377206820907361338047855202980,37340551996459176792742,30993433484724132335303426693501607,4269795122701570729,308309292032646041167401643,393664624661164,85075865770817532453668989702746280623,696978714916476474264982386933970236347059,268405146561409287078220468,327668424643254,111409926839,91545703096,309522350427347328490181305,305885979526554850129711802,3050351964467305630943624696507,2535602258555117275268959965884,3763488851832684163550658040510,30505982130228542017157719531492033,2228519375481486008107172139721,658861771611135318039917327314737299067600,309522350427347330101252817,658851136975565636971691910924628455461598,116242682595,301054408678979835053249253,113020539622,20528274693979708235415436524557035,3763492480381246611295070229228,301058836167914263832040173,3350812277410796270,301051014117890070554481391,301051013685478532941746929,229719520333741153487622898,20284875799048671740443613452079875,308313424553731295431004933,2228553230422868340097043960593,2505891698054791874441326793490,115168154387,3763492480381408725489834431254,2535602259293131225977212670743,2466273990020489103136084235032,2466273985887697764501454623515,3733733552221550857218802979612,696978715159736631650144885105955707687709,27894305572724049220393,2188929472002876404135522210604,3050362845242548135563302146861,28558900526089675608296515823440686,28558890615315806407566541582209839,4323598591941186352,37783417958417406104370,301056917436033109177439027,301054408534926234663260982,2505862676308218940559023149880,25962752096817538851017276697514810,2466248598445738116050577986364,3855518929074492224,115707253570,15659842680596105442085650321675081,18256308055159443653868521228505932,3723878398533872664338930373453,22717170371062338806881139238245198,4017683700299797327,2139420337929748923379275764562,3260977809439724373,2139420337929586730020476228438,309521760131561166825886552,1911591006289756746950906516313,2505891698054629703074910245726,115708171103,261158970269176840963724128,16949922185389086792063238585050590917808755564,2476164204180790063686679860077,2060181287704392399250813883248,85075865770817532453831128086229947249,25962752096817538833002884093711218,3763492480381354750471275680627,2535573240645719407059767661428,305894982168248144163705717,229723652836803212342006646,2228553230421985696149980943227,696981374102783336584288512231770889917309,1053661210185349227376045365359784155813661285697819520,4630261234711532417,3405119383649784706,14686049306118177408229581032952708,3050435380791725033106872865669,3050432971794649077610860647302,15659604969511309263837104999994249,696978712888096815043700384670390925529994,85080409377229438570808282338099336076,1677039787589145493184710281564888775660437,3387150241382492785279350117270,4486062470865818519,551988664079257,3387186512698874105117072888730,305886717450398385488663452,3405132584231768989,4630248025539613598,3367340786149004507199608329119,2047364698541441415170712255066095569474464,205376111140952779020607747143664014246,2466237714718043650172706362280,35274390528624593081257,85080409565408419409273415886410093482,2525669720331436369244125238187,28558900489821458297999871284515756,3773395996563116707419159270318,16815404409903687393688016553646282997443990453,3405119387944752055,3367343204000643734258934485945,2466237714718043645774659851194,301058541290275644221690812,33945288105427861017534,3783299521305050677263940031423,461828554846755164491027392,305894982708768070848746433,3060342538067312797524101567426,61149356139072222536005628373580256195,253902021312825652406752197,3763492480380868238557358756807,464033369756616,261150115777978264850502602,227301668694507496554763211,252578308395567444243251493329087108045,459410703171492704633394126,253902021276796855387788243,3367337155829698736959615800276,25962742186043669650287302456284117,2228553227175755047148752344023,308309292032635029942899672,212689218214041012613627259220384060378,92083491804,115706926045,4630248007016649694,3377240671420984715371491234784,4485992089236018145,2466271568036058467073384289251,301058098586432271553434597,30992789678532008598214867998970855,36749247195020614603754,301050276302176912354677740,80427705743796209186721612236208444397,3179184782133857213492353766382,4630230441943569391,3763492480381300654496773182448,15745023091536398202709564798879574753651921911,2525669720921750189614031705080,85080246801009736745679428752467891194,3981527350535787515,268414002115584923433702396,696962762638974782829834699979537490383871]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 143109496397840921683863995857300679023004591394856883946461481401334427914309803087535382206052316873997535118899888350262505373182146796086762336142961174369593795656268925037184696320030215087960638459422548276385510270017781833874839513089943094608199301464939618059115215381436690958338842207691914251125916882800302200021113502080302096129156943133870100242454326651378043602501099443648935094140789251714162508298014517585973714462601012765473095241575728646214752272805636003763163598948588109766353918165560763966739858456718984813106126285215992900933823307670298251170648266476404816615773298633287083773258349168233407036338502558967986497433330174578469695797784602067278447183921542301326974007053397545709466126925376192574616059714422728360867133120089893561941486079559325221231948471219715606220265061345446449626096493970917265000169285817409099549486432812515163299209619879570394341125635975883294036957882684861175452362649180781675277053680860425555821038760286477065061622774499031930866262179343245666474244391872614478295545582001475992932438987553429887011646917763559345784783024601103353857463833470037016041187632030320255449140097088218989086308030887993521119377599974144952188015274542659838353387326043483278744998623202828514452628013154855534988615982830059995868954917029871823475099576780624312367156605169809920996350153769811214508278740985556566339676566278596362692938389584857857652797421631075576882699668232797189380711849928618474927192301134640881195379077659592641308068016444913962392977071831429208626883326703378118471435641571832265168619008511377284686049984475578257547649757118599983094508816939814351571874566138453591404543131509642084748940601074776772132445580742331654772563640792348827637950105988153755111834297668540550996165443602307005247969689938809547705194608596763788503290651741754648965446396894141995296168384163757110289469157706912626012811046957592448584291762136814117286814490061767364351618922653298976996873694896152854971366940646644983789591573179085754472908699445185716896725175143997926020188444986590348905422226168777171154847542010548285310903086216308111031755942251856285062300579489435103716998828534183218991319126262318634343188456977908922584312662653138288799876856256130659566714027010239235286820407855907480006209406669720444304398423585218435212274718213009013411729474733545282401739520563492811257942679097836236572240237675859651434543178697109534205506913158655598044908123706296099814995087802928375771564239413737799342101980380219383458174057327779756535905584216310693951017152622108152973538242862224504265509833470383609300751679635492958863840257260982832018590224639827661111279941025135595304647911417693845844807601526867102857324891216517877693586212763474943415803923578808902451922750991046046306158119316511417355927924325154749528314786089095548868929418151274577407894957666487072789235773064409936931062007881405164726469133892889600299139784891005953939827676526552615480263081718319922710264502284962866979527579727795484521330080285737976739251537880979234825851685664163271930866468264734828127952411262526136320787714611706764886103669861443795543319627823236498773215818321513060212140900603430796119402945323843170027365218270383515586849472869612003740119147276416232221687708936393152730978990224338961593835725949829158257041453897743317408062722400639452469922051437305442784809562278748989992618743782228072013569652269089672122129455808295555004595456791886941975096265590384942572189583074568024453660457161783269188219520754830949866790836699798582152223866596610603662074957133883440995482060147767533650453665618495980390366088318266967507589308074817319191114689519197761117112226)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5709649634588562268607797672161985380414723076,168167706273830821572112055185643934731,305894244658814945802490893,4238846938763663436497638003726,2846404714655749135,2069121502376488532259658396730630276256784,189425375231147869802389764286326641686,2900654636356604952,105505985561,22717170368646406061383309932532763,3723878398533908695342758237212,308313424697861878548534301,309522645521213707139388447,2535607095586705494855033197619,2525689062996543793000385614958,309521317409670403855225967,2069142770024421090913625362110526580724848,275160580959274943605189786606227821682,277154422952952317414545497196648338547,9590186214076714331875960629623246014070559869,27585275527173273435013798521607294,3367452008653097037335442003074,85080734133502650473727616095751115909,27666474501114692461457323891496077,3369037809536078990,2179001774795568617424693630095,20528274693987530789730627412202643,309518217924320462598313109,208701534226686264848368706165713474713,85080409446555291025315261403993478299,24989127030200700483504968248890525,37783490024808610927775,33208156686498232374435,4053593749522486436,1742395269847870307938294691155754140341417,2535607091159018465829089350829,4486128434318415023,30830500685096632955806379701867697,25475914766627096899847910121706674,25477232093217512236695174521984184,9318321265368873911149021615724841558600435135439221462217,30992789678531565876357098164425930,291385068013400438760281291,16770857370669050256147540917086097514274002124,10304702164991478401066422056654031,308309292032646041163240656,114741616453826454426903715431179524102080307303634,11374420037250576941008571932254627284203771148,2535573241531163122596215526669,2535609509748473419240485950734,3367337155829698741366789117199,2535609509748473419229479867665,37635573774458804376851,23041728506161468240077075444700437,4053699316062360854,11419310163534727928392218196675337698314851612,162184477164676966329528653120705008926,114741616421123457884338242606159006992944555529504,169497097578791463902748609843067884839,169492229374474406633063186388715607349,20203587728492718965585551045694774,281708053610262798514525496,1393966072005891313583303992896390014178619,251480184870609704674923836,37635663831053085709629,20771713134087215055784415351215424,27747901236672262112155390320612673,227318677565578017557153854616320644419,302259497341747723753035076,2476109802223597352983478244677,763347065630030307128725737290364793984640191094494613,2900667843649475990,3098698659208009111,305893801954709855540516248,3437809560325716996793515025406424266336417781513832576945766173283751,11374757678450801153624793427181773904356873686,8631778233222851401907958941755921613209529745084804765148,1393966072005891313579614427823079652857312,3050424500902124420003460683233,51428270743479997838819843187676236007865879743506146632537581,35274444571820121527790,82955769327,58490900147502390790198005455852803569,23041728506161468258095874416711154,4100324599839478262322648716788,51226888491613621635336966956670850747577072737598670035883519]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 36638323503382877837224986650948985028400783040222662144153302918698481386709006262801234371066458855091689682151898515871594902388250746773112520164757859061188464572231752378651180719284371893597666704351412227482661747526673992609928689935262452368479849380588527436562063884819553681534700763069045114958032997805981500167330102013431199148708080012238727046069209023891142296581664874759346805388378274366932458883729000641385139264175691739171603997116086301980357106513664769368627882296496195219216733052149132225876955802788862103908686126718060698003472331105484556468221984195946511382411229154791433254855168942725449793832787872358710404076350459727761965064789747032742321071935203226961725264673392339596488804296712018080316907915847400593161227418335503111015860696080336823223068398311910016276106876969566755931244739821425173820614815609232899261120805937786415160669053203982167388042104342507847142805602414380246976512039756724598573430354059786338758016133452654124009935035096231936936888185913011447165139213280839444110675861832446169126568285582852378188089647676342710991465527994536716894979476583252212066004451546485922243733242045519436815511276358705659743692305809276786101304901432622756995226459526927612464840125723073865205248251288824059808537067750377992481218346202503063845436961914484046040906396942392104259356471873592606372493625098105013981216941827641078424942443597235325366421845079869364507415138843045443398062205267287680642975448909816487016746941673822125517644320242184202047989759394246265232643707341875128438651884205015012385419035107853064821690262900981870197772617839385946805040545062614233732457788450034989705863997797838112193029037963454374867965804861276105439517920946547673501061845240531729314797091170542011209581353563074063917824637264885280134761889773217683340582844297465336176486618063391577458554596846358208079209358244225071369500212471623721707952351053813820183296699472158320941551106694288481145218462587030631757971977356231836802467528515466970163673982808398859414493282923277596870062638508834737858193110160764310880180749932913847052713794937591901161251844162180344403290414189954323314747002177290970981625468174310339389762363807794257624375402044550930699448065783534134401700695080329383444309111326417514460572203439960070823665489897663416424964862927361848692706972595190465617502130952729191931589471335456864064444742743966783925658790032250774333820443341476309034747318196423738611440893967512552547547483244910320922503912170630575161446092657828159022255156004746883846228011098022756779709794035754720237371709694498805084543985924368198561594567777061759911104834882462506100061036380605381473736356007299191743182348601726207824567205890825718400546513022294643412168433947190714122233488687992299142070976185219177006350142981712229462969878186356742871299184359423331758401626138495889812197214739266231872166413998835036735759589675121950337424966875171174736030372946060248654)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [416362875799573563765402874226511412526592870653598347145471727212,3367345621852282965716307154575,208698694095027766174269825506937116304,2535602259293131206185730709140,3723869934872273547238477403799,696975387951878086046353748768245974439590,93182014847413144921232809157460590410275504953212,1050918904524400044521392013726347172648837,2738401902590596998,102822352775,696982703330798934589699265315005591984009,305894981753857576091785102,15165884363526664913933217090616767803898337167,3367308141019678125708655859600,1383054431679978786105986754426174951954334,1862074615562820714625625528223,27941626130009994526250168009355206729557789822385361670661892328363825121,2582561437629287584429787804312780712727057428553369769424545994669687782553872180316440601675916477873062684188958398463]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 120353351500675619581908347439390019229041475637405058112714406150027952056368593079532234752056481119321423974718692105663384293163313583044179278791622073543838764785098551442140169608681497738523486382876891019328376094604684713097711825442205233844472486159007705397641458950087147790883883605202382584605362639544179207177173825959479523558763370018239243400242593192581338042527066168588836244763132350794067540111072546342614561613783688829563809070976215893404819284777454004653797608048706130050199209253444372559394255175225564382736145879552289119553549008866583646436889265323057532347810074183175096409542119066830450457790612522326365516536293483840987046139187881203544354372540088130764099615492917993863796658955559212322927293692310979981130924699821752702367123421605419906620049942429734486369956720366588934927873327404398040552807018711580989489908441460902065207937959607780815813768194556727287648014894940520358408680572180865964001540012255423446824627045354311180474283739584665709587732907721702091774655635235107754349485755971659808128886395374645991354346877535655378192862079922622661995542287624891883503088040441343085409775682503235537886299963488005495243843839759689153748831122981622653961346563614629875301745843306638453467485201563323537050639450968194025575286724605214290345660997722795497686201989875113363747570335464419363374546389735442752690574657645506306316098846777888275641921799497966823520728407828234763392122795582289662530294477033622329254936215167900019673981455437644515994914033751860633833470635675383307261672270663540678801200179385898535366666110729726758927279125085607271487208974171999732642293265780800637029609964820913328694112471338841843091081935614457943377843337868716611564637101742442022169053277243367855559702421630966989692846102108603424356218114283499505557300273032093475556318601412192863638083642014329521126127929677360224117544902425543874854054153809729394344412413745314902044521544763087179762120340967636128944761164711940293403275184197727223832243156823548767662133374495404545371551896854688906604225984920950283405080752701947271466061543968480631716297215801890008404954467734816888952995626983254383734427222901690625620031164010372150162206740786802957151928444311803512138992265646738644603698071641134620724100058896075650296932117231994731690918529594454543420465010611357636297745680033570776928930584527627230364152412666867477976595006028101036557999083892953450497658240478425637599934516344486787646054698338133555864227890825189432014865925633216651023934995218854696641132106987727277844403925110450711548362740026827165461870996349528212637491160207516470068149329585979764279977211294591185201416951259254052779668751693935058074444658171035523314821858592652228696620417965083456648884042471220)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30993433484724132335303425351325865,3486192702064917774345849051307,9367570668029499707731476739769147389317291459061530368179,6204251408000324397801489962353763614825372072868810496237,20528145920411066880804085843925233,11419342835955294181759889818527403534814976252,6204251407998584770895950580963245950966300214514311141713,18733644194633106411679046253890978254909217112,3729330174547204445,50825227534339023779108109906454916180458275797919295930276292,7577406312308981760639586004779985997364131169334289111503,315254081760211102745861437080700167851457622814768335965422283355094455248147095205002943024744571758384106428602879]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 31336830335385519298491343846178097345278727083094617891553699942953084968485497668001464539728848162356551518878511116208487178845275208061696205473064588014877440247047355626165902560308848455295198028949262204121209856869268833411852500091795674284321134164866009526519118415146837627518517312475056289840680067806459480736427905593895532640723035901793165405534751111989795913181408613953645730814215176661478468067490692778698423305518090190559761230447093495504361373279599246098966441536487063607300152094005069953536607820205704877162737049569148646738031407796487070882468133404645652771607634605946006662966043659839656962547877940193710552723278905393651368421628025013457776305270651962416045947064662472206266591491244141026590141775198339496284516723291174266262182378937655959330581191100127753852847436601514945857492752362643826650053825269462137453980436802929943067395636040829487515708420710785175217922495382170720612381164626162328097131557702852027565704599360359728716498467516125850724978015368453077015925434448919137715294927205440385993676343009812662643910857337855882661301173919739771215509742363897671876572892128631206026145706787851112875299691173905308658878001199481333755057267163393127579230046946545563583636005986170496553313886805828799540483117970912807198001390512050807647456660469431061221715146067247354430298024579596197418705198204490996690139795690683461275369447753940002763830881444779661815349917306412218137089425317636809802408847670798211237761767148428853033792244072509308161391808101998589035683236141418958007712015149369018457402022418423156686329998143600380166098193852992858981280509678848457184488127125102369454609519308540862078628748459983141943338404569177686220214208753630247308129133652032107625385399317109527275407271991293399209069472172841785263357819992012119965104607309289006208460357455302433901604367269400476150391187030944923951678899958246599360718356854565500231461419236642130243254109337779132714818357357347927231864520606785109948417703775573633361723253993243782513002424418464882750793604759739977707642332429758510122779640605767647816633465805638554115913962168927437638699524669904567311927190190392642444586624934850572389339607525068022367823585291395755563987902507674715755031468647572203267949754453466248958355807232427073438854041563308704032353285159050401840855471952891629378991335803512419598027135205799586415771866329060914765386891282198868103249010009708639858796757870673041073231799527737929138368586235554676555051129242309238179828176513513424626748672277225942381121518111955484519766778039582975932615967951799370514971151258917497466893899257473374902315010766939510093750229004067601138430624315505023508782276507647380992227515429111028983182016041100822708456)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [225993748123297664182642430146966592039,4269801720039971369,1916598574063458259509621684160089956555311,4558164054496516656,124239058510516860380880824730073782410013447952960,302259497341730127272024641,850147472785503137542518769440851415044671402792327753,2476109802223759482598521215773,757354908202952229248404997141960660195172181246122872,302259497341730100159814521,124604166245535766366358273303286643075496119245696,228896475798192665774330796076100793439832243548686280993482120661157972417429,11419337388782780924555013006094598384135019421,2436534410725430138979679411102,50825227534339389912742779381495487168149416003456400070450123,2773168248785530329362929949644,4053699316062362581,562818807713248644365386510459181206391750809574994999122764372956,30505942512520507894598569910082525,30507200259600421840957867420294110,1245246173094829923471989912035086357910735361941445603,28272586371112419149977211951785843855789484778444382991781241954358664185,85142373081552011709633933866483289603551694527487]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 129669945211769950245555395509138012634278950273144098880387717006616156441194366777611189762495560050349008235537782679051356259887050284584979447157292045486133265505292233158662003475662497089668578227506443384050390713711221279425599461659174800108375966878812885293563415261018921500079020661287830931222770053516978807295631926484093576667803202901344424505185171452919839087029263086190088247390170443528264909708248122070740822140929843472180017146362942624786055358923228177665434083740697435943731336406169594372862809075378050711769165640240521775063596175483221781072493461860762879107791541607138390543509669359710451414726525642501266096362067294451152411906461871838171304441958397598644554401343944014182536082571479716865177874598316513302210421387527570905599223531069265463823470380392726019034335451185135232285433039938736078969754891906418664906996443921416834632349692275122580113435683535201485758554143015052064681703317280096664649043673850267982370329763047276617744742746834755526080646319388577407990611647076191770394584940874014615606215663078972170281061039984919480939128369254382436634861659543838512448948496967592175887590297519083321226983497176887420496373258030054341865079350974082989048932447233875860057989317739236240284124010636719734886514819363572151434424818343330104490863976572879286933953955006154910803635859533256757812262793275773383362540065270047486291604583088379775636264756186618746808621830434449751457660566386238885521870323100977273331283118196438513546340999348270986630991724496955356880139065608656658015470255010858554311762394457138451478156682589050404477091299623845583472064946767888672375138307986078466031120626565688576769315362343218158556501011802718490994435412742550052805879868363977342745464883732865340603116726784598399021242361767806823921936467312694819704319476532462366544328427688100774911483488826210779431987247293833991064704637124425547201444306961073687116793691352107936109229635707712361261104881406662487446592268509214244922547582871229999262448007451063261516145668551288639127732819266030005083947339961528639607629252948064987115786527134438016359723102763963970795101365682647553288997274911462079878535652381189207452351909779675025445972481353757496451372885374296464777101564570256985276785373701851797788004727804804501674124431481672259765819465828986358888712346000818659018962686385921722146902113137474988054769342237871650016535693184388420462100920827053951988539318388175515392579465901140165991956102823973283970091981129122176684043847144080920373797072017690050690347014313028179699446830404367601856029696422056294529939213878304738214211514485065545020367389695879662049075318267199049613841792978786115913415703125092233627649851735286788565187435151596171592661349388488670112958589477190058403600)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [186110175490105579411574844420644281364,301058983327531287866416150,36750364263684964391964,1393964741804221002479084519859043618004000,696978715322035523773821349377396588551204,115706862629,3050424506805154581182138686502,3387157494051966750919270112295,128285999087451177309632143056010091560,3152895787706752042,13738620298054461313885115237059477290586086447,302259497341747719458069766,1020757327787148053724497250348140473813813410205932816,757354908202952229247431312731594516876430236151356842,3050387024349290319082009763244,512428528082363,3451282953047182854468313962907842541971422709927032659033813978553806,2535573240645593304058561535439,6277859090295062481441245644884191931028204655655011655136,17526121502389274152722544131087841,696982702843813091484814840602585442426349,2436527157022794370221465083375,472846644157936,163513948826715592325604758328233827828,170161873994442466032350045905738472950,23041728512206245416510369722670583,5648793407489426501032317087515874307066180750440638287022755160923647]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4385062864941245255158637982507979947382875197865884597669128335054149740704597116506790198940869794374020863956339413288951773643270326898102060767867312082305176742385153423495417179343969837497005395086812043772483153412038486265610113900518606932612513325088011940218068581067476994331186642950441240100295094038787246498951213022387493070582704929582046568453454940630903383431053579595733772291399600495096588641234980450427714346916161758034174636958691228281581604274924789387259513622091972406991659633884321770727193842734012842170452511789906090500589728768184081787042008200433738887077107954098400541523944794907073010340024211126731266977485563065159099165198789838176736518152497980570393221267675814713898865992808115424969637568393339100629928058312505421777172815274064548405092182152894591341032201699414952823816935748901448534063349160460666540596151294468618129610492209224199157217138960069950855117543924355962128178885482681134946720966358801601869615886598201787925870574152097514838257356666321366942763113547493103011136379087428520295146135873418795155078628967029259762048176667359533320285343653350104875078617153976562891754551728150025423776821605709480807203679774041591620102098692361951718112538871797354454010299106624906101861706929216027605439839573110908999338204430864115292587040767503164242981098013120108060931975946432866236414083375219020026551465335009323740935046727008357515379436547904984398629885709612114388337008426974112536985428877001175921970867007326999347100712502929079487622463144089678665559999300585280112704150248173091800685202653667261959520781316458616099863398370736155514616292670045212407296817891989142232152800966113641109786816892818089856799602782494964678855230510325781032010605331737192234541798503979552723470581440749110516888257278182787539972869036147483405076111573294947250643617004689793399880363703048267377123698986730481196954434734143570242155787579749111483712123713526373814927638389907737467572121251844205406850236234933195614851256423928713788217342037893600535913003474330057178278797967121893973087860288042507920017297959881464831762909936579248084173983031925211004256445998762400539791043501086208788123817044027731188380480483206523833360304386770503124949420074182845881690265108191727681464451129728866335631498166346623560479352469613704813129783047787533461279280340730493647538423476749110693328498158866892806328111548179043315935891449153426808664641941438382190663657192181846390705728470416740034696781180273959649672957297326163308850460079063450542211675580059720566943414058756287128617676781282561476558078122591085403724968461710453005558194883294535869942580463203303486373518977096455804933770727324893871761923106399438474751313065017279758355849118296672589527692814804206899378000691103202414884691156113718726396171875617610425)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1889955794154136005098758281581500826368255000481607772880401268453511985191362073,2535609513438380744113234320923,35274372424054317784604,50825227534305770869968836538504032175440315798577887366782730,28558900526089675608296530587426571,233954513109726622583165178580992696076,5397422866262004092265109251983708565042503437,30992789678531565876357098969734926,85080409446566175637804836508893454095,4594223630059446033,4269832506096918290,421299992220591011485236829239184534195936160463962576179463364371,128622001972838703565266767997045593858055806623519,27747218134252147842849,3387150244924393752633693904675,265991427100954327112654629,308311653612226236653707046,2079954478262363281442927648551,3723877190198438995841274093352,261155133526670056931204905,2535609513438380717723344641834,25475964356764217491943253638815533,3477168185889267502,296222099457449857416765235,3773392363734387113647961415476,696981374102783347463882910898697907347255,2179007819424666690570567655224,4110191854149645906175587262265,3050424501049698372588841574203,3050428136091370625695794995004,85080409278156758284847949072724270910,85080409446555289696609179166680162111,2525689064472805861821340196673,2864621454982061890,2535609509748563508813944889155,1388501613280131897312077593726989168680775,379625583609616523757002568,85080409327713050205361769213288128331,11374757677120599552782202140306102741387452301,112912376241489371030856778305559508102083793133466,2525703573353618755830309887899,763347065986842231639636584593132468758179025478262743,763347065094801530008100573778058367613999945531039707,11419370061872261640899817294064238734451941351,2535609513438380735317409570795,77102688326059419759988004473973383151,6277865082452310794144252894895207435995613938212355350522,1388520223608927819324724410826114777784319]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 127030744700276593502809091950399164553634583339189847797017327242052934377716935409812464506311797348206823596461534537303744834711124439144564390145006156687022048227895126860811256560078108952773208839534952128349862438345088615472901624504511555197462158189183913664118623274099510714341256164447939969166641376485306427112806111549962757180234042717873945069609048016810858850397051160669287693616654045909217298938222971566010768777753167019715374451165978564633110863300592388837392002310849163634119791676535037989108217295731673989672425635880253099620638955278889188343568380028184148271158007769915931949415896207605603991715161951515601896251431131811431896055615922580658630820860573610676375136448961950867123889251401218808043931319356873143961352599307951594171566482043235522999307750293036203028976279177301051198655002044960283354063016276996051840126212211993254694926528131973245378977091839219644097917429509533954161251157621706162693352106347692207862570465360260656974609257989204340805931684380379155160802341347068319809751448373963326716741148574517496452394342476918891747606694549926145135863915473146032610537243473561176085629590863855818578372051373821815031243006455716906338777863323045340741918784080275984834393102781827886015556372511889684618260896205018758134734999433758150956361635649392185725424993771137763855371633628192008881578166743068407313746486776133169961906385825361685193016824894124624004918620594150273635602795650354831655353718112399984192420824954622346156208508445316412303174457324879226691020590555946150876706624639820801233841224589489695378045526281992692008618705581270618541802181031837833564971869917037346595744000748429458786105724465901246507534446294993122885371168953642814954141074899696297963140411559110422839514776365719597131454119448949573787850756824006450332555968285993332841960315546619526873577182471041528591069781475464350519370606507382220093349274215599422224558259479240792407236919013759656017050503632321914319643344916199689798297406481454952567718591222496186044585894643265145746468100914931959985829496121976594225499916184063968812239498733813182747978385113465779476019202161242110425507141214495733237383064245596143932883494417422649537597399836832761233897703467167526087684364482139015049544298558604822531742899724993035153154155721859497972423638235873796057742952069291797519807896877414560426840147928252228653798747477871758144560547996453193967354878361077405265998446370058443587685979248490277292015503814799919528202850067040321484887835529840319693381033307856412869512234723901999945647238137452023758069336949379687017280973243939247442909768262255776562070240137853101793322474121911775330842109643836260442905904302496296105112487247676574815950906628286837450095156909519270917271167657192594834812374297525682511032329117596317219260814504235570938645614210976330916226553766691343045100)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51227354433116865446470577200894446751783535865631449060647304,20690563683795981453724519863493006,169497097697633707674127224990917894546,742390227964739044278760025600407528111622956007989655,28162535929707207322567790921416100639116397437923820606858879612867748313,827624544666152531151491254050409543246300,479175398910830966489285175360253743210974,658844488645086475197946968084227358859743,315254382428707904872064870996458377414206945235809891510666400249216927159941288258580980961999490509604383109849599]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4974038933573198806277884757306340081170135901892504421720969974016831683361677514077198230059365085561109857594785010836191924615465232948454195461817073853730299312309397975578725274090619866825131978773811606254420781765741098395782275273959842989882132696001441079125647271730648758535842388001709614190720100653004644403727636672544514929415075063992800015988437495910276594351874479129662650725265254547205294639665096918788565061817538790058587601634330021116334150599262386351859183429933391075204225968944441354929714052394763385544859092261908941912303689081566676689605639515710304329699734266126582963085180227365072834524046667733438780229402300613940615980842130946595543050745050825770511070424039369837999862234119524436015405027310643710625905769112908007496061692369733048525665461639868433075497718242802301665420043181972470156493734711055056730292719729997426158607824205531024013796174023193692100879054779347158055048083802920961090041721348448996569847270013143340187511774559061466382444645311053729887911098733458737173021024858931071034757582596969899406605903266118129583299564249666667121337783553746483505131159437122886201333407574460463012973188033998996520576737408683844691400470535257920365158336942351486178048640484358606623890788618239428525891419206813242875679132061118022841474646929987495096839763811758571825476050862855308299718293467126557164415038812466761844993421910945135043982804467113984395996944612423085009866619056165439173639716179053981930692560993888907118041220979959026683598545470172774467296772949257325547218012670581612063209485865418448108186600114676981811660303882876608739685468369077957625630187334580310134937521342585684226413954144490076525005745095996547843872857538995579569400439077710959918951846610133315416201831104763864680435784136286405399672731812267782347757106905945047031785056436926255319588889634003109258371743373820678797867736805654855636639921887287692930134866502397727429722425643414218777854119962254171576379323336200516309492903462753893367480209986044649455045024948294856698786208945455480224255831559132729018845562992877649625870463264128345326300406552429752420491979733023991675375826073334197844118516577207099933836625535424921811957048847668946578630781133862719647425924593035498525190380980707156283313257863807262228682769021652500550728608290233940839079385767404319077271546988657277496984696073586480984084805618061124698003113912921463390104946466187358545747418265368246490670224379178578587672268045338995403772653327735897012057769748913286322374603914092018471297108817353441090524887891060876522224897480932914009594071333691515117842590433248490067578445645865369734059550322615500330728799855529323338565795567014759343752102156)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1225144804480041928744989557814811765416474,80425352617808407616936885752469168667,1856657694175027646035717114083580578276016,308313424697795897379824306,5397281291516832851861497251232790671056609984,6253339164198836114071115380968560393176606530165826560789,20690563677750319049715484291539738,230707494241801629051447768668199314755102308668047255993278820549429865915192,3525801946881099906468214350649,1897368297558605621662792551466928143128266072430539178897678846876898762433143699,28272990846012064411533832168737835280353017319200529397700593014230393783,28162535898440812143183110751497230537098534120673494640013147704968782825,1897368297558430347448838466459344617489628476865235454250014417711753349814690815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 497303930012701361066174208219551836458556617139024510981582094213602719336401151536865786384242410410819732729186672214400961789383960269735085864447203478139879547501789663350379576741088959905041474681051703395760793437787664885491349901642187976124539946470210181365249734707982571922427753742104579986002335226127791801919148648214647019517147971282419441349002272817273457176239202389450335561326603284592065312091120698767504585928111229029930309729001918496817351116992546070069735862686627453569401380643691933406659147392375204129700517934574713147737518591336261645296635389326168310145527635001311686912921058932208782282496714830397350884083012446625536209840437262161931354533778859480927645877132512525216609454871007583545848975352382406903019764043546596751125957179700623703969127688758112470700407525117589817758072490466829368932383055196862736134565848412541166662987440081241965986986743219463208960161464467603571589863949926244466135716650017401967743742634050647938054096486803303168587231564364251016585653605667191781250361436273333391452324471343979679785098096320280477866648554464341980921675378082201087817267943344676084817010510416235931838859016553789424171650466583178469050571647267588812288705830699136016053940308215945049204178473178565024143619977839882015323268299134343116530325122718337956674503859186928282296121053064160867826650872630145573891593124048988699508875037898494317667055504678633159759699425533403870252203459133794435583824439382815391279049778691398856528829129250263066770880439772907071671989535778275540249015176719256518840127046580937554147672084329883442790958789160406438439969807104259620875973951315473658350921366495258222923749629440006687537330420921473692728275155443634390549779235102554025607107168089773139433655516260000590361067449755909700209282280897736895834246801291111744300911061259742555548329250621918088603398893177562119307860170966853876688190515096368332856384974055759653056077931623782330110061358688389928609297776761694764923892989347533298931802063096672994404756364228030183290723004438364266824054001377190786352054950680965728010873957791764290890943203252152304181580059331271522085217433018480310182779069569231458593558713392026375036336914155872770909893384434978976242838477318199849198285222254997122211428150804642348009023249775017597558760500260801030801006199509336927285924365433828331943605231658761864855585433526962069295940173962748297106365264997133085933816233245146579702105549461656487175855951609713611157015974992676310536335217659833073442535213130741054855663818955930261155131803810049937928667431057350556707953260343018672182043180740983797975522816997685291085612230601032956473325093435681149579530549656745809867090327660271776)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6253339157256301297205562955076432027944686303562256786753,2535607095586705459666366145859,1393966071762393449945506189550689575052614,2535609513881156660471224083786,35274444560822589334881,51227354376243622813681535683695666109137407115937226460407251,2476109802223597047312802489813,631625224633337783838457141342288332072407,20690563677750319049711083023443419,658863765047480833564428682404709173667293,419654487050187769420197246420802998482138670807090908999046309369,6204272365935766537037103296655488657275809651481576515071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11103233482826415629679095176051755411359243598861614641672268622350928276822619211537342850043449508831530793420010373816181675515770549729854634451783271182948534045329074699633416511977194180282050663229380962841747177156331455587914498697254616850678571599093018945648450112646976994981148817446014770168763790024182852527319954434722097422490910757164152929708591984287645907780188707112164854105262221373593643866284761072976722181347083616437689390333848766515754654149829350099943767814957334352804123780538142964508302974291785639137283384277032967885765249667906448405924649670774930696991277297418690065809624791505544814672918544573733693506869542888094930814172563690046430789157899407357966778694911467467947386678734201552289148626773019290848142332475357545320492884995202263985826019045545590022033299638773999099897024379800947381762523917453995908540270926026890528756681486210059499758340099122222794850568934907645479743565503827747753389847345171239041118732996214495286033974547306955388963784560590785238369289787420775292866487475314102461383735067844903128410693294795176149532285804596554931419943481730790860476416472349978468100510035023191742373921199347896715700536658455676722668584199108147340796929405936443792975596529998579397608600822623804362794171863995591281363219330346948259984876696940370766869712689276516906436612202187147521471966249184799510911890164422884372956610960819806490304759429487348911147326863704452317542157287765385707504830904055608668427981445511886570386423849256865769218478617190899523001287431322678786346580267063136595186718577531216750637112836710215265580873363015025444903431896782800380547349844494202133367411097313258356593029970576782715261395960265468206619235045878279240923690111515703002031065662947515952689459157053025957591475837382529506668283879492098594364966375771346552661095422806598722380206530172299745324804425924745917974520604550150427768943749473928681634427827898977888672886616345489026865341333481131552692275168888815406608261369809367711593941372805759368324479192015881011568537254521780083320859014434376330875206720978633310695975672796766465632805008951655698077208825546175920395526014146767998943854699973109152196374677410612043937093094734120503485564833772690093668502288906072805297157777348501022466862079398903106842325365999386131461716314736422335223199743894170481243347906314980896131462734515870774115713518244567976520116912574914024614255031189892293574414004740280040459297835898013610321089891826062684334289968180625122873263678668445738019683912240120564631020477153379779286020166679660558722088018884057293405088804109876662130268709430697159844571072356011914263117194319097950418677178001672817885324162378956841902461451974570653069217944)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3723878398533872664346716022472,3370394884116039778933579328489517786307654673128187888692486577497807,309520579431803472500270801,51227354376243624107124757198471808318209066929542193807271760,37635916076618324092756,419654487442533575779894402122998761930628718447802067565368747892,309522645683349901532931957,28162535898440812167954496974060613639805290433310963569944462182318516223]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1336502127661898444331136829247604808483490737798951723611726706252856527490181186158126153286978935829473874134226324925322609270355928530219030934248897910882465864721829148363677880041639709378660085592862716583446116996824135404184817397293038828739771293143502992343423632238467840743644038290820009425826696113231896824217663648972608847860387623229501587731541220170078190239315578324759723731235432582449741243647255225142548770097922396252189496934060640785491865184259866006522901781329207663018668795188272099337171947239539309515854782036229134867802179087683270938628701526393319560263790975379080920801156420821178721298087959412779103152453956213820054579388233546255240156143505376791594262840306026442152841108002265332604615791693715097368070082209404820825197502376161753268635066647983618154523484227961799418056820902358161084675004731070855435527777220593130201785679750509894964716339153933252806128314603066491328486248082693183140280492445124141882901636875452074150255392381525527956319748730974837330325507692805408073629881737554765884211496155554832281175155561957352760745109518712819757188944456792055268167623050910511311058036464810922772980774361773301188481769925457558461349275607482162606510784413689563365862896837855758207704823860165636515510454599095946616444252379854333693138016290084982867678166738940638183614487877764717443383504367158400876661501224343344025828589547533951660970067384189975758854689377328863423504356509561789074532627792510127654465983189175170716816020954097409880644568270083777746096920275723000237948983149625409123146290789383333799085231125754745245077119707641524934897502052296957008577831343659615892473322804771545804702401238387085618836346777420088225109857130024113546064194921883059193266354021150625836769294022819746932944168000729064662042994311809247366952871981712323695978157735714305338465326569546663763922094854823952422437866605550416164811712313148280869298606084106364228162423662084010324927309022884513638252881356599705855424017010639952130945996349935544334276217310513452145540050198124815142528227938681920515409630944339122566276773635999469957841596631873638739496774123762277926323309486875671938296664614853976888653019646905379597456955875596261378242814267273021851318988324238252041349688608955096981467127089067211544698528121125876479394437531817455360288226982213760805680099866687843046956166034681593113780931251833406675692876814591301056236150702230871824520613958326025106065314254102784863226859852025091937014051970743573045929274924487241514276880479677632027404388925201341303992838453259943394619066392281248442788643001627110754129287199855200835137903189137009652321973325653552537333781678135826859487898228898149702722420631416086361)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3260969004756773047,295005056854177621121870015,37635663806857926158556,37635807867068273141981,1393966071762452872272037522319671197083979,20771713134083672740419935598291277,1393966071762383533127007692584784856623441,763347065094763341944038446664603518964154590189496707,36011359356102146697612,2228553225847157128276899801485,231612340889211071657107522516541197310338114592503035118188690755453253495239,25475914770253874358691797645830601,2228553225847193157073919125963,89161636388665903844849660600335188761303344327126,4697656369363463993865600255780563854915094299883396362437386638044308131591549230249662710827485398559009279]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7041659673116670673390625606767157903022886576489469405462759930403253492124221774247162119442953291699292420618912567816594324860618793290195448214565833501293252206021138728879404330206247418366781583588916882985062228063269524428372226445906740585650172430072283285176524708412370248347866097211421681823266636900432967534190946665949980418672137025821419662267632670780419650576820591915827256538081829987771090798466069552357290804745852247158724037120537431211387590842683136309284392561990284240129721227040655517073945573339828382896050571103365865184583791215436473469317469588096224021551321945910442444581744058105369471453016038500598861078771063648469906364399806101273596338976052441666427317052336422841556153975819949993174838593929776060444096240585899443985896458068731318033014216950477562949855860485901452635202405965084727005895866715879464892017375127916259319743618906672103231424721954097815734137447069117624571681725724832848176142001416490765863919390503441812276055876844457771853143163878660650615840584226792423038511905860366138067770759104511836840999395929514409370243110364542400268195342049024125864296656636249220271031369890787999441784964216290458207044851582145143633208701857648930666360549234121005920351062622483070443063538346535395290917607829098382928857569529930277729046822372901917761111044744743171882285794786507965836921040276908981224575236103263978781208267949209922429224318385197728516008095320463270745717547011283276534334650201602535803910791307890474682606461486146769733901749187883946807637055285966705742040088477938991074231036248592137867565182881746053709536669071652825699973262581838226485938291123359081680220848109815430312528337925744643738514718100357029846878125578522201643233850050129318044433748703507420384419377490963446568875953536457881032461944669222698311503100956193328677413767005453364104148723187550196635441749395780649762279617988361526618725675377069402572026515950102438100810204439311801093412168531950495228421964365988900771245706620192715810527400019248414426284842901466407975992194509568073750643407200714893107114087663004637262976120683146243982232926660171135573243943826472870493653786748498828844647542367316755314720566550379136337722358809633287437309066350230301036561765860420725321928553125477874446342825429208671580915807419708209940371406340257744912431856112582632899468281377874066315069323409295870150601214488349010012502519761928427722858487230161644267480266338931173539914345481247129457340442451249084613545807042700219249510592088085597222384053467243000963699136862364728270414747398349830775058552184039101203739399694944104953762446296502786373567389302978139958976630885831249953868109313777659557611101931837562549662456863323201887022117351469356541)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [152007589652457156501589629229416287683902421379603,1388501613280131897320932553352704697346588,421294367250794282669137838688920635927209759749514235199464516157,11374605215990840502853080362509074617657338434,15543241068267485345186736448781034064238216209153082912177754354719952224381317851724,83086567334034467470276515978724125263,20771713135295107641551540827728467,1529994602086104729265390968916284338383450,5608090207160797723924309727503687739593891763692211782955541484841604,14719695152566210996334826238598640420344507107,1128513115656149547521669260328633063972963357056576236,275160580959274943604685319674408872686,6277865072216803399581873743095860003256461486316508031766,169494825839859850747184156176257067804,421300393807925632531270097755484623846965991481005569896306093050,33207904784020890233855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2427197020973096933293474020889195287318139934650777804210023089413322182276431451949698659685614583401652535914925268154587506621583039173706030954335953763210878889304006308029729795992074375299242822186762628738248600026237230307875581711610589831787905297711483905938266523659209725772589820332024843858896349668140144659341926143046481573023957468999115416005390318508537041041497676242703199693217033753676046549838323575358310645201114171751971344384113391192453708399251399943851366369387304110381157905696162043601314883238599273517263783791253546940289774711632757581256375516982555355791735436618536264147471141778292057402803778987833753207599123567720488150567242939138593918555216082557042741943491645323594970998867357167226439491516374238563327729324360058309649041646477162104263623000413110559262966911868130129545896289126219692758605050490888063829139157058347256908636097874276452917614743722194764274008657106009757040603245500417346421596927016887944882038555052525064219806387526423128623166016691403584500260052117490740884019556588382301199041519070076378180197428907333989675352878284981595052529298742871995168714757677527258515641985890289503073259522965610683179101022926601775952962613542949843125665522994579953367809683428890969983625271513921204825257463631327471133693897678158756726181179340080149842025489709676420064650786088276566434882358099290477320422640320048027065594559541575550196967191420544101482868412634747311098316599693076673154892035731452073163763375278527943116910880748596367865289133860886301872625503035136186689960660577071166773792752953607603390776052606126444223801201053619316161284864484705082636231544893404133957792697609913889585583744878720893612430651737063921610776496383456497706878810714366292288110393890761869077146313206152104354914094183407637957133446889030668699891491254350778425642083535621317086077341080547070716156047635183477921790509092187384723168759322411998040595267945685293790629635323174014693315379519802731510608623011110470859764587497568641211381293641948485766554447512071719357782436833397369932897958752125180091877770459725663324567566782200049445851117656000107508082319094153773248874084821942001231133126778012327643093012163666525465091790082855458595170989781243172814582461827618210810814258881473618294671169322611509313257537293516467881728130023783692976736735320169995302639707221841333126434006800691189429095389289460647346705002642592873512382456523923502788290253530682051019214268668405110876254961819900904295822518059258617267181933001805450143942275745154174072399246228476186954785651431849506416307252834823483910413440351055631855866021294107429516353076784265505125597737377301849121705363825004238826142471906283358775047232014241608466930211267566082841539192225965616)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20771713129248412454085742837115917,1388519558021275104940007416586412659158056,2525686645587860659281306332221,2525686645587860679074663115838,1897368294466164888171726556333896502669248857011536678155269124146222325916150863,3451292826074526796670710773826185507252652076098087335114189356576027,1393966071437825365387176421834016080833830,6106198640188238007860430002322006175828867409811132263744,957895584603745436556448337924702371460187159218072909,308311358410295443220344142,170161873994446093104884662605880503635,231612340956642204720187778137383957507112877671458156326639207912236913175979,696981374102783336584288458179772557340079,291385658885750723197676976,1388501613280013020013737289247012074171832,2466273990020200852940801715642,127330231009123791775557547274108601555885119627344310159432554833355453647418617066073599]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1654536389455220887839527213214425120282171771538468237303834855605223160494959508341182534444650896880213939078213775088968279267399219823318433692327475867889798372929513663114478469489242505480533316082082743527088024225534551813468692574525705519724332806158703461183687204556792872503213501981653298857914672793949812625968776178636611442582989046574407856340062846641575447905875671859672290926633995036762788668978041293145350139295491314804189082826668922911709269968694922601082200900387385555516366913588535412804403780595954334696700855461601979498729524759583698807995007097247372260222390777927745347509805369564137530410909743107080306737852623766082574891854025504890813914596469224391208490466933801518250773554880818771399354955981240569862733219219741479872925230994425397591485142519627827553886060462013884605201226512527239577328416536264586061399683541866925420001642782019580014399713969996291195068522144840944638028057627760339665315798785053106040059431619189632736458257789423249600719915465956335508303560891141942079852296641758240999065159305010052547842284832042144994123403367832887951105912274686959048101685735357903122238483770191629077358800557404240051194866445685948832860363740967520559809620742711387128778359282019362707403169756811598099770915335253442791881319871644559758271147541644367437527952661964926240125562402746544376547036285850683525022981604550281040954726392516103865124516542424241464649551112633637733126281129363762909433095778875848107570093742321017792777395284531619827285786512619584329074368977253459842456573649524324023387170270458553712833387929551494509651927616171687569572079045792597647880648719099193835439689271061229011913240381068147730972885317053092443078520011048863170214699355086668580832287564189027963087784361707992174172516587044626840989252027278588683405867765481760136974969700794176950367250608951027036693514190617855281066164951075413810081529515482322052527697705126939943520098080969080251647468142084165437437720705502397337130141039261559277831533409001916075124136006033824649311912482917146965818742448198217268251777324093788565862359476651186258093494343509995587063520431704687837230828887063665733892605047797789689445542698249273023157472113905144688426400882565817080292922921975520555012549895696733611602265211313561903692954789392632361132316313049525217177478608290330119683565458355624043255319614496741318375262938264128310782129873133623233683370204907004821284981707924156085903805766725694459071313081060567858225529588077544685571628698903032847795083069284448556835095124574769007680607540146262668909976422466917923472292059976330199608696840066544233926326860538007122825458899111566313114487038884078572199919204792679545639023340201798569423876458972308675128547595846200410)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [35569538438201992588831,3333000207026236961,11419370043260716663063341616960096795090923046,3763492480381300689676313407036,4100212171066924124448875195965,4594197233455869550,20771713134087657903736380098129520,309522645683371894986714738,6253255348171199155426061618891072164127484717834789596794,696981371668616879535610481117577068818050,51428270728506546939852251690657528583908876615951724059209347,2535609512847940792173610348166,3773381483992360453135567302279,170161873717110042143558576968635264652,170161873717110042143486514976281898646,3405132584229154455,3333061792829812376,50624433859556758559681953604928199396527941576846208809316014,37635699906023689301680,421300393342020040940538550860208247123298630536794226882305765177,1393966071762264641311226637231107669405519,68333409204993591865947891653189388019452130242406,139219405669876188150356492658914303529827482906498,23071090463476765850454504181729829247751871933965113228162825928882326618251813367707,3387244546008696476932430704547,231612340902691044990658322485221742661922137601812863811251983104510360203223,38483200973346554532983250393148281130748564172989809587197035645346326878577472958881404876883942065449801789435,2816403777786466569334759883999178877418456001108841436586120407921263348285190142,4341964877123039231]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 55519087522161784256383690557769744205512714188270459829767866452774169933820662354629405841294903592481970818255455907405996647437480180016561824561647647748896231051993581725650214485234975856481650392144976803995772152396400983032854819709823100947170805488904081008501441689320294272955219527153870093931023779132468692681617431593434939578218068533404399758261784980508872752271410081747154247433861269763888129346834648159986004958183581587030300970112101868307459432172277648195473692827158810801455155416999112143822015447692380819104117651530852724401144123969200733668180274899132561981997365329465841477762016005852250247764045578564836114597110624139427474199982887562403222096492897623698344709292176445101451118923157382662124027655015381240934433437494572430616531673517780635630955175387750662505490457310965483261808081512097534250428725073970600940077601231450004921486125484932168012499015430410513247274859366178969921007589883122214699883107986487314315570352791569524568895952987443938334921433760469344984379664363584680755607704246270791255931645622349632734273817388407233633136370626468525698124589189015619707620283030192976479586195907796087441122305235448479133932194697171378538906632125854231392640158325562338561623209939570112484134455070065517832746191326577965304135718496127646260188012820908781522713360175920379671903175609958707942483052082736350004709203305682010702288406051909927494051078092097372376522586023524575488654512733935193608812356418973236889855613991746016712365319271262308669482960781804996126609073272767734032125884979017224464436497043117991546667899268218644668846524390695882749615295767177452876965782403126757424657749484480195387776324316481810552240911458350676699785344821477750011918734238179926955241825794755350713406930507831565206126452657835194294214809685594179297051202006113364268025195901167611328745006283162562530034969881890567214536492175059612303120461228274156359191829820760309328615575958356574525070170805651033950504501112614220132024963884991692592883435883201650669179333106255192936378648808521579478787027208606068211659549219685202659777868937980124220488329584199528080633428952644136024471929185730517070743670471691683557704128019673696078085423628636038030536283441873497291799853222738990380866777289694698374919855343369165361875083100494673456113804940238693044450393626196415212093087140392326393788007418636375378616661003651109789075372975220467071816106644671380761413800891935924970093378404608381218125753915177550815494074293696494065256038979835938856482228863592754991062657863422299008681775070109633189271976967933904658901867218763791555656903087772413063653808388276509614643907835106311804040222792083340762464696993869249295952991492860437305666371950690424476801163863681399099369044464214606832928217193259017538955333152175528523436)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51428270671633305778852503579901790119095229100276507606429882,22717160465124173262914251029000391,275160580959274942571667651546674278617,33207904783986798932333,309521760077484973330575753,5174273840196303125204644886426800130582262154,6277865072220862521779410585371619577742581537156595364290,2416677796463207175065404617156,252568654493521373645191966818897375689,308309292032646025866490320,3621195402294604241,327668424520147,14273865442630990773737380889439085324204421593,261151591571659518334743002,281711595204945775912858079,3050424501049752422387882275297,299847991454552811915325922,265987294813891301225673187,85080734133488141592878647091749597669,2047343430893508856515712272018072604029416,3405101791461585385,13738544065498457930364320006780606677332406766,332092512809455,763336834181757943621162163953161640226092692560851443,37192869922289237242357,37192617700917553017335,10385792154261403776670171677897209,25477232093217512236695173716685310,35569466310229545759231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 43120138421952874432736609071060198100615910122539756655159406896784942866848631849948974574484746224632039090209518492291966188654403392678580759154656145078322985244710476583427782852497953308374023654075077383193019241355359691537428019275084210668712858646181975683074726033857812255012241270676772178612560102787756510821673092674117831117227313594726056211320562817579501502399947346592607743583759184026653726809357530007501604416719100679300027876082133558683057560608970617012798629139970030820816693866450125726046482127549237205115479684078820189498055482122754110584601122118595148999692568741049082486825836731975540865251099621112271521845774077845617584726101162056057766395049522814563309581004796491197523516258224106088761957461564594067571256035406906902150225381202167248293381559585419970712912861234640225497517097610695338902066735711609156236681219408248336390519867173705580572496575908200008045366570753797558384532175815642259399655734187405246612713719299850236381626994123353820908906184712340094005117246591018991144092815497645288093051204663761037391651077893188071881007677415719493097372505085827779427468833003638539544574819295641278344053432474165954128216486687256888569458117734081946204988958045241703917387388262361005188091763920676784269558143542540724072629452442050323697385911105549046834652146370160046973613370728868488897137341925651490956038903829176972887083774327415924034936534509064587980832024030615021646190698057552118494183770814343293375725737606547137311836820486862402563518493040934668826207174721640729736562001932083330998550914162954506430977017610404051759144033933896842895142862406498618994847051344909813145987478663046674411711804674193377660392611828888990541969437508383490971494535220310467596620604986644766160795071166988618512080144368735126840855816747068678793481594010270047902551832297659624226842308703785567415007956151651788137928235678188311736006608048439119939150637998447249380713259384879032430565349283161073155521444848346363805851931203666920496877357628978888922276862831299684767852572578178141092415250969558157395134595975364420254243866434233912599619275690781913670013445767761836015405734999982245807076689210394175190151428373539848830727600924624213653993601648009020979047788834761195933612242631980674611818414258243346153370795132373624909072103219089785780431844572474640625630467589304618674772802087319336680380162381321946053700900409244073445470276804102509346701067737015418014299175289110076880247532043948978981876548101721918295524893538133983530406245495303894285435238167683647450190386967016553684282034273772808003393738983610909010517332349475951698197854007728034795394604954105203207763497709069804725093155432308929844227963314221834527767048069612145352334139269010350304948237690286104035022652899668534764092283566496628822283650873704658296985812733205)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [696981371668339547112164735785372838670850,3119749143249679667988829712899,169492229374514297495761654409570431497,35434115594,464029343232523,3909335605877944846,3909313611885720081,3909388382434505236,3909388385120891415,481642735677976,4017487970317316634,4017421996933460509,2720464469087760928,543190959206946,3909335605876372005,309521022117658833593446950,538793987551783,4197618765567111722,3332927621004276267,3333035391398326829,3909388382436078127,3909388378676408881,261158675986180504375538226,309521317409705596817257011,253900693057180352771142196,3404994012745970231,3404994012746494522,551988125053500,309521021829217316309447231,309521021829358071515525696,20284846005062992234076530401063491,393660598137412,2792522055609627206,2792522055609692745,3404848873453007435,3404862071351161422,3404848875600491089,3404994012746756691,26861179837974454252118,26861179837989486637658,26861179837989486834269,340889142702686,393665700835935,2792563859868562016,464034445013601,2720464469087957603,2720363298985620070,297428516934245598341313127,3188794843964256873,3404994014356583020,4629973125887439471,3404994014357369458,4629964329794417269,4629973128034923127,2900529283439932026,2900529283439538813,2900529283439997568,4630107279459365505,2900458905568948868,2900458905568555654,1584749446703605406305039692426,2900458905031946893,3332927624225501839,3332804475701965456,3404862067592540818,3188689285478363796,3404862069740024471,3333066162691519129,2416674169685748197033971167900,3333066177724297886,3333066162690601632,3332927624226419363,3441027209422123684,4629977526081434279,20284846014734398791044142944170666,3404862071350637229,3404994014357566128,3404862071351423667,2900529274313126582,2900384138241258169,2900458905568817851,2900529274312995518,4017487970315481793,2792522048093434564,3441091004450419397,2720464454055375560,2792359320372523723,1862040760768021310176846820047,3441027207811510992,3440890868369666771,4629977527156749014,4629977527157011160,4629977526083007195,4629977526082482910,4629977527155176161,4629977527156224740,4629977523933950694,4629977523934999272,4017487967631127274,543192569819883,543192570933996,551988661924590,543220756853487,3441027209423041266,222465965343991384744145651,261155133346521670568653556,261155133526670053709984501,295005647204097173703242486,27747218096864454390519,295005056800169633320153848,37783111678449780798201,309521317409705588227322618,229723652944902799149249275,20771604159083880686265386021040894,309517479982482315373720319,309521907705524752689804032,309521907705524744099869441,309517775202462693835420418,309517775202445088764474115,309517775130387494726546180,37783219778036588032773,309521317301597208548684550,309521907741557939702280967,20771663611648759644268030440977161,309521907741557948292215562,309513052187373504032682763,309513052259448690256655116,309513052259448694551622413,309513052259431098070610702,309512757039468324679856911,3404994008987874066,3405062204747035411,3981597727599244052,3404994011135357718,3404994011135882008,27893711073366799954714,27893711073366799954715,3405128185109558044,228505427822304283288056609,3405128180814590754,3404835679313474341,3404848875601015591,265987294922175630145368872,265991427100947726281356073,212794558642941571084333866,265991427100947728428839723,251482546378114711788466988,268409573888082164520530733,268409573888073368427508526,17525487604537522976166258582238000,27303343170230489756466,30108635455098540700468,267204780931709796950389559,267204780931648221076173626,552017923552059,552013628584764,552013628650301,552013626422078,4630252431102325567,552017923617600,552017921389377,285334240503034159461446466,4269929250501964611,4269929247278510917,4269929250499736391,4305958048057799497,4233759698275677002,295012584026615990945002315,4630221644776747852,4269863279804298062,4269685155697144656,4269863279802069842,4269863276580844372,4269924866682532693,4269788517574783830,4269775323435250519,286549955228758911361659738,4269828108046447451,4269801711714317148,3188794838594630495,2540322667446678368,2540322671741645666,3188794843963339620,2179001769039697793960267756391,2468265085219910505,3765255598414246764,3765220414042157934,2900529273775862640,2900529274312733555,3765255604856697718,2139341748600321390945778545530,3693261764239569788,2900384138240996223,2900458905031684994,24794892297939217593220,24795396701117885363078,24795396701117885100936,24795396632935279276939,223678138114639618760291214,214005550966207424289485713,223678138114762767283827604,223678138114762767284745111,281713661005989285024936858,280502669871779273676960667,309520136601859309996356508,251482546053851139497538461,251482546378114710714725278,280502669871783671723471775,2540322671742038944,3693261792425685921,3693261768534930339,30107626648762680128421,30107626648766975488935,3981522957050459048,3981509762910925737,2540126954376934316,30107626648766975095726,135596509685301224903184765609305322418,223678138114762764062602165,280502669871783687829599158,280502669691635288582140855,280501489100014571170837432,268413411711666180753929145,297427631382417280946877370,297428516934219210062246843,297428516826132819005354940,481642737185725,3981663689977639871,3981663682459218881,3981663689975411651,3945494130235159493,3945494157615576007,3945494137751352265,3945494137751417803,4017692487531312077,4017692479480083407,4017692487533474769,4017692479478248403,4017692487533147093,4017692476793893847,268409573888082166668014552,268409573779986977370616793,302259497161586142177211354,285334240503047360043430875,285332469507516692287599580,227304030166014491901703133,4215875087505732574,4143764709393019871,288967807336567047101920225,214005550966207424288568292,33945342142012089971686,3134881389465744360,230931693140413786476229611,230931693140550127528686574,3711348761387054063,288967807336567059718845424,4215751927169659889,269622632606906276981486580,269622632606972250363507703,269622632606972247679153146,309520136673969689182352379,309520136673916904034284540,302267762383909433500447741,3134819809297478655]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7840538326091258218564994908195504486221656172489364049732728869417988815051136413860654679398973441809471869139963070757550519497245801691144138427369617188212628302289725568466672235984829663859955180154160155021225330325461407692644875556370863100883357055741103420854545397583889219707604630535730259079872143801288091103925246293220722566501996108447482706030945667865406233554962283945407849298701392977741747723078514835034295706080154467679887283727430028376143705766486998026416179894789190956215048421032991443406416954860636298231336482654756106027800819548259989737949497446614352191280955417840308076783432645230904749122946242573582171815981917117341205655390016016381282589975677256076056981671294331996194640747743504968076808202147578239476929498900653482374647907737348168260689255445818328868267271380002477293019805564976764727496063521110121604283262253802015771424623130524184390410020118586982588823737386928407654097764082987065140376855119033210327384193829760621199368231380529380748338547193156221005535529755977630720181200458080333827515980290045608238376255891634766693612455171835000668018350451021793801764133049313479171333477507103107664819236790039080835429234024483043070944218519128395146078090613268311029060532649026504008437435043297950108673236583560588370428359257616415017096863306215893013373939314641744221253090681388038660783224500028344371696177522010784713918914660500164781197532476323662163402014822012802982196965856091171410060970590306535958626247712631665479920286064883878807386098805761532283862580720824450251836454960048832324235778753076311255253091920397870619153555557016711746680929781469624312081220606676991180405502202239605615604005392273029258100565853523689028742382510864893327577609788751016624176421682576430382340518803533195704550754107955925350176771117445574253229980528326629890589864938462014934265758935815506525264161099944333294329077749007823122933243604230347978181277606873527470480017027502472500817764309012400644893806129858100912770834818988357563773299267138447968711303656257577290827117679359405375134699735460447296516717306888801557766925201361027908743215639787844706708823445778573501251473689535700531016169741484645821276595470016260518616064151055018197535141074788068127890561013110590273211977533596407525707733828365520850147860110280946627648458553750488360626570751451947382657041242378747188615367427126740749812222873146931273136034247929310479661530768202399767440867496090467416238274050391110340579774928111733618841534281832200541379323756108594944348588285042219307014869184118772495297145458732738388693741703126297275815978673361116709447725028045649014301053207932519755685604790746160962342403968294980988186614089247724347683065920311942828465382356273516666722739568390040861484381596059057403101317057060698573097124487773461468738482511652500448371705199294295635417599459084286939303555834246576649325253387903260640314076454413170055910404071403179229250721722592002085215120749011671342154147033719734521276889659823485994641474139570541391697331787533753425585490441296062362223527882642455091933587691199851480494300284926859546280634697243584974218311911878854813376614599263382242494624969802316620670463691674731799101114383786377120284548861772389772674306229114700042720460073008185298339964566352679759414374788157108356618402821425953031194822605756403752332870282886202540799023913473032154103157878358920082507953773070026011652088145351509997042330909174357290672455789452588389516976284242793163367820834960271993720581641147966778585392126766413062890551254891808307953886251085672201658555102238417213953357689653621776878857097382232794539370149841102290895982199881230238376667762563921550219409660625253157004589048485735782485708589506069230202102365741243368737938)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3711348761386595328,4017551754606359553,3441091002302936066,3152834207538492420,3729294959841915909,4017542958513337350,25476885430105614927380589228995592,2416686261009979831313793168394,3188924607005864971,32173914188796843176974,228505427822291087000515603,262354761052225875018036248,3981632903649834010,4629973128036496413,3981454775249941534,538793985324063,32174922995128408388642,538792911582244,4414040056906134565,327661982069799,252565408783059526209089317257400300584,340888605832233,464033908143146,267204779508510738827097134,3981659301863240751,4630186457182516272,4630186459329999921,3981632903652062259,3981632896133641269,4017696910007612470,4630190858450252855,4630186444297614392,3909388385120433211,464035518755900,3981659314748142653,4629946733313406016,4629973121592472642,4629977519638983749,4629964329795466312,4629964325499450443,4629973125888488526,4629973128035972175,3909335602118276177,3909388385118860372,4630177648204592213,3765255604858532952,3765464512067810394,3765460114021299292,4017688098882204765,3765460118317053023,3765460114019464289,32173914188804359435364,26861684241140236858471,4197726519855428713,4197862859297272939,4197832090420261996,4197832096861140077,4197832094176785518,4197792495115187311,4197862857148478577,4197862859295962227,4197726517706634357,4197726519854118007,4630212839019918456,4450068853925098617,543207871755386,543207871951995,4450033669553009788,543220755543165,4630243625345496190,310712384565024142766683267,194651372802360576362198152,393666774578313,3981536154948088970,310712679785004512639497359,310712679712929322119509140,310712679784986916157437081,3909531332636325018,4630177654647829659,3332995813542212764,249909873458461736281574923807824295070,3333035391397409952,3333066177723905186,3333035376365024420,3333035391398720678,3333035376365941928,4630116081994839209,3909531336394421418,4630107283754333355,4630120480041350316,4630190850398172333,265991427100934532141823150,265991426992848141084931247,285334240503047353600980144,285334240394947768404554929,2476107382894164710101504373941,3333017803774768310,2900529273776125111,2900529283439801528,3333052994590618809,2900379739120743612,2900529272702121151,2900384137167254722,2900458903957943493,194651372802360575288456394,3441156977833555147,3441139385647510732,4017564951967118541,2468265085220173006,2468130931916420305,3333066177722987731,393660597941460,402469307430101,402469307626710,309520136673969680592418007,287759176700890805498819800,309519841453954130643530969,302267467199971058545210586,37783183744840985621723,2972668238117614812,3080825021809439965,3044796222642992350,3044796200899720415,3044796222643254496,2337513710559445538330243380450,4215751927169201379,288967807336567059718386916,3333066159469376742,3333035373143799015,252695900208876782455665898,3044734633616618732,3188920201175381230,3044734620731454704,3188920201174725874,3188920188288906484,3188920188289823990,3765464516362777848,3765464505623524602,3765464516363564284,3765464512065975550,4269872090124399871,4305962468384453888,4017666091199182082,4017666091201017092,4017630921591043333,4017648513778922758,4017666099254080776,4017666099254408458,4017666088514827532,4017666099252245774,4017630922664785167,4522139652303303952,144901349133823219849134191889670354196,3188933395314914582,4630120477893866775,3441156982128522520,3188933382428439834,3188924613448316187,3188933382429357341,3441152570391606559,3441152570391803169,3441152553748608291,3441152570390689061,3441152553747690791,3441152552137078057,3729418120178447659,4161781306925266220,4161763684406015278,4161781306925724975,35274102256442300446000,3441134978205758770,3441134978204644660,3441134961561646390,4305931677227496759,3441126189897168184,3441134978205562170,3441134961562563900,3441134959951033662,4305949251964777792,4305949273708508481,4305958076243981634,4305958076243522883,4305958061211137348,4305826106662466885,4305896488559981894,4305896475406644552,4305949273708049737,1584734937823747352389596230989,2436561007091750084027724608849,278081128469113808173675860,2436527152446596538720227439958,297427630913880183925650776,288960574339203587943445852,1862017788374426322114429465951,309521021829217316309972322,309521021829217317921043813,2139411874859382312565744088423,2535586537648440792181857596778,2188929472002606168336065115500,227302258882196275537261935,279293744088092273029690737,20284826289905448847676945359844723,222468621639056402794034550,227299897410698060177749370,227304324917506126621848957,1881862307326966142293371598214,30993413601521029019040277572728200,253896560878381844193490315,253896560878381844193555854,295012731402221048802194833,261153657138559822728279445,2416720103701300881718806066584,309521022027578026697700762,295011993460532464421451164,297429992673582371053254047,178940503226575527728788899,215210638998255837792581031,222468621639056406016046506,2139341748600753815682359768494,2139339328978659500904604513714,261148049256180663871878582,27303343091059478246840,280502668286327467560154556,166828499292906827820227497280958903741,261150115507762287208281534,2139339328387931393361793922499,212689055726960237283932125160844867013,2060181287704068120257170519495,1676988604602991792820275881153107396801994,17526062023222714032383129681835468,1733309505859761724858858747343,2139414284445511014554293712339,2139414284445529079530338072020,16949764288381195541269676174256161663643825625,227305210361248067991778780,14929438187508089520926071361910239,33945288105393228625377,2179035627817570763241108288996,2535596211121753634608466638311,1393962747637560196879402538445858148464106,646567599135507554912230373887172437020160741840696813,709458572217721629250833096844706739792232904047113711,267204928253599367701542386,6277724370165843471061116714369668187900084388445171627516,1214212565989171554516800363926843030124030,8519570758177059402889998083763907972498372095]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 15196864308483103174354762763709812985910025480830053121221672845378763605443445745781713657677318582790140414849845058126449710480745503118027041452970771092797323335361493335022384616242718357218443564609043011265118257271855126050173038209691235424113453599261720119369674579621605736969333518685011041748077556660768139874096745705435779512520134840972506600992151127765475602475809010630477943419533942498487714766819747982534454999801030766870765561015961241861899874508330510268331923474297534783754727198400365106427449060199414837745754113030159207570063133949346176017675200180083844597224074568599320963205709809039962274132685338323419060775311937308768965177350116698879502227401157896741420878652801311261935480462226737685803420014976896094815513386815165707523494969402393561835989675677606255057604200392537613370074544191313831949516607636238305617190502976351201320448674443239152834250977490836925408107393872871424930068728136333927272832754885157272592213179877217934928932620582321452480531643204597290820233758460539194259775024881297710922506747538329719673942971657449298102865551985369745229415121046205092019736448708023584806143385592263418761698200436075856243450562671087576103625237211807495937274876848401520258107043831681748898031627997430038315114701555055471999937352453633056566852711549332231415802507671267617109412313919588861786111760361601736420913592710853679382332879025511884660751325238691024442129821937145433878328723176766519219253949116956763481135555705507816486426770115122607476729388439996477159057620193336341192498195148070126285957284478373744502155762590345531740902458061865414951013177495831347266261807396929623391870208102074634389752077127407319396353552822872972200141820813129125889686567160111454220671723825863523338601345958631086624513874794914402352413049600990184702605800227941785477800154610565119575218131873425430535799962384399377116613020944890137198741598731828305635273041884687504005642463451943382200867080559737224847931620124303997555142849620918244564360485633389041631115716003516325989534879398640770853704707300415299977617525797676309824074265519881747028218628205771881183842790048399437659715679046133226615196233182263379158414326730408807480240676205663057692730157524027603450185168183371108299599225926272414352445020853754252946060933848227950407212294199517303056641969063288229739875765448896203379507268490015162030864560538935678312338867974419235432653987412799607530934510217939823145202592728628946734004810645378949309856975851154511465717961010490621817673487091087432752106655561538724762696681467337761558117957107692805927351200278241779529198005601504285896930114579606622227099510898726918706994675928745310429918599032299334034889445542639409179405518043458635304731569263808687412098118300961975540557108046021728841001170658146475043634664409375897929319371158992834589280119002273166032368163209690498149667147172548955116751071716732506166878530593301587367244657880209147992947694325270421493007074964914344775759016097239745681976558539717520541825448548572332463157574639431021358971577171180912773307018537981995505925194859613497305419759950734052473978413375883910562265658200941478923888488644672785170291978729020347233926467659924247424503517909215520614523636214160157657061239582048431144077601141850902260151554217512485634614293138591809481936701299367021698825587341517581359393811522960831439590065621148553993351940610212010357343352936159573151557677745517629199165147020388318786167642261707206457033916223475303820693324590874548458871870274133867671205558598508409812011138139540468771932109098213196578258230343024548591208308062198597093737811665167655784248197032722059233902592481608110982330)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [287757109908769475543447042,20771623968550035493797628031809028,2535598631334360073257549313542,2535603468218824695829374121479,20771663611648611601989458031818249,261146573588835516111664654,170161468177813165923924059079623652882,288967954964510066754926099,1393954106114065040293544507804626042172951,124239058494181967479366782519505194265149151262234,2367204931050850553443844568603,35273904049691459270172,295005056259511152869815837,876647803271389440741655637952982110090783,25476598186909184560250470242629153,32910720952708175345186,19229913211965446164157943740511782,2139382852079269301783479727658,1891728350055127175277017249326,2476109802223452991498623006257,309517774391616823043765812,2079954477524385385892320917047,421299389471635987807390054703532244173562642961778925443165369913,20771663609228546569633141534504507,34536322565486465267262,34536232504485276038720,11419342826653051267887532238575831983011673673,297429992673586770173769292,2347304792507642404501835003474,286533720436622982919665236,18733469952116583471795121380267018381922285141,2178967919116730649118830900825,148219307371725046228176305033757537885,4522067079435597406,34684058707055683253858,126955472542069346786373882226288506467,2535552680641041085551484876391,2535552680641041085551486449259,309520136169463166354863724,2139382852079341359376980784751,227316080436573298571631918611824424561,265991427100947724402308722,12982049528298380028404998834239098,19960030464274294592935722260117120,186104982232517322365671068917446620802,208701371739604289151116393565360371332,1916577303738237712725997696316850756925061,1465838286044301806773513762448,1393962748205616195613820747478534190675604,4449939106989618837,298632867258570470497597080,9367570668029499538950757240371538040500687608172016973465,20771663582629964478425108410545819,309521021757291681923479196,2535603467923172352289665988254,163513948826649093879038051512514000545,9946829340583293572720397065254828850918602403,309517479477901026290972328,4683833226695308383539626661224009550800974133608238167761,2535523666421370264075031688917,295012729672812405223929564,284125609867331494414268127,309521907543375366842169056,309517479982480116350465761,11419310151569971976482688010827401681598789348,4269801719767414501,30993413601521029019040276230551270,35273453658931121895144,30844685631846404896490,309516888839801699788666605,6277748302984790409881668082550134044594904616832256620272,2416657242362676021826424551153,14273816436651943170311017570728058301887461106,281707020430324315832628981,13738544065495780246155582180547462574132311799,34683860315545277478650,32617572777710674949885,646567598109646045878659342467628492549172368222107392,25476598186909184560250469437323010,33945288105411483809540,126951497169917125697488933090860087046,332092513105671,340888605996808,2337443590205144230533671565134,3222097073683047908278594518848388722872483844548115652798770804340594,83085188219319142924822189584050435964,287123064924724094276169424281807763327,13738544065495780246160418474175794440569501572,2060145016977928338897092753285,3141197484412541467732938212183138730749636240808647726748967643822018,13738544073474069125600190647202798552849463236,233958488471912458624851263858265601992,19148902437564278814242887327299536,3083188748848955523023515971899103058876716854590898040560551936274362030638282751]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 89288222438830487048750645956392071026008744381230851712172278611559321111468512550239756698002838375251382828922484667103053180372637991967005164385281026172019569052444345509758159600891517332243059984343295704346879513691190915240275760180187267806878006993840031932549375899646770907957156615531278804952638956141787950301886932545736031417504598269334684024470660910880904531539925166172482996298466186973767799554600137832360628216016498371243116024684010610096718532819940425834722942198777922391988890703469118655045830848777156685055474326496088398067315465711022778060031216489490225812642093721125656393283348754613221289039757430993772604449580572158897280337157065510140246577717856652227072950671084054975613844125304161818972259966243153149812121681715862210637479620801703127414488949824836846489106655986999301945717178455117723187105655985339788093540075717570212497358436593685121339833072800722984180466432986456270819769915775011118456397055709266841669833317823158721554929490612924357417343575819962681024665951377100881608576212927581052334862148822632450579069526092561001102852786289996669660225659450730963001810909754533547036027662441935141885864314931667632512734569534829193081518542677572312323682500641705340072747377928928232204686816741752444742962776487071285612270401728196603676867602261314647050786637837164575944067600126195494036605353803841873540822170981247585318575642563521515972824727678267061805756048509347540123872702446582341934352895132707374499134419001697588248694488406868974400529800862731389550965244394471572206090574756842691006422689709220121264148954472520020152000078984528597090753913484393497802156328998098745535910438561512430690313549154696900733384948245200925490896410078631121763478165583001188244830513895626142749467066167513226898135708972823021409915186779539641273932577505150712016500244043429254652760959873056622987359159869631073757337611753421486431015208143366893031683644156762980216928179151959115460463876870122301515149394875803096532745052671461873722963284235148229424154677241620515420139244563998818839139839767607903794446467496986016894185775502648000760326492011249981733209609017825503544082029125089337234752283910845018650847267081804166404741755249223724389646591898312172610476904904118499299828850677708337366169094685733020453984521780160417759737353960047698319526366599059303451160099443393322250362651792305081901179842966594748416195089880426634131619247539015652801211938418033896519160786896232200225885329245500350471338224468867313556425589864375176131323904116597379272967221831797510064672771788934941021431517117687012528733958190884843728142918567925935321639687653983728171914271493232929282416957421047612405497595130389390234444588450924473166561194623718525699319312892862765143488656852381729229008229240221535191348453629268636623769109501697796130337711744899257527806388238689889470116927462827964665009715523259409024851484397436417107333210711002431031643865555022337371932815487986220601229576214928286829314077459021322905270057104082818624716440260217176569814892816281508135536695294)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [10385831768338971542009828029904929,28558900509164714169729300489091257,35274372424055123097869,28558890615315806407566541313325326,383446958546452815885368434104387052083557934862553838505857300835,383446958546452816251814366327568408716554302707946261559592270276,3723878399419406515654096599493,383446958546452815886215949542857372934217737346149023030549330431]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 892563858376436660352657785241387187242843387753278572594568327478665360347655701755333445877512134163449254751550454739315226451352108815914404790373208712042400730661196063741669113896076210188863718289893642701005554145080090526449982723304645733017535282056167899212972802639755221855092458249468461306039669160565909001124037864147922587846237574823804484854151771517652313132209212160998860123449440403955867588125595146142432461592080017014678508582787608170521124006661633958292162456478197867072857226100322415172326768856455367036149797578448022011436339226621708190195672316141543923649839557489610625401256923992730910583746609740071399573222540808220963512327697686988735743715939215769441678703625196176253451933561178068755883423946230224997102575313104194763037431443041104882242456783471718570939264344046973114779994736071119611419642535282795379869475101716415123841362278465576939929135516884724529344923898749210665229157759166006944241465856655683558035236413241261429912689984670243259338175854155330368964342841382037030348602623328441342282873866034388613535077190637416945493239482460158352976786755797799263142419655072439030317152218065697261216400433630895093618263846386666983062058737717405236805206768022251065153454229306931396999395857832117494220544600830010161160836849722617454548548015495841813268000346397402620235108839683706034839523562503579488479715603976923583245809215937593921008873302470554602993315931230806597568858236700203681504386121274853131202872515608794063477857670976644326973931712922460221646704370222741880564816968282460411897919588393514231919508669604757153258861135640406780717775894095422044631431517526242086616495364738215063888308623399326352625075715872885561025822027099817453060933079689726440705227140270922478359057541363064613725546922878183615818191586059329227338650948660914126390273345267028861152691986012493577241546745370167503039392932712012605120739185295012830601847923458397844760599123462404765491033973527830827076369716140079496347308813397573717515797596791863539437398243396598895129743767529506018465351235510307293993751557045510798165218867341803450851503606605816732318020060675901482920042956724121386002901412894857958862713367512325092197565341509646807026632495185328140780327478882059186763290787609874967484550489293880842031759154423409486654757733176682376019665396017926939057695894106899267948472989399341806280497013781068821606251279107496518430113039355265437219668533899777738815415231672824786818814600531126456312836244368096216371276151350483872273051575938509990611856127178437142138465182531677026902746551082347959459357699166006488859459843786053876419316802198521394242667212006068318560009907820326567349546948032008199274118404869793534244574401431077739190546939697383296958450047968561401977902460)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [46807490056940041001631888928758185059121843869689789586782732,2297877871589615669211180841485,24407338781228873671429809022011972436669486375401781560031828466343524929,3367337155829680722555200911939,2535528505667036074293286877764,27747831922914379166236754385320519,696981374021534855929304634939154931464786,2535528504486714880682568464979,1203363411144443282389293368076417704147544,227302996751809671010335322,309517479045548845933935216,3723878398829110705291095980657,2535530924107241687664913037984,1393954103679779698685740509165739033639666,3397021115976288838954561256244,1257898213499792208667982183221,12008493896337467128834206813797177,67132910440296500784327855546407959354,10304702164991035805320445764057919,1862040760769246302469631130433,3783299521305050677263134079810,19148912316904749350100104012774211,83086648750906405624236197271744297797,148219307322186890113778419954778913606,309521022117588448206273351,295012730825764712262679368,3496093804675423790061449001801,20771663611646397596335467165924175,3451284598952640865473684210691415194412530150950078968756224106478432,253228318989209752806616308317693295462,1862077027363117149589393521515,227304325025605711818472301,139582773647307166123072249124260756808947792231282,215211524946524076824804211,4364990335613596728830167833987964686400248217827969645436,2535528504486444589916928031613,2535528504485831964019036928894,2179001770810855669714056526719,2188933102911955516578702474112,85080734153315734698247934338394602378,3138925056327426901029602809591795661905887253486514060242,3138925057058177719695054268693638078264028763314480331765,178940502614072778361289719,227304325025605710206942201,186182250858887068709829629,4305962458182171647]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 556552788959660363067901372119219375719343313503761234434021975112521002306342837286924051625126527314408688984986559941145525242992348363672625923009590708027228070285002972093684719263512678566875530752097690765461573243770605229004574412725521992087207366645222016979645752571604442012988198483105950527069704968907264596919295044034834979665714990374170169280843600318814363770448004311831227564091496118121882655100439371025999480243314782558999014661168307529669460201851805874140068965070516510503373316507941114454467084188631161040860524636976099720914746960464939107912385113348361692342120142721169984061986109062022533605499487392217531770591034176612396191317245109543044165683504018814423597322716894376492758015226756219871921918461499324773836746033451772967360612485500597031723886452939532339197993799163813102889576690746655655701446117208664394295791242746890279000809811382008396690211823324427003720670137649451419437141671848707991259790336132646637272249904691503282362344788536365266542063261036793551030640980884671108013886464159726446154869444593481917883708065570349735225307784250800429991462485029308987039865449624379130437081398202461947460253021268205571998792734193099087872283221384269290531275600951635588086680105503079441115863560050925795878844555022302118027142204483559630049266171127408574784764398164617764121404405576883667632968031805014550323161918045855491332126717817354573858158434628218108110088570187727488126895087841687689522307308212668479360860403150867999925388949812346565520015223713460101134699003025940553939382055048801792374457375164463239691120287974615938709817047775220623969251504471199700953601055206175246092275042944808582762243195408519670367166995845085371274513859166592422834202961659764106452033486901881680141549747430961632746804944779499161951213907545333480775561638910014691212848913411950942701709945195937183662358949279387580816942859049460708790150132599288199842423093836036933776235446680457987749983260444620962283167043123768609257268078975219946497576878252986956398529731975882325635014764371235566622913839407451297723585250063686283964626670688547778944146497114761130584193221277904614886826674192939295945269901844988798900935113581870303740643792704766977277252495627938796979500454883694747879963422665408662059353762122197878355118187278100713468826215524739823613269935638784226535872830387344188620145318783054806733274183520537116775955629544457125914643695605573611660176878012395155003806830824097197267419521740286391083048364588266197873116107180579630250474734330115035137228145195703987645344650809330981840637220647117543633843445961124367483834263061942213600792475200959992520079190138409909572331554204793303812379819924725313090518435903770724371633230718493290251050635415608175317102061894298873666786044002860124044247356453012334276759086612688444179958830344327175564212929270306859181844)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [618735427626834906131397061999576742312612871460404604073337601149,18743006656268116523824427928140956,1624356273226471315081014033566,1822441188097977335875889806618,215211524946524076824608028,3763492480381300654491941322015,4305947072536493344,3783414369405650210799482780961,295000774993570393043647781,2149291208982562845188321852711,374181325864572487258636444761492687080233674811555117,128623563351684304423847698988058668182057656040752,2535586537500866839592181185841,2416686253778423729694073830707,696978714916476474264982386881187235282228,460982831108929473376589694346178168183638820403985771,2436534410725340066956259376496,85080896402660028639841881043818790259,32945662999660591039751851646035835574001791144213829070011861,3433092355310100480006091781989950352354719964399812394464,1366659066207492733503746379583384257019362,26947248841662433427034153641656397252612286202622993520620385458610552302,113022582255,102822034928,696982703330590948569117677810396588457462,2436519902286258062873483034104,3316474990581508827814693441882191914466745580772454433564962321350143]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1166414812315374437642821459723864415953734877605357540742173005645865904282343369705911573638356995609811405621106425101356556544904388795641323431782572793257844163196048684885308038989691240334545756757931185726469381347930607146143186898945564638654711709818873641828573388870920002421234796480885113159700332866462509006299472896358163907727913665571282001393636758651524407437701955531258281129585568698229315240967163574352557594659339662470969078622325314355458354161228868976459898161213812016399140074898334161724232803211567591923975370854475720706923805645573962898957236988502765552204247547732860564396634298694367177177385631906175622636932541740430710661730497928985968862534303748884113351963816564910751778818748811038570838597322643438500948608585494101636788921198702922260188157909886128246738431566545765364768730952113924701476397287877753248547844071070408247011961571143968347291198463398107647260041207601661027436558496628195846878901801646550254849240158966423728919008847222532737477750421251352053783000659357056050996287874235255583174613676006462062524623514661055568097147353715323903255436551936608514321734751456899846366765030305665624385521328456810226427962018475387445829515347377288026225183956148205028538200207146167412463530992416560039323719781005415763143786282503595317369258842242442174147250707300421936562887055760620364862296759440253125354138214115161790753790724855180692498939531601651650801138427034885699742714333786437335145488568531022745549145294720415915869424020099569565399078098655397669272189274244968640539028244035987450348503018297631932470342185830225695121521571472387172289097393339604487863353437270296533556155654133414388504191835460765087560217401654401664541603002560277695792972363192183173263734680198143230416204311869484974747348896011741425643925536170783445424908983982885346034861039506571964253083478723874976508924640617186232769918754589085829617902078284239402518118207318258420442294909009430948333213093627727379227519784094014487429856302149616784280795762252972212778563379359722580962193331694846536675602691325727226418845118179868436324155826553498257424051893517785383834956039835714879264249923514043406992919800643493659626717736847416376053721489643739403483812509831240383734705082494729696382431198503658634875523209471898419274164942189683051418483377890705805215785079141183212754526182246856522996298197381110196530599446579849486161261216217350434356009992851676067695137798325532379152929053814930601205802940980209531789982004459746800393210792501347734954227926586796976031777689113147207634986166772465428788464360191872729028373317865926535813009541196982300536083953764702030129922682332248486060117901563672320599017849880557970162742198050982348085690822621497699047785292905443432728483738342238627130375947263960456696428217042572998791157)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [297427631382437072156179970,30505962323187913631267886192148188,1214212565989171578701367990889923564486366,36906707861340198493127586124234048314943809699573,143571390723706983691033610798794292984,2979278173592668213515714711153894570964072899509696158464690203574035,2476107376105762890976389381908,2476175091301586310109243391765,166173459780890634394043350048433979162,303463109778391991545773893,15253649722360938671041627298873161,288967364398536516628856709,278081128271184132114956166,3370357014811504860589909565895899255256604378929540554540364983615466,8378076494589731289195651000192997863997631451503796180327259543571466320518999579042701439156223]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 24295818030940219408891794463944748118881159886897637698117481468345825848577581165665288775512655452445498952400202150059690392060434327674358338979124378354530955593074213854685236913655797247426847218576879783600635335782964896030721509187603226875955272352806668643845053108152535462976531088288485178749948591484410895936686045030339772326918639247806322416546565615502184745670435046957975728357300225358529612231769660037280970972002223187858340445793723843170019999476842276879361787415765171206844442198487298246476900534708181690096260258797841718527048093682458680253003409838253561697602550993017266270508052494541534149241767170478508536273085144719090809927399497112135205007032406204412988944774421093823327193681448067613358438948648997717309883511454560901959138517796341622076097043868020018601728703791614738266994204458589013261940524585925957472761613816839133198516042101556053083288135604053694141321851776452917285329321657456197393861906869420838260296864387696436446621153610961456964869978297263769146451207671405080556679088081840472422876391521240115832976308407514421930793198978776803862609781547108778384341968288490973406034315360891061678341900734995072518895125157299887868775920012601027925952790728968422142470947782630247713716578024179328730111989312012126662058410306937149542898795690250643585117620286209299956846713953729439090248562539801138300421453811580551677718827394796571085199266690341010796146182852737721320864986128712661519269816467944062795907823069086104362998048478074572969554618254754023892098922162198075337666058463766056507870663743834690792161837971400336378469727253895828252628924460970855957769398101227443301639022353725941364839282369781203457848679818445265962893103954715481856048646072472635596344127695784086501142591253306241293702400924910302299605018276383180676526992653260306324667702616964225700110389609204914083457037185749194913668998531028726566545609591463255215619583841138808074047525432701037158279664989711164208672690392364718721226091665214388135587406726430750538242570884955423353302576090545739583629402168184590766907710485041109476771135841362424640589636926374282600465975722026397563054527860522040879932632258847518489354163124846441366463285870673024938057552894865387032391470277764519929159665385637662203000958790065806142281633185513238109334302122240780257204436312615535797313102099119833379803349707222171772854776852008661031665345731500415215476183696635605635111189702570807966503298173346545320819340577502893129361121018841623225275440054196431881741193272785081789522099816679549485875307143596032163680512922569146815935068988827435814472059089318850124943096655689300880133340710116124344776482164702884405955826344450458241603418146223169898185489073017694483441833646829559533818139120)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [48258592220999225589778,2535528505667036210634339336212,20365975771641299059039754670260255,170160980676984584779034500592588046371,2535598632218290407782499500070,20771049441046023515519247469789323,2535562346734827625166914175146,261155131941134673973362861,1743213024106766454896003137774,696982703249649489134168797501668012835056,263574018381736817709793524,250273620558495683493511418,20771524928510009045533165497106706,26122913731888301883728,2179001770810855476200010039636,2416724941175538743136236749235,371188170511318798082155268511110501957525527761175024,24295872782997841809364248284773958976235212568199168763809835038575870463]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1292259992374642360781776713743357971390639566848286330853444313018920676241827819869508750631191800483358292829789103394671089555483968645868209068429588177405151183455996732331063248760378394775013808628278635640537992807580873514366733055116243625957598882774789680562528330344752114956829063143845125672728594382631833532780524513974666101963625796269874206041456907217883661068541022136310898877704918061561000772226234417852384140010430848660733368630173186678838899590844691296347534799896729749323980810896140956550592833817256564355004912781637509934768028510002025838310419984386095253722096522991321312388165826767347536383717067172544501469751254385894648222836686237125657580891680654794838130644158448932222034345564557833384093983715757963980996084447081309001197598710194358287030183554074178036527693480510123848696502801094966354241532177806811614425456423328157200964326380310252159110757522459767040350533103785642967116072058609624416608047849389570540666072114597083768385171399449266021513121012889596666215877629496576647711508321615971128316774820876465819825422030673496742943305329270390273226863238528217983394775262522584117845484332044799783406752567843652181517873335749209931798984587066274767743206525290742422925919484499553013383901883008071265129714131959395748495195895983588863770708147389916722750851028814924858179884794197983980541574352072463428748322339930526335684985957679519016502138917776911547347803796756424314879679875301686422157838157014312939399777660920545665524325974997692257896736095125928527377200197473164989548834511437926194706514056686421317598124888055699779365104347131070577700785989360387567797447082194512735041680537845323925681046289598288189350012757381063366990003600147209123997756134233116773332546670264076412214684691370986904739964624839148414712946075247025889309139704894788543349208771310054965111475285764779132258552377381087025303872248750124929878501315263606300241311477280141481290799051099175240535161657375694491792758362694268335759440293343961730269634374255216607377435188704831124162305704474319004611173443574777960267231965302342924424472414780641813337379512657756998085372930225196603442800451300545463166540504685761127041640776354700935858222518301911547548638252380023688096924752593021863466366154931864103610910701059439992569014053608595578589980116856533070354529673716683589250061007894569829165162578361761206900421208124289037772632220580388518728530106763926609492079459610924287818961303283306861618564683004332733813312098873195178034544506413539863903617430851992737435111145643840601682610580486696261646675245435160017262989290103922203691282994761317924162539108150397638788914984823579707518919537751077900197278736147147064000700289387071322133955390087312715675928266724850745259093703549307002933883247211097265384715420726480983692199793077299003968748)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [19482031767178800022069,227297536119247087384543799,253228318989209753544558128860113289978,12576401373706770079071150592115535,297428516934219192882283344,297431911243254758980141905,24307708973694864244726999911022859345199545099339732382827365,106349031103135977492246985652405289834,1465880602580131108274844877677,2535530924109241540995827778414,22700476642396792052312181659852652963634007347897984916833198,15416493375809273989673173392966593,26517248784550975873597197787991957923667574215791072531366898,22700476675326250952255787133646751196299349186368731055834104,1822441188097977388652447941625,229723652944867589006869498,706454458457059059317507211068383974485328427158881279]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 9519134036155602382310950568625335417154718949688586060955764659294187530726994534397226128802236547702638220717593213299697414031596947407977097576177740749357376013096594160769405800265669170561560428821700201465358113326456085258151695294526566747966103383251329746547054390590854234590954278180506887813485885539300907578344976603030082104193187178822149005798014982935814761041999392614047781908459626661415441704447314986885079475979278580005752828370610155610878198033418579097753999901872868671760893788226900433588245734731669484888683475174559674771974297843321537642665876369570998230018357343786591628072487103270638593735516959640953113050426788604246045327832248266241503030953676507836712249710885701757586865900409461978220560251574872078890111788820345287174388682834879125058431590956246230312516023736768397848229525242306426548274944968248572599791321317805827564693103670972661612050895897352218326996775207199010893606048204191240586922554723012211566187799747570444496799229459635996040898461644277549447346267248560210350516192534073498158045532599901839711663582795202127838781492315473369225068171183697067312261302513491717609200485584621732671641676607567449226535010633677391461525813231629327172047872557090641946764057136622246195037163305601263545351834566845339943095594945649896673392048327166507257349340277951504570560582401851005047011202505230249979544759049008643308105747912134244869668555864151760106975596612952415020101822769645550000193891878061582187200732001620281441708976019339726802031453367295521673746958729887862147122070491482565434423707939694476612247471543539416700738706840568140738899801687846725380151641700719814381348006821910299814267113250052424530554087641774009631589304017264002256241684096560012062783485144339107471418556581013655624199177493334855210446571333873778282356405889940182321341462417701414239504057321620404546025857657873969673877840149845223079750782128255447575786136736562772754390737550723969094259505441773327754550249711978499128512792964647168140612348677639550592676360848251305358735305994525560905158021154735271210174015455859808496051982174998111418775533288523930769185504295304040953081535150238224551535702595193559034023156828645452338831984250929656190445226818576090232204728263122795606818880705304183916171094670869940129848878157420343205682888912049529257620045395887476374762374762364200372824382543723574500547535817233132565178323766222196724798087175972235970798021366651001840737541585685313921268751268071298982666016805428554405908977995693055110961893448610203365440818178669857093150941567709891487858507282131859401372797290401420280557668556617224759541004263167293349075196271866121701490902595382039542928489795883430628398808586610843978985434532792641581379338787072154528404918891823322118259621785071915116)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [85080734133473633745173506402570388637,302339750800098911372937687223047242138042082796160158,362208704451557730552711828898901659084759478217131348,3089870225935220929666898727519142968866090183428640523605,2188925842863928054217504736599,309516889110017677432472925,261155132914114527249057118,16949568225922994958199660690055811638800172384,696982703574168036743981425088598362342795,1862074615857860480610784920972,3138853207444140480825279965303701507674604343133972383182,3163444984615905648087755958253963137002981765023432885714,3783299521305122719465619834326,6277404079157190201119183864351211217913601322375375668727,205712176212602835515401488067592191261305475940114400780587812344,5394863262785942648138539212445397172891773230163323405823]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 256884719200873410034696297860126256135381957126439038773256213819046771417881200151099545545380697424528020060517854536172329520917410664276081260742423665702192065449092007889366879182342763157607682043233060500225740799083870421243391071574865372210723661057117950064733239143794394399685964223696959449985757437885263099205734779364598936980108564269574801386017960904955143321492452748332490239685646275494576312507811922101443894267709240189042165212860585400833966696356265096185921332762299158295278725772951652564599439304948475194920575724273894429231191665158937981537999706986088108646081399015629404295870195977596842840203376903204803599625883846089327826669062363968444324425589628394674156292366684339439296008523703491079557850244959508516840289808516311957922097376251976760722510311368222838118744906410817484447643885210313412102615378696824514247889891757229906915493757382559707705226176451508612710737848493077687759685694819842107125440543851754819495580113484503815205304248103650633826425283289956942180764328770980513815685819361926870720897762163184657767743398885690772998000483203030915562215754079632143747070825148363336300888922351813096368069321324010959144838699279899158188956537638620264009581182545983132577099931662446538303084086615265357562214327988427151480262359613355915370276768099843908471395998526851058675612578038449392309926341159792944291897029701925053897865324293034969031309963666580280702150071519211948109372514025499810355205603875689237379909075722302897630900444931587416667096079531076536534681896681659318466936626484696792752444969997456260708970056664639940764153729698798379017019531007126126903299514107851581257775205483916925282716220965157999501606388943479043402083999724948397543614654765996183083253197069563661883908394407918616505578668966459597383930399235559407177838148072907678382242892056782132018100556681916755063627798007056375249122703562412353233485193899662658891821815211342674783632669306656829957143317615872168048776427629682803022490723910539391883615498435391697584493081274298078963345474604660046681139066200520885998490234203512583960878159968723273145825295039758981363356168114777203869283514782492433223097752905513417489385418038551071619735599698716825029580436027385535202835570800170511158842786314490310447541369989720866572211174806454697141572631507351050732688123889372013628907666981955057772425185790060921021766019774293102266006609159627123853303327739293897378841142466482393947550494773447084553999806456079437606014602847666214293616424841588552298090133127267032470596772710715744323010266368707480130951658988805595977423554980106580748327729472477904258558511478663874481170214408352062063144029874425061057750032233749611750996212915802349539747881428726813854168275036052092441582264440032)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28558900489821163060016111441397283,28558900489821163078034907997390372,696981373615817339210677008224256149931559,36906707861340198493097873144996549862146607334973,33913100087572523981766689873872470,85080733846266708632088552369308714591,1862084287411306759111644628577,233957190397734095791747765663678088802,28558900526089675608296515554821735,1862084287411919125514053174888,1862084287410189730055487112809,2060145019929407421476946593386,25714074001569712383515939798328624210457104279202188226905996,1881862310573683169057360005006,81488440516912331826547758967668107009205654570899,1393962747637243261255917841398660347643797,282921554708838226303338390,3387273556539072474077889087385,27748544975168081707646068865157026,8251972706159904779941908111781124901233641380,11463263663912385315328976818890185861864769469,170156112898653109205799771462936971210,20771505126306263556753721259870157,309521317247553995839915983,1393963412008169172878099115097922611333075,658863765047480833564429114803056401860565,309521907597321788165474270,4697645166811763763639970433689429197583380355623041679957614225637634507333000954992058490527112285305849850,3451284597346021586260716562518660772520066970500356533222890502244351]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1593326373431965402169934167903426814561866569537845232501886768084670804433254447565368566854225264039498441872017022600786672133197299786273310102349007155793470102823810327918928113496752735454893228874708583225397344875434055105267691276650246242337815949059000351165207185520877865373122041517484014301805566512530485385086916226709699870568017934007367864656086239235359822996340287333599110118047525450329589437226691468405179502673470166534278266619943949632987089944425787883255779103304070806460722173110178662040040362775562288643849564382679588447947465295650926159012286726421548428450949032329739074572309529938084224855384497060351973548981738888069427711240536508232722619126580043190968181509339421807778197835399358056789749492532421226180747396827978448380410212979847472800337423704261030250293093036681703976680502104966050250717139033240898005070468271614063834116123830544279602706444357679049105388321772853560152175979886406445273393197124475182693372644621992717772732016531469276580028221555688407586161125038418399643295485895866120561955470231109105130097052799810593577145602384116418935893710537341125056066715123377652653400307778547352930013218006384943985700260591209668001992424451983597998475369634157339874554507200369702631176419018690226723625557762795983823626255520970000547548357785149185456610845180845403825792108727056824067386571875403616171365367975847241644538478463908340183421408306675482947262052470674367614878779618362819288232688469356596422745357321703296005952987461853212348689346609908673160008672377532341941318152315798854344464130386880158209469781172686774485331469613437256941301791677397028585345393395167738258964300929581029955289454065964418441960771964021064781138579996727727821624090744248997771980895972895866641543500215771969678687594992685340264508226897107730283492034545526339297603116052395274711884810725948426997969007070115166746214425418704659822910024855815934433845780182200034437407778484326159594282510086362990825729556458192579491043366091423027725688950583998874326678151530445160347016994738581964132869028680542012902255552792389076521936493255508765183083803913357938408224963237816712845626455800036414511067528582123475336991857962944936321665670458738862757114754689706116373054472976029203547285277758934749167392976986348296329086069223067711016995678622410196718030946687287771946634586122070114859002952866828360447842092826305734174080064333467957418143928952238677944253487496612388492190416226981905663497333275950663925938347545578893110114947297483511339262507244380716795169404519031988352946880385787340320403316677277091376951758484248006926332594870532932962029808476479209555113750217211065756110466738176388767877122490597728649621654301519166100125725418680066194337510744438024338030521620208753248463315393860207183319646895638004198085973)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1677034467512700373543152785162905922914339,2436547709794907636436384303140,27586226269962689858565979925825576,67599937363292345676968962969742933156915273418796,8251967260312400202859753659304453847555426359,1268695627613262042888339431776659329959996,227305210901653616742778942,302267613945190943207278655,309521317193286483294439489,8251972704830270848738650541472343243308714051,51428000841637746715110003090635780029322164224451868744927301,51428148128849754674765693880151746724102434584646296678090822,28272842459327308934674170914690376992781769323678040268528786640220899403,2535603468218554270910697523276,275159607076763946997125635692680595536,2198774960039219646396269217874,170161467454786049934808116672653576284,20771663597138697861373962836723808,34536322565486463109218,309521907597427358463641699,170159196122080137613480484889288034407,411048357058066169668946025,1862147413749195516107245573081217633110125,178940502614059584221759600,20771663611641675229852597520713841,3050424500902124420003460171890,2535598632220308038011507198067,3387157494051966757516339890292,4215745322583246965,30830520495764186554722439661013111,2476148492572930182280358283384,2179035620733156281831045220474,2178972751277585727135343855741,2178967913803419855137935214718,1393962748367875472442148667154574142261379,14936031068509804429885108476349568353393796472832975257178191720545120478040700111006,309521317301526822622415007,79291638120817756039429322044045700374810105268390,20771544757308350255089959535921321,9946818448224076266951494919852163209087469741,10142403245063541571758180453599407,19482031696802539784372,17525824290378285812536402321655990,17526081796417994928203347501467833,2416724948111604731999782226107,1366659066207492733503746379576787187255484,696981373615817339214071695524770775615677,2535586541190810320817108830398,208698694233674632574857093867522312383,25475914806521648947130672886827200,1285044473919315515213890987942162798758085,1257898213499503969488221259975,2535569614457565370476894111944,5395006938627091488660001431207492915881823382376860436692,374188634086453768853018029318807553560315307078830384,9817567764244700820759218320066865,2060145019929353439854069303604,1393934830117289168279579051821067371825470,45676922083467990029474129764004518567371393091923,205712377079873334762658262964963879272380986395800635855616985435,51425082769578125046617234202332439235983813109070770383473077,626962347713534756747965594115392471469698494513475580775033850309,1198433564971276955659083991494,4610225545862250697167116465345438696925325731746911111666,76332794107072980931965821068144594390399072722409389348637183]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 5851538207912460796516806990596754336605660441747297681497126339742953643118350944840992255652528092341619652466945702654394624169769649604930380929839881208392359619007136432608554983892409809849196821708906977573281684865637325792443326614868146163992160428620343518046786489119261066041407522299041549883927620581388964560669362455209347836534635539819238245492714755465068494140687298278467776767133250046782340681479196394974330914122703462493649318775790058668051486751041744375257963450022189982205857894405177128743624753543063058657182740429038566974596866065836206265026776926389945264811516826615018611459777054522431025987132891427601561608123741182191574753735610514923602650653633451131078489445239399226537007944454361884564727852327361213293877563713928109397335692046326679167845468558636527159959799739382897474271562617700347331775954054009563475090492546378156890371562118674370445962984833315457997854155066810698755786760692565236094942897415121775329141154309518980917458968929660424471574648058479542776335198441102297628989176584700677958825304570585635482919919972442997794524233054069390372838260882081426024622537675617378914507417024736248516084379899346614066999884677082490221868208053110842496619336076664050063758967049275333265847030964801719061484102783844172590410073665320531035610815795474853704971574043301294013057104897060498087007062701575501993182801314447104109865068669047067871022954403678707565890631054328478767282110253287474394141675871841088168115310057092792493942743593852914802529068688168629237291228891765502221049880334707125742269483921017937933100497992389060416769386771116441390105484017220389293936143163824493377988870127543437214514975231772901530110814389724766550816608092276191271426983830368631119245482589285132197741756387545646112796754290175340606362901104620413775939910864020364310123904390152938194910701313510196860231321458770653027087116656370357223854508671899763994691235071494655835027786170975642894912289637007760256531072069637071347412715490624798334841939627501671242468620113409054490258165551134790123240694242972500119369991074116799304247411285260758974695114638662562221972653233287206879581325567583668759342265997676102049673483026917332155550115070053181537186256391435537687439631925889694016665743907312196753108887916193752752817089933750250990114420702575412718975690602549611688010672160113147987277403441774493884464439609041739625802093304506127017664922437636363089073463003466849895876826084835285689916439664407094736096777871005647367269207575756869709738689364820125685493286932024531463234030370556471918142486316074152398874339870013746565849513488300883745784458455750351831497469173523888546646791132509215367839953624929663775200148246519879853340873345088407621970750676141437051900884933589719164919341370278514550602034214250240695301366393507427723119761616398618804241723412642785679146410087752581750226396713503861301272250354134927693837830103080128328796682862089478131505071447139603691608240)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1938453072505124126963317885601132298521126,1938453072505124126963317885601134714440231,198285677884097350955354664,3783443383182509027734415428186,3367337155829680722554127010395,460614315662265965831899742,2535528504486714880661361871455,30911630298118483628291263470291565,34388009956585592343253,30830520495764186554687263879350998,3783299521305050683860203850455,45676431379952696198643252134141943076658103306969,25476598186909184902532839894862554,1039986664816476110624374850135957003094761,3948082694596884958793455468446099606116422372580993190635,3163444984981281057420481687794980824867769523917711395641,28188894899585663486790,170159196122080137612975870623984700231,28558900489821163078034898870520650,3451175971345252190744052079521793593588818765173485303620176794012506,5709671416650406979207696902906889940396297081,5321198706520452569989034302022616155402954207952223259524,18824235340775347997534425465768843,265995558306801545015479182,696981374021534855929305049270319038745504,8519570758176977986015644439924778790004640688,2139382853850444941256790133683,17525824338735171113240961443449790,17526081856871222749514195301321663,2297877869816926798284115692480,3065353290436719961622341656221371904561531616803846278098,4536569970525570968063442481139763944534112826345493482453,295005647204031174551423958,295005056259517751550954455,128617541475307978001068691523771457834775810198504,3065353290436229274447247415235951646244665199552876694508,128620530134518711471289370543784583762366868343790,36962640371247212566739575371261975813283986165025632449645560,2281479631597084555553764901225590746958847]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 13024348100551562308639560503938205453690652707280425884238352036537677398635931799450152360487849714070292674912791133783210094026829724946765766858692540393625456006255874122603387143565452212422028883166954966026356606790838396569873348076768707698121901929515368690810724861762777298614685839489305096306282936723144125045982443020533663095383392452602326942051594897999595593627292641769677831328731712347864717444161784390506687054433444842963834712619293944319639647158151292279644589072387738740621977695763635282809473292974012079716139173509413796648674065122961758760408930875935740219833865434494544145917043197233406783384767931366493566038755018112565357291303026927696696100575216281839838700735454852106670183289000452507735557584728739133377216223797059188359660806770620693670176460243743335570706180764398937940455006162778115063561134972120657665290694841198030594331296944003412860244232475381498482589106216136450541013527049660237916858799555417619605163137790128002111007113444384034687475392828737446328326767233059749203350026373098849140527777456551865541435149750100358573819782378066706455804358854114907539100516343194508362055019410580044958430382409874669022073206538780119314778301764646381131197407124584119290803756757938690529283818390341081839437201810377009149641796475794424911437794984357145813176633280892874979322439792543009600730150903581348527742803259183100057330823751927444201617111944368627313260038107637937900978853283926607710726601563861483289941487224199415157304638782024492394217076185716985309685555786750606434791476558466663516971508641726492602410819253122018172147746662590820843208780375595586330863022213695606558112182789723551677947733360104231571423171258322250639012112631596741099502811854240381065180780727918355657710172329406266886929639267331869358913264469745588445187052238314762008009912332821401813853625646292711836411785976877250039911732434736218891777577144436905473538312279575829372477920216499351885442479044695159803676247631882789487815224543722491836294674840596934759648547773128060078178998110956945204543233837979619868842303836965366861728733293991712412367276215145722677984291668826088154696221289645832635655740539472850920739039326253477376354789233313900807883039523475233831331715007974482855761174907880293516743024189372145609667332614792275765788346479117799274143579219155813329325279295160898696213772393711325058815228196141523574636676875561890398068945587394281483677822133633689866679937501656792095769279031419980300925267476738318140331527044996186640194060231110297382250104585380878711913169376977539388427532062915455860757502969696170564851366076034718240733086850253675512217131510018065222428995785834925445342688053872835271088706855205355472910006676487009106405674910049589116926854380121270905113789335211211282139230877102512715373188635516760405590399852910184316819206582332170191398473926307766261801200723732)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521021757291680311757917,309521021180690184077528158,2139382853850444818098602659120,261145687928841642823142707,3763491271455481050865130687803,45676431379952696198643252134141943076655687191986,2535603468217977810164298763699,309519841453951931620281780,2535528505667036179848013303221,2282665562249336733458682261944578155399159560162218819411657149753075263049485755,2535603466890064579184571403711,8519570752193504854072879817168342402715798991,1546368697395332417187813665117891214331345,17038967250566775238913589023623702496122785239,1608287000371610442325192235129321699768851751596417666709053359467895238966037992,44193886030472369009441319339926433434639698467849220930326001,24297072597714321164700763746576453781217794253000488945244081815128821242,2527213024313636606277626672738732538243292103862427002287703907894863285392428543]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 209562253717201919686228872906544659990783650250890922751133910801552432133939039824339679019726432750830323148374865475979740900653167352402577155598995740093374482088980408999601045991207096404157944029670475546065925666168959760506576148088958026138523760292377223197221944797227516052563831173636923478491489168613413134327900399714329391393740081958323803145845840626871505150332867100316780543280461184453153961165256800936751750590814048856786649359181581263115823571793188923485349232268130347139146002770030740380085545840022537420128582430148000903861363272371699534405131573363515535163917585571054248553087338408470754499650264121736812912886811162892127612130776722449969079651223347705830334928364365459008445881867115111416863798825284514273557974072346680796179808230617694906994199645414618231103657513465078498442895576349155054588294850023095596207727702547565968873291214797198502030993394993124357284173786828703279621260137121770398492622204891805280204767159194089980219437358771968774421263412739006483477115215496057734291217291434023530729574861217758920298760414422768991286377561304612033478728737529482963382187561323540973509528610690349996987969890265877368983019143381801453485118880239160457942209582426844246647167386581540281988328217231313429504182657058925816047985813192383835442790056335311520216545780646474513712085250335035674421702072313720894987336304957421026944835200075786845416212808497817048702751033094314416467721686646073721003552569800919275627539853029428349229153858959732918282499569880655239229333135754873789384982792588658504499606760296265618542480687437031846012821631798146978436000540510215594830875839943908826249149427344318225348765675218276887364150335838528596940194830994752233173384834736062112752981127834213303597046949729239431756515519980429384592081926954253909643191621695227593586859754315345414002789601374876121640200905452311376962573323551186840293831271710238888272307533738093120921815299227920516219688086975810329525422249107055969019442790266408683470382247275088437664378755081355443707141859911957197364869477640290881910664394102725129860094294873352480595267486869756394563519652535512334798335772491008419650276474683662003230618618011421582935766022708361337627427843194565312701625118867039508053246143148511520284259473047633730487630758726196110007740892323883002001895167041313744334970682603448837052101200890943733610826009338562206180908154197053332538323344378041779688714910452886567113343097922721991929052908201000369040811237177533758445994838108090727305949527774806267521899528085618041901610556017488910174870343391032669279538038340141991861627090172343122680709109612237088596811999376024269706192508551972739242729288385548540091754429428019053406573498875334982578806797357828456940757606828014404553229904748490746051885351694896701)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [766339124857012430684505214255170513142162781765422620,6277850114117916709369285306512331933640334888129493650975,3089882205865034220784397271486166255938880206831295680056,51428000650067399758764616024515592848755188237463545434263149,85080896363045947382709650666073935497,24795396738501280452234,170156112542091316681658199807118724827,1862084285050087471287615639355,15497504150216197642629692290256700,5321375302686294537650446689668322929312785273593256136591,34536232504480978456479,2535567194687464722361937252268,44194719785882891064160208564433697537030772620907978601320402,357098796353421296388856110364171047524765483632183451265274400765,295010368525626155699163135]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 29606935424551054120597646314505245730852197344082931864881662201649632361787752926529027227223860089388263642844243285898396030410955875172384947362930340435629466215226990157101577628044914014144766324798627456766080034445751717074438404697458947473409324265773721532227367474727314133810984599316805792833136272408548928218544003097703279653946499475551447262589950226100228751000912910584440240868695866975971506623998524887470779208107220843100459976692760305458945409596847688105076526993586157139672574785852671646695954776494174391113981453434318226640852968421049179008113774601783892554858074202975593155045540205113406589735101934212479004850384910773750695898946718126484515129651673068035431792092728219584523910638718532507928617399233857256223465882971787604497076324893595804461675324681198047554689969459544528613790877172875025692323383357053154492663711400057432617811307461162083257787017623726490005331548679883631277031235754446125480676972715237562403100382973820239443849374557733387933206858274043349773155330031404200278914608658219639441211896420859408623484623841579937469555062315070863874727395369828367775087128138541763781021775708087779066863113443411791623363505279488495967757758994734498875467432998049479387392216941281344559997990215086825079644445097938535484904505510841320670354315814074019023800611318079829846769480358153741278033653259953973651229993547498273409843658301204258047745479166525089260301660966275436043284546316122998016296039158316809494834895249050349223551331286767365363182708940105184086383737451177969202276374514216031688187186089847420636355729252105793092330670621455057458839369368011085136372857975404375058163592824601351843742606314965364819307019544504677687116158072161560115304090822356551327536892469281565988403275865062843434576006419951621545989558270206181652928041169216948557799830421131557431962282390811507157841187186451834705804889393118978684456669134442111940729268471714365509893924260723831076399275463722628352359404410595474185128463520187465893946772675558906999651576075042582022362508267579474979766734195684752514086416943698574110162391117348655475047510343641554786738308024110922147199557667348457157978625045047559834009556059272285045667526905056831831835069063954267261322542989592557888100986691565974402643334544387120968993855683734375577703700119654936820539372287153372373503504318439478978515502668082746554788113778702629381299083864037304421737359485490998043867365143482463691599565727051421408867504225116330496598420838369304675341296790481303727383215524167241318466828105400609555756667077750774549333388604334235978237440986787416574560228205727873324209326375567565658553100021518904158388043461880144097806050002174626124814294220374034975824513804718927654531240212280477862749815388697187780145218368879402837)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [32468539656637070856192,309520136421534974927130625,9813003087995609515713410331308085792603656264,15254035992299359008612283017777263,33748445463787778259314293469974784943049787304454881064439927,19481311094466365247619,302266581756288517379805316,5321186726590817673950734239201210391604092009251500118218,84415795379338193840325076679113232666,5321186726590817673950734239201206764531449196203232121167,516750304391394814046119357459997388350335290226473726628854255961,1624356272636175504723382129003,5321201699675805823678210783169153558350578463302071275983,69999366495992832346205287348193540806563633496291978444675936730262952154906024633768515343684751871]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 956832372964776006668051004528830046815466307196224043571733800801986058849266999164422932885453836327491033790102519557712688618863794106865074277309538827132858449782435456111249256895470485374559312924700996609772537188504918781594128791550695796512075756696684870282541815927247842646931890324870884564679219916187301616397442057860496411897463579756158256230453370707360836359221330670046672711831548264649073126168298954608488985546640608668779614031568879109518955716571664633138881739486491887145155059071344013029629321971347391349766552196483838791721409492270707375717443227418958232941799283775918197366406858752007468620785487763474930282101732423428490264260674105750775386756194007520328630633474878456982674868921037577755505619646841908142050955841451509544580766330030497636605188598917249746370203473826106771913198067593341226846443562431228148957655858618186537115128697106269275455792319756736349303454204128305236084734451577294304730241691609888492875347436941810854007993026849067144265203711662278493572499695075577553649394672959595999373218763379702872316930963754660946683946494949691621693361567799469799046051443811737709726617711589042677155948356087194074985388344100094180533739985098085975884509552679112943687603226097482002114529253665907516297234056587012235929572517717764109702434988966153706175015375305062533229767839255486052725753707711201786877153513449915057915779661796860422470224576758822640422791979008097124004160214488649029052051160303747211961773461018366314428994883203063189515123183164888293437056885983735472354776818841058727433723497497950423129653442397668391105507988576233236436957266998973689454134243098106497076605646651645815533608240507780637992262234309650953107175296457752903966725836261278122865832475275635282725820879814604693327650466079049154295498276040444527460498489190413437975136484103456912956566723780686136373702846681128147113772083142197208049368253383585488453888334001851249128434915512937570840627883906642846128246302717209085808986373593963055394723189898697471290387450057640205187812787722568183794547409335755058457376879482302378868164215642367274897941989728726194077079817908540657197698042339279771631015888091727773800536531368663001533358581500038999780203004178781816129039668456220973714858461979915374681094365156740149577487608298197075923535054787096273035360583390713180331377716196668549772106749771351567421582641967180407946730089818750537786740358308406392310809306173560042324362336036780477720429224879403138609154056333599262411537082749325572265610461004272206835497580060574316099341768077652799994471877534456241271952605201082704660996876769654099931401691336384756906648448812684261188010144915708646869144052244005936168998113111378080341943420506236)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [649558926585793173089689238183741060123467916773872265,2535528505666423584736447845140,3089873219090083496180980967670360220255207847352175350584,1862084279737208899713297306438,2535528505666423584736448107335,20771534832029731627527569276621641,170161468306633891232992272972762731338,3089873219090083496180980967670356593182565034303907353457,3089873219090172769942501657439229208570523772251676267443,3089873219090083496180980967670356593182565025507814331368,2139382853850444941243904971755,2030448966096610019133438317549,93547256272584989620323974671766487930731791668213,1419776134047557939028813009951183382786006219187969733772100923572743257921590439191187063657233119212280844986439480075441085535231]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1121364557815594411648873023416106405127939405266476783642348710013045883502550429181990833434745410275067693827934087915817663853563212243601065168266678936972150355785451194555616465505874157773942746001685604557543472260820211008252411402835375739181159290628932347149934477806783795141267214622469464795414972548257312199855100575161247214387312448380098246548420482420208561342818134603626900274899853599933440267324492364049686150378465925222418277192255132971422247204177281934269256872229869731755310366469758423168811999717199413149612842696396585370490213187849124468619190135663174902559840066353576306901470519675639736898387210279332729814652748979937342462864893446112222827478366232372487648547461646161290910429610281316928388264536931155895688017996604223402446515904035272958950605575237051226865557309862648380615686525275441259846359368461694889407211200761180682276539145631386147524369808038596883800602658093000038747652807042929544828956401690862082726811346163390705944098366921617509078267453102521510052764235436953906367545625464329744206745495928727134935049825134875546978531102391890955098243172885683450749073530839848402129350298334669577624876889669518482970598594868659135362751832505026142180131163078879449127257439991979328654307608145069336137471725453578779277687116704783663846683770058842937643576859973687187966031726789014037938418682430904933149007962979480620585634521367728538089070431135117399048537824780785188127341040093244146696780512021796221180300419758942601934997445267552712852086427522604495665304727760644999690486719231912468467289402002191188817554543219468867458802935320794528538701365591392413664284370366600420341308958927765754616046695305032015854050614706994212281691815923429416782361936179211372416167944499536916959494791641058149396603713347493680603950866981965682580751411418006355946505425984434893724167216561744585178932769202463084174603943895003268814493054747137180724801816991880210646644813008753265136253026694382038785491603524350417221190749196117382115909643269925463889247888727348206013962346071254328547511559389139451663293329719956436716266247248936102325280508153852643769953101050871716438197170966795669904687789355593313180884672069834968783448021469044800041972133275630128880104183503735798832227949791818463235236873723371920846838682034198828933175023872690121896889261403466307986110444273075899572450147475879223552714681725198269491781246327225048019060471221371896752836906416982473347673978304969265548148745142006055645068061396905324626673791606204178551057683889500831034357090724622921218055695431868671701909498344951489062697350271521803872805532976125116734366792058393869543135384579126839868297289192717017274941845318403542986226207176148238088119640339827896862468011068516)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [20771505123888708074341511910151293,20771534851374907582130056791610545,11419310148911515955226479741719239709822768322,170160413363811540364402269794306053372,84415795379343029543531409423194510621,2535528504486444453575875581227,17525824338742845138919611322619209,3109858921119466429900986963287,2139382853850480939254598358387,2060145019929677868381021689204,20284588605422479766244762825151904,44214929742621793280439567301425660056999754651101,309521022099644417903711711,170160981271278016495393566037111690725,17850659747015215159496151759508966,92083705319,286545675079834017578112489,5174301065441840874765391054206717459083941361,10884032354509186571883305230816346892091708916,5394719574154201055949346566185588605889173188967680890366,649551618854599066589791988344220295981886022051354111]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 58101130273557977517224594943277929526781495188575062649340236740274514989933606876577726283156348898482053824824754348300183314483115238605674089887249442375738311920351282690013128167710277938138001448797948428645572975081145699770349350897148064257253245376941702950733304765460592606230213675958886477984671306872501104382890370934786650136963140736161214990618110788774060237979471892173826250417813163470572270195723181805895624381012388514853320199918078929130407871904047379940201889287667885947525379223793259736250200772528269914291809003960092708047198825990940592828832074690347492143798964952783243988141792880749878756387147199873803309470887091710771828305283566195909435293564595455839921703148971246045899610973632954717336706114562825384132578987707401860848915814443525434212070086143756348372984420617111577967288542405449762410810345486848253335481542063842794183160162809798747517557225481748262728796521508570180197342249491935041349532758084057899904692433882552600651564160672771256212308883378744986407468543968999614136175684820823022703240977138006550612789459005368084482821209194504079483034396184394115586199334431934793937877733133310680340398351590587221518649293276791374736713673391122834214219924632938913155619117788631853365824998174812550770750827827715976939416370138068154820054207996243166348587949537632227637313870622914851658047315815570064104454099459219749994286568998460989586886086157068526964998331035005191100637380960581675523666235690496928073613883650688999404448484251487823880898155214327856363287365976864984917408710766196419031757304612587411639117788628341176324631764775750794479617898921355547367861703593533555937901894424469290087111569141932435402655308819560681905823932057361214504541359202908749317103917004787780122454335330193931839046735131194362837163826264727097575892114180547033210683607008895189193500003222858177035409456771454715518001787662149418662921213853626489525643278293344504233580206101328512582812071650769269159898654831894231350891519211017901530062937425325935402052919995028989984434138182169064319274970896226539582141977005210176431576929017940422120911514714535011214265889729579895043966660756207971575360932062596528388662241173167876298155551694721715423354753527146672936669489634634986559180765183152474848222633465960103973371317142437395188743473687590266466316206187693386118912091295006648194453737059814218225020385455333633531354018343717900283928415741756688724390519887633386617810462291905374240514721101636037842994424908884949682713490256449548826712726245221005652759537442671701753259206141712259775578811174034644235743918312007755389469157798203534426156043870121888585534420256225651090015991564930523484630277682216092302597245641953582328352759472946270587331424946101807708009586100281021592877200316217558688469200956174814124)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [34536322565478410049154,696982701302300471814699727166006836909896,4505213361980004778101111758098712407795226564,1181543464516871991273793945074951657412551,268409573888073338362648520,454574999820965605759801289,213351479155282400882130539420792575953,309521022117447692461955027,957874756465781101858724820616612526772784206997018583,85080896155065975563353879781588359129,696978713618273499355357021874203723978714,85080896432359708217188662077546977246,85080896363042316620249683705732290527,1916614522040920727313632339888171146729442,28041825482103433353189,2535603468216824822681478060007,298632719702742254653102056,309521021829217316310243305,549952802976074792341856258290171051956202,93546720629981966760006938847089824081539987691506,85080409565402373894641550811883788276,25513206746032953202044273624451992203122258134465968419035128,84416119808756542218413859168041195513,16714448743360997212434284463806458,36906707861340198898815392278524606979283140139003,36906707861340198898845111302243377377445685942268,45676431379952696198613541573199093950058108213245,36906707861340198898815397114523069406960582842366,549952802976074792341856258290171051956223]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 166092571606032741911201618166223481332739948934800243707196271649531374713237864060158970817189616882156381289288965859719627351594266580166374146442256210816256586836104171318501799750491050838589532507087738435701847216653368790109815392949924310631947036434429933333821725967914405122221023975128848958070634014493034046467824778105435529330400758078590033923611291577624573669745546215107006598051973372643904064828819039467652135175594176236812809555433141848118917471850857477969847934280491084299813125639267066446715843366591261982594995569462265826388638303539825412011087062633511975397368510527139896930639770479750044880719366452921128514680529014204457087102777233114445195671371832009884795779026226607100773859198749002269863624229053685155953777170713404521284569615283646802256949885422539131267706599279331645184693681970941292282280625556489630341823604867334356110507753401561656625731588320821739895375373531452244491302673203012181641545056760928849550842494935508551498385761931578275423017038896960435693042234417070359114900208081675453771085237071267956377759930148456329585367012809781117756928454104698437928156470590331379493811593818164925760395334756596186149306878739696593420833087300563253508715039376169217940041819437693981094105849947402002223204904934814236815854386775587093941465919926342551362671270785016248772810502881633874098482048199125159550043149135397135244838888747106871275373215635588646147918224964122772129903599542270880622055029681134714294310474962909360922066528303512745374779568960244070830414986091914455497524044504317549937054785700986413556445302587911135440379027193645803829251192950873700171350454607276034100069144803256328950110029010297346669388564432777362429116593793182347165547118399384658328727497214524249931106985124236038849314858312429128737714876352108569403140054108430401927396973729911910704824916811686817875034056058008460481532442349897860712197979219428174355647507413447636770320012990722556003623348384160911399620826287423643681740031156246810519459400983004834697326062840841892550733871689490545492882620506601812815227445929482306660828756590922791035551119416343451103609733209968917554886505842858186738111235982308878401239283451254946878044514647948631651923297766391369567219058322251447467838379625983662822063647968251979969016974686197827617348176645899387494447063557403192758490430917369092111610198268041315414165959271446872569482130305374599639347962983755834812633199242549711933319395581391006228135272080706164545072627802976242957149460855088476821253609020001753064231222288679332429501078009123617169650268540940118403867205747336243108255715915234110926708536528209074904343263717790928270527724396849410647431226303487115781884013099238955009190327835539587992051424658979935418409707811470403012404124338144618524636227862558677469665539766729461417922713151863764113350)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [4505213361980004698864486467913081258515027968,5040518367670896904779414185876819871403530241,64678985653722360457209694934767547674491286378498,64679253262664742824687393363386819454829358143491,69060457577247142889902209457602471353767212537860,36906707861340199142204311149417294842315028224005,36906707861340199142204307522344345810880378099718,69060457577247142889902209458045229282114702596106,64676443368769727966171559862884465761279604611083,69061483498647201455738011218271858380923545769999,64675952665254434135291154959453622275007400302608,69060457577247142889902211876487164321731757660177,4305962470803560466,4305953665045813267,386162717001105856462266556480634699755012805785737236,386162717893222785329648643519988305612498033785100309,319167042945930021203925014,5983569022246630684362116838607609251477282616911522617367,27156814112127991044120,31878297830102413662235,34241048387993196058652,4634640696904312480162900289975830625025805039596787390493,4340548242151772675053139961846726109164653270318086281246,4365008292352259326023172358085016370086011106006313392159,37783183533699854129184,37782895303323702417441,17710892081741086611490,9317956058026252149106301031030062254303072700925376649251,454574852319145377717311524,38169094537544264963767523342587101610001533101457718454442025,411052636774753270959331370,51427412453174676620885752348200821194636731911640185135618094,265981981647278481251653684,297431761831604795537119285,265991426614281858456246326,261150114426746624975329335,253904972629681872006567992,253896560373899528607062073,36963890902581278744788390533250547489955271164779052006823994,51426333300905248378194100495912326571665311208439994093328443,50220050816015505668054079587682688608751596212592003519010877,268403669200385184256383038,413471373767621662277949503,309521315283707463119886400,36962615824380160533234639049379222568083446625764120874899521,222465965307826231103477826,5040518367670896904779414185876819871403530307,2139411868069124898237791000644,2535603467923406563660082731077,1257898213499540007081870252102,4505213361980004698864486467913081258515028039,2436527156283483226676721899592,3109852877228238113106425731145,3763488853161210035821708499018,2812711000025158366473415710795,1267801729533547841065360971852,2139414281789306021509197715533,10385792160306327950535919768590414,25070326067007295435862680506357839,9817835173803248191738478056167504,23123214749892437849155330336512081,28558890586300848794992708804335698,18093177169400029696838260629395539,15497494193489716553466154861615188,27748544975167638985794910595897429,30911660032861337989466492813596759,28559227342262408222011327688759384,20771386279225018552927245278468187,15497008931874649060930056977274972,4745241893438643968638427498587715919852471203032810755288232054151261,35049202246809978369700637818116190,26043852017422370636793523790075999,10304702125092351345021214721202272,421286129290020200781817917461886897702367703756295951921042610273,85080409565396324542186070927821396066,84415389731118311823644582324145379427,80425758533430589018134332803845347428,148219307371725046228104183661603018853,85080733846231645060448787113307691110,80427462394501091991190860925938227303,249922448552422044208484159472370604136,126951497169946143606652629514202175593,85080896155065975120127592458498136170,166828499292906827820281540474875926635,85080734083962077540762162490191435884,9679046146375912754010084278421527499972860013,2198842668742131416351969138798,45676431379952696198653161700118377893323554084977,36963498580726738720712299814094043101316999884301146746443914,51425940982046787201338989011410507562986601276568330238875818,5983425351885666930808631748487729529144714349320906135729,34536322565486464948403,1214211236355279976222443309724670699886778,4090253029095270880087980497084,111947929789,105503971518,505897334765668076213292079261020851827484765708540096,32765308862096431929538,3776512036592539554333285426790204987029308788722358474948,4291478443059484928371896725960072473255544750435744536775,193450859274640665521838283,379621450313938518376634572,303472260372298475667937486,50222208569737044839566648140296916244082131397276038030874832,222456519457936985014425810,222464193483615634893592788,286547592640418585009412310,3763566225299019050816625334490,363697689491931661173801017300625598473514423282108852366387632348,2535582907033158461037272193246,1267796893830773849479407360224,186766919199930102154062224684907026657,9317947074175687476046062832979406428676781108893407697122,249919852403992775761147759165726054627,10142353727461674522191672728606949,19229903342308632714966078421948646,10385792160306032874743317551569128,5122692664909508210274867408951194911787384859142864511354110902458601,1725642299275955886629716136253063524464256109679904237526633920518378,2535598632218290407786259175659,10304424831359697510227923646306540,295005056259649692946290926,27666464563740175296339029747751151,2060145022143088970226807101680,22717170333582096533880294559308017,2416686261895964027211686238451,309521317301386068491065588,49014700232101779390484379389388846314634686119369459655694581,155538499742175933069696183466681719033,295005647204031172940552444,51426676729585727862828089487294456300386772749351608377596157,2535528504485291532071268735230,2535528504485832034396907985151,170161143659307871615044882826491812096,223678138060719571755391233,9946829341247988720058309941968798556655376645,294999743326995349807454471,20771485302336689307704715984132360,2060145016977928484033164499209,162183340676215143111669282402397378837,51425107286517643390782565821976004071225084805955029689620761,84416120086069619604328332739973503260,33832327020620519832999479015528735,8544722309367096318254730733753046124737123072503942222351041597339667061594972553492909963794728,10680929328265796131373230795450385605849952783030925242895972104258805341349795937583141749184814,51428000650067399758764616024028795207599551736478174240233775,33945450215193973840176,51424494183526243227624755390246857548204354302245642636286263,739374049053841919495299336562962440019206476159965497,4129922732009881355041239882042,84416120086069619604310258960319699259,2654280067161604426718857287997,21370721497931993524927464936845696428556301556695683403298647019175119488504975251777,278079799997469449261701442,1941288267277288304177781954883,696982702843496172789981111226475985131846,85080896402647935396644543494500571464,20771663611648759716404789316114761,285334240503034133690636618,2270520816254119162365822277335917277927757,4129890081419255752863257319759,37766133853436407907273470970561743405631564574546147659929937,35356560521497952326391779871015856263133349022382283286829396,10304702164987346168193954175965525,210644873014332611124865951678597377275869920471339177506572261744,27666801282221344786283835968608626,127329927378172010272394006861731834361257640178891901373304896166508839887900450631375226,288967807390610255246842273,210649895088078691047086123240059795628545306090178996939363113438,10304702164986902995967419068766687,1725642295057253073978995704607648544528585682524516062346978074745323,2075193273351986252178865992005680884439084151762311030557329909859209901817387516,1393958758574032241575683982660740931672575]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 46558964898613953459922732007336298987008318007366951057370870034561411224856345682560763359338207659246204753203776678167965742616221390188590302861732270916990609022806545041559961696005145219501971216986479720715805721995830508512209357623554568750330237359672912959149847350234470429317591104859178445643388216122675069461752147986436665461943724267922809217702512854685898805365566671560658803085316316493961834293115257601018748437764852851547170430948148875992605974668205266030587053437706510072685667692474272324844712025699069960261119668180738863981053330601564846587009854478936807548842588728524690275937561151373778607067887359467823340333684378777114168744215967137969113858170208070209905200019867192689911427719840279504132665287296163677448097912701163867369594467726528975030626307170001863086333540797238535898516611806010994098417386531694112283299091520650403267012166917253856613721043737037955524839572478101883812180860441806769791942157336509467818784190665396533166713533374929312510984669887005155668749318796702394916143694268152503596727677135933867449976513548660987811394701102865947274812644712528964495130026036908092575881084501900696664823950654319127395027699842935179099561144405927206542815629777564491286670971329351677426034371324800514931675178451128330308535332935061810269860229577401104490826633114405139264668045875828442304345638310496100563367545582026159488695928854652951171177438008231162449457565390537883011766614757207475326041241216968313090313639644079511892749314222697486399749221435164907809981440715861493168515839895287828847757763416053859723068508513407425213927789352222950904055585463666670768910332752783189281117129410685158541595083655183560219939203650106166586354911345315486131531433252278825156265339566843103074664011484049822158769505132098995114221702348095862294071234064424839980734842384918710284544079843866124543300705286930130342392555242928535804095816089524902181917473832250463667389524011039774399361300996658959537793669302896776644122172692964122582391958583439381478556088729370786532365221106449107670382832447067665775889244893072813060712960762591168064610475453548022296057005925377668257792693766771498100288516413016435236008552456526686636335238478720519499184371689601843859865097717878814485660227316136709140044169627697872954764801946696059276171964773245323661129694875159177716250499277125509850690649843581245651904192957322584304290561342439770150871772161294155603609289958026438019015373402547733778036555335673389358021755223877364666696856866180027281822164332489061394759295144467567850357942965695629495005353610578878400298431955229554062325537323313549739887922957360365775605190805099545944368056912328441061212233195319505038554288525683986729025964075053804632628879117337363942120086615226817357634549084955617253018062866651534389965680342940258092158005903615893662498716466308913652738267457735737350592761431576461295576315781168811886213666956663887090351532672277623735289766559395619528166698124509557478567620779852545924175097433016775014351915766317353423669732909771143370242085182189546721742212612116410767783229396185671478149132134048541551606473146082527499579086252039921865084020891390276513090265434287267109103165069708766152256048100498691045760813107470038276452470777307202181058705533141144851205039490103496750177918628882291438158592549342287739595204911838896841036003159621093644936494694653264675174255079808786)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [261155132878085723250514436,212782898895321977332226571,3763491271455138766296455207447,6277850093652031636208301582387114881649997761065719061096,25312216890857310146492862353765455413921267924076281230449265,28640030157249989430477396732697205,4129916686052077215054167693944,385089046423173016672923053175379369907713569519661249013297371775,1339510257932844314071214300037444623129218,1671714174200165197343666973501785899349793564038402954164216489499405,3138853207444140480829267649320769234530543994537303792431,302259497341694917129952051,3138925049019204954405153348048594700737987733332116822942,295010369642523277441129376,210644873284114689522750192185354461112110831687192047965362904035,210649895088111621602692130553090232856880657103919515017205439465,210648890751833959733769916826782519630254080727048400771683376114,1742348079576702203632351694552537171516403,127329562905338005907166180445156851752941355127004860419124143872149553742530695798610943]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 897934675583755893247164158123219802207521376939395950227649553023847117528324187332030101960473917090306272915795342735763400409153644594594023784469018429928442818144095566844124897328800061497500175119889352540203441230774832711935455833617275332773322823234693899261165994877846976251736443981813538659672648380837644689636646479329629521704844406448281563419440549282328698406863525372677295277839830773840514025004620270732316700327667282745624635236721505984264649720342588736896480633714556822827035107876243441828971561359941945990540682892593901254970595217813053639818020698686575474376426786202258557828295802251515461499561119091146559401705661883177340329454333278130191786016244023546266721492062637273083137635382788388042829680376407492187512287497903903626609516993409726307695755834114846069425134042456541446844925267639424812021818503068142197579724173074797520318476596283230666839269401704143651035059474809215138716182562856100430847302159385057272440000837801355814250218065043029500856747584025179082821411067947526873497161824102358869810845908439506353128303669129861787539624097785824580432398484081349295666473528714869005914629138731096320313455132437818376504260954604649973643649312634935140581144578219711314016176710067030411381818894043171703202261361765033452548933374010429932119304641052108943356971806857019843032829593955378204824224912179983855536954494842765972296099743425060019895286697018002517056871876352548860428473399245673266383218142317719567231187889176153931658158661344402388598371680731454207739824337642253216397255945895608172352790739909819148611151626110732781098422104165243195907699622446455439321096142784392606266327433013777765931729221094410763244175103803251148207653267327225589862891715535865201163592773719317593157983140678421992998296585292565413679603971227248753657738297355385925270936345350966312623989039299594122379561034212919261998954261644925943056682611958228950987666950031200337288548341008753703805377507287021958703784813874792050440672337924734419593133053348580405618233273441484471067053043146359420833172036665421743086637855709153924864509129128280592124460342197568385195667002295199533021480765905891901109321323519025102911673191120700398777793298209181734665260593732860457332001788335845558456073537443941813424247625847818215005308141608109449910026415497980306639919521250688158961807766822084918642654412765025473194382287561465584987174060599577358608180985366839034994861789870982079115689291869824640731842719652779998996733674415883467592704172856855046617433899692248429717435431820890270505457979852285949133274673209024549513213097640611709190733963597243412521138267497349449425173283120843988348942813074210593552594806098261890398000938596854857506590597455080403456210116348215502721505716466909849142362484858920)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [309521022099574049157307430,3138853207444140480823950412789362932784695959156498554174,93547077441907800083267032380534490709768914230593,143572526677257799496838896751829081415,20771623995146403237001118296857929,3138925049019204954405153348018881720910481709348453539176,25713485508312954424960676272453480028117026063714223129026044,268400128506448524370337279]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 20657335707529870300265593812533114310804881820115881352409589917305115856790067883400836688859681025355648224571421639481302128813799779239026197861204145288582084121587098865575288356522558715488053190310665983860886537663267525595967461436806289537963752228561509233397993185427651379869129426212356297083232139258597073338726406745630639135536521687247713947459895659985845633910736110335026224299272008083758372285303219981805771070828410005480074463900145098090956788782547572762154823257192758190702041858901635706327919127137753789621092538364875143401417224144042194985362436573481524333378655307772859252507943728160152534595382828452809506205002238169135487256093154871947957619910127311585795364199102572484551104131823851175754314966998337399550942760427459056432997900224799544061429640002514397238722452351599314537775427702969329111062920687759637324947758848199662975796240433100655895404367622080767666279498502802348425741125856188914528299907941756383331176257486969679727136559433731404787799163332015780523390991276251491684302315315242577243163592814956859972134571363709100032039683136109809457282774139898919425120749368151305107204523424016490766658727237606314191182825779506996149691599451656251935223264836689381043289798845441185853222892113601425475276051234381569338351381100567700898993089053830572124659821373071691469969333264934826245108367236022998050109854313182189355419987214931290332188239586333606440939952328486094180071256421911463972013108433045584889398337257640047432224698328925989240326239909705293651130223494164308689032260475870355886578423536138924941341819957914442742985355177851722123745661812223117605112877084735972376994486102602446796064471639342256840238518480053999371168945194385375867519442317355023414008378089830967519186786322270309141801237617109610371683734240178022876569498432493719110393237987322975418145968813985903114556854054234119804307489521983020749084209645784682468636271566973637024247725517383237111315465581698711382610300034268830383896062004698142113476310813737970519915957249936976662143935054751208648330267608606258198825947722122223715856999554167154037137868024653669247523921966049416294956473355501148592821835119545189005589416860557863486391702342590663170815873088917159249281195916585274324323184820101179738809488424949487018802009933529153048519439162902033929667680829296245036613782137648164503648945075046475328921116476635571127080729709831684331033141107828062976792567005856742626536114700349610808261752486488712075219526508395037449650045575853780390022654928117349164195428888443394933354460352467071100838103197281808900864334309555080950623113694404771954947176821178170595662320715800609847624015660819555972056489105902869395966884954923633228870045663619660682146049998)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [383160791924333554788079854660721702176753165980327518,412262447948007033103244912,25110883741714736365568730936772492992539999851152689276051149,401529026903171312286915936061737689496003250798045319564427189967,302339750800098906055701185529724733518236924481298200,4596960540662671292436389417406561682709360376538016534955076968963918,4583592460634412337604073191037443242554562591241706287587610583293780,559522975822507974100159328430617746353962093626062995722859077467,25110883741714736365568730272158495100082063399249159135879071,25311750997247110150011475533701140425397338773472008240291785,2535586532924921354817961746379,1393942807675823516741776102833339363647439,15542744463124694178508425633693006975933085985460936048004113739155648660687959810024,3289317560264900604083844284592781279634263277618250308955458396151807]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1271585741757109619423685829242979885916845836085196123568883630403298558720696705410092093199619676266301614893470498944072550394051097295501626856342262115809848407310677019192337398710462871719227290487251821855522737132214217180217617859267054425888489097504147403555355252152290655407447348694274791149739763262115107620178581303117758961066446511759149474031332632028866238627286778805666072110511564220809459472078609717715051593573284297130894050821946183361750765426075696031310285521508224235849039777490580793722453314943518526009174067114698754300420945624976559017408289054796493299891673346305403765955637906210275972609873399270845320497898640385200652488182324519975491998936523490382761074614264103156423662313413188859012502298516859922552681723588106434319025303139466158132896437700491148631628598629425241082429367676315918097852240099469539191371269144473467716425213012340995107126500329818766147077157555795352900149904654546427336026455807122814777991910939987119536648715235136888361573111906317277277809573148735720951511773114514602028602661923485079313692984400557108277597720050075327898311979915764726859230481445295575089519603254542899123239116426466536391855655826227380988606379685210157178184714119529047357158076242975533123748992641431801244424737321680498201757759906692920193393300573652572810311572523698665856815384065656928297059893865396917277447130685576455861535947008904567590232686625574114285823291857339835974011292607338716601104576298628045824940243573728293258516142034016209629376841710601357569815231718659748907486186059046644480807740848432306491939961883273566429201405086356382268607069233736626315232353882054741339843675125849521035614799379989981262572594256776952469159997944403661592037065698443030067377183704890160310784322461498732669825212167260095217879084326778665887960541774380361277587931712474738399306116959222989541354737782142778013706782074388199130015706446714431322515495806816686992220857649296751152383436433497412232305681693847968821897887776907350847686518150853102624734098210652811059162562488926186661513020324942486951656190821181234080534392139338710912858959771978573263421644567441834597419163737751111798423644087480964179243865304915907033708107477976495125817394355905747820994405202321811377275099398589644271527654872651980305739473588737261585151574733566823236069834094105892547590028323200678537911981842494824661242141148520594922072169064142348227781332691583200905393024136655210048069265258373365448684905320127940246411162657258517907896273437789586423716555709147376579365018788294901934375409181705235568931330365124381134275987735655092709469581567985715187246862295503509227008335952482492288621836599114301516132438530587798062882914517258600717681456030837287760570193872119854)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [36906707861340198493097873144406272068385434427678,15255103678543313638742456420062008920461074719,51428000841638478491850068600660777084948637840586308609040672,3065293425502287154000089144550597546396736254789546336722,227305209928726561501766100,93547077964642003823870119361052698744842958037468,4511969216079686236290368738180489415732825986130866790882,377182885565995354543897052248065482794401889073422819,649551618854599066589791909107595005706204870993175012,2476800170936893335946424291739428180611806890379853619696,28272047035585925424763109815166237248060620509599219745492434019038978559]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1135057767700469660330473767266579804463271568791242602027960372178565036627205227140883650802400991030510571913077390495219236351223665226386718007591614615003311077835116889354186936661193599077636626574691518892774394770024513408893092823033244677426628374922317028729618030348108170136991801749983126098394644565590564774748126973883002238712504218065657243695676312674119320700828262405173211491697792822196864293194624621971805523596293248410182500743717889713117021798583871602628047210073468057109349152057368600481352384567275446297804566807807262668958735160468156627767110570055816699197107427806208212615215388975937029193000103746441542288542947490454214538915990462923418795901779454065692223836302593808575557052066407492620866468594626961687294695272523097091343605605124715385913500060979386057709204568512166639448455661622711541634470129871662618494272032081941479303493098799842218744489255393265237582514992422561580850593957519884495180541337239317626843008088205150935928390736793155950368235394992740185310248617251382187117603267947577889087350617400108224045693678904791005845721380601421648799993685761485886093102328346302828197172886206120388644046162600447095933155467026388518297251493152818882682347033356516472389570226751619388733340582541516415016848076878406308148460879604030912217384511576252473389060688371567049464903703613508785901619531569841622112710365762861591163898226509414807678524089244218917344415432271505399357411532439677263662555511324277825535176848363869978018600810396625776767072622085133996082959668790703948811733144118944704860195237971905264718093865308949312072424780417540379908966909798822047403980646432011524986470414111547161952452603271249595613490975578637675043456600083722466125566974198888627434991241301793138998790121412242695154909835152663596027717905442639714628669300940569471200987353094115235097821080301002665380730138655388206785825562472160875916733817143135964381979014787434109285656371995316258180620347307463689835005053652465174571133717787862574012070367821563639415703548380398348740408107509040687037327644486618730405637931162314752454617426867647425992417412461296615295919192049391795270200889101945292927860401597021000326199081298234751195679201482537969196559332379091368396808842626534631120985361459275226451015788587946470424414746256528054479718034214017220407463386378271691835736245406938773168879255507385047727088397826908843019853604208900680366867073664272219406814686912281857552442146572982020862436738283576360563684697349553588617817726027750090794532321355831144118800740689001574294726409313381191646132938018100828289852501258032932884535073038512257949328261437755950651255171522758794021777984623267980348419159583275176996066136591650823663209893166716)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [302343770509437283395090249979179159258010422341984856,2139382853850444941245515850376,10142403245063246333712832389964438,2198811229291168968606778942103,10304702164988674459927425531798340,359215549098304041376879788799503132205475500696986495,374181325864572487259285521482890797593913388610020280,2574977704863552013446247890809602917534808688835121474501121321395149,25312315030440879214838616468236112536424003827389388640674815]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 41748909327307251232773073900938949240232214417105763726283022651702023544946215765927359526425716400272065912327890372263787335917986598496323413972710174611440982414923144346095503524925486711681233121540498666971972054486664295319717505943150804603801677860770572447333051610600664858342221999119946025699184026476850639241781195116167167567852647304822103792756970830406843932091125834999341348381501819392068281005976003440598895970080984234621624181306236046416331981723627083684558320473538363515180883623232023060700022482018751761019403471969309454329896996072931896512078054559062285567171164316924959008850080409849675666017413946781280514020790737332471189166815472317453417737267290616605790067721805871195091872419165098313328700170611753422815516869593249526409904433066592187599753346231303769392615445077041110369111916072446251850009934081259032951129299979560032714480681192466318969125454214082045953982674247861192016698693489571424841600106321493952810121218138341065648667527965576400979622437424475805944408591351115275873367523111858122576962966913938579483734465783384123970535707763246638027109352492670457279445283467009996752484442426673921465562886862693562766576328558088332198132070022899104448720630131582146008981300377438038102131101617300569216287462340269982832788950086383047643060634724663289629329596508441816647817199956321725906287926364580813862619156928329580090581213049441926403530369598396781083145984879780957336929480045277638163793619132358768848971084610980793250663800818469924785387709755614223253653592099126387302624949177369862313776589615306730465958488085108563677550356786266722402284544804317983377650534237264629009660899176437586735590289544527261729635056295138448174317205862966305271436996508010157312419779962399590159180906043110837439552842336072433355115500729974506155426071697236229241129149609622918980426911991696164363622893560276436546795682932849782487156353225914836034973815197138993407342451679769211614129298632274438224782942654198131051554026366566770131510859622902943580176152020094829166022484849219458983750286062864598455808201161381098609938129399260865973653928572637483632439245747529615057458117609458511477337484234074627011048362309220418061049807594583125455538390281428755849651610879663416958262560219367910093098487833015368564147260591706599650127956311602039712046549820644701228061592667721235132713672530679276417381833139150623598962972867136439072620385228067022664596911619797898042240950168249145969376018944479628444503802365454015184700313429098864225469322422641138476095943216835388375073282076977689439419077468477639212864439170591776927876948362038753253270817738464923188707143024801983751180804277892000228528232123802450796836920251675486000636383242283293922653287139656781694512498569)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [36906707861340199142204307522344561994657608164689,261158969836807070031832403,2436534405707068896059181262166,295012731402225464567686488,2198845085706867772596064839004,253896265442083553451730269,295010368489570968790263134,5345955096275116910142360772721727248643017370496037578080,17525943133832163980566098675787106,148219307381624932238080345750983697763,2198847497065253061516075754852,27156273680172707112294,649551618854599066589791909107595005706204870993175911,2139382852078620761446905832809,948683696300717943905848392384520559823468398703865052556276822127043623009052071,4512029081014119043912621249772027148607345666994108556781,302797949921257166078061255818868286788982620698448228793117500919,20284291494975577000989612781299196,210649694711269629544349302020806401602383516249593190951133046271]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 59657647920170905478908652187579518228887110771095082656591025039684235752272564547100477272239126900845184795467187141818853688505307741026465871956528515587166642005294675059987697260383858919355583065153703588678227799104634193882355116828671771302725940836410602361333531624888024676279236635551202897894967520560189779209332882162080592387355086075513494573800837106468800655536011726685571567261405291886243827031427348180921652002278552901960384535738402070106369244750163739936530018705264026850887204092410631868063117518999078569103464198613683357558564664893055266531590202535445091780360052956514031898145134594239011521423615765411609505632730044249177901021405110684220939202254073430586101031619269625330129046654954761041529795459482663203956636185760776319130148672684922210358026398216941798256500112445961172234755380401282578863375166519170079491216870237687746961447787354210796508252154667218314989461187337811585649727491911171276108062655844831412528744048889160102946136288238755221674437386537209623388343432107807625800665561774432104613967821039152904274596698087490573414048427728988305770387856866726731212512286702589080836953763398291238053225952523967840207535697756327969312017913838051280449122365260841854603950158041360549492690556208199565168928312837878095334476045803609467973620800863212043503676135320008416711639159580788179857840361380294942734887338057267428256012827334893479062479883150961654836168764503757129733575927105676218819845818684137441315089324630333611038127505002013848017709604699794810496618409815148618175683682727758757298008911078182947077107245722629469320941639173090372355076720034616194522602567969194435962770832683653098075541008745523191272336175589824547794025895409152387043605222262425284709059582238741575759727695430388713562966241878361738151075721477440700057825242642054180007783651891292640862537469851247397538096285775949921585094736235520936608992540887092661263200568453135826123869726541701648652428641862319923688555628141017064101325259116186620147507916848398543044411220705200044359043699904972034512365940050200893619535337761846626566083917034721639823686634824450350213289055023168863884419273191989010432682103973373548165144967535888746312326198931369790217456496670364900274765725096457725711083142830755980644144798784826868525705681528528852113369300450264926379490287476406648548819133353180324445768113731099860894291955949000979475184207244213125040744810639472265335235315499702078551266990233431682915162707204526168359832778155410663557376970521977222576537172802098500296271065770310551237580263215546326707769198452189656941047626605070101199617915694729503859146955603676760644634256517316530195520674928214319448255137362313170473936177956761521149597640197104516928711681707842096855099579824693429015098354299530764143564174912053415648)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [4511969212059976897916352743653768889243776704603088152127,550784799928421430265811323212818498247360220731205299,769286236842228636662927248647851621571898898651735732,2416686261009979848927722759873,148226447592084869775325148184008681175,1214254436833060366877486708486755272648569,1725645590887672295638921799519664423793202051097461627354907930978176,230931693194456982004688847,362208704451557730552711858611880896511156880404834298,377174481708513351530007574203926771898968034823825404,209004190153948421675228012413099794782797163997424351316277651455]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 75545512568075941039893737333273973154915533229710894630387279528769939189792167960321417699317677364464019689623379423003455822476493911865624337269536904727820789649878320205619256195925648453428774679118740611240568892581566668632357645414477163824092556075451738978452555331548559175706443574470323277475563438711404342369599746974094265657740071097562420561896132308417226131879269144991448008810159157144297807993831223911402777534804474482717956541915661401666025460179166059636892073709944564953975518531726515293886684553266115882209966596801284330530530623675126809869516577147362769770557481431174909486036028450462051047239546479878466846568032212045591642013903983473822416113214105283381941993261070091879419775626524518899388857469564636107712918135686500787136594052851329620728589930237498381933821823709855435551635182247984342025943007688413654340889811673307522181258535971385794041421749959998037979223000747226827122847712943196815623695939620744860101862622718107096892252082243277446061743486698275273890277375922637734832454615990712069296606637323128415179848922043033285562093538087603609512951024212770287068930264339220238339287374189883035165112832800222728817055263190761533725272808778194023098418682332782876176601910384768650668511527625087854189088295983006483639972410195006809661256756743281769021015986265152640045957793034630933349719867881510145362307254350260624161445063684709345720625841880257634785528281381770252328682770987268118056614490861293474555153418400290165618247313526462172051810925545038492062215626153740160477361248585309114802568792425324821762670538047626954054231087728098725425773300506482658355639314895194211344134229069519796538522680102437749068791655687074809587694881787280990109198370348347376062828891144493760082678454413427950883234194863256992595693135042107962957188473693277878097695991128617511747571189706294942058387561869910758237014567356121131009728653137455955014388576380939557887074588065433052285664451556280672002979053161721291511359841154395024779086599858672806208415595982307188360015106357083345128896917824930683777401941313052700389423565858672593275915171780270115013200410144551154737382659700855823200251934029194197066301408197546640128642931898565764968863187088760364700649731657553363701406606169506969298766179532090529656553918760833880636182211960685594443885474550006259561322762535646233553924479772080529604747747332658088922333042750433704760875392205762133434691347045067960954885599635669651465394923761549478807657480470564886341174274767572256654759512263664393409127850181433481018618754306475172339192426984016647975967580924511363614721938826830832858277582478141216626444873985228822998267489705300694384721466526948335817678450814734853184704230075336329086807588622463827549191925927687195599833199741841637320917493766418092696435036780)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [44214929742621793280360330676135384375848696473698,2476095290095274576570725328998,209004189663501952631146700420546461598008368727879082930709391486,36907198548515293383110491155371242793953973955003,4536560982289029468479884236822317135843380140564342565316,36906707861340198898815392278524516907290592733641,68297343657229857640760688939272764699393119543993886048709068,13738620298053406123488049383899975463304063440,287990618739452234636040839106809474568679274165278581683774745048,6277832102199671799096570654856736247765008873273816443383,261155133310233358740515320,1712162321723579683351994184745670687840544508965062333732350484474365,1699077001907011100634563620620815842072295286135102124786106081411904569427634504254242613759]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 12375900339070619655316121822887728279771167760637229710644670205423618360722365245411541538619714248749295463221164644858811973686555191921170298205619741208388370882197845852592106137357967558511159599839325930368452897103074699503341318917394435897608535734433736123034141178070945047626649782588730480594170990043486105091514087751780823474683028987070401173762840601327293347670606195195057048899750214604955325418655773894688158058391046369581993111219913047596002776348838996782483266385041135958275692480428482698176183217853867810868477090506350477020648339990597264280938376010519959537466928280400657330286572768971522054427610575854776099573545708970475465054403162189474359516832571300559892858665046762795652323031933015907508770080859474246400550536598947469950601201675909806221352310990311375011436177496663949350640682942966217031008475084874203751458684879114073915299284649630103411373178430659728453070419881534425390075589498279659166690602194220211298260880035225010140511931827123203935744895966520745386880274503352689769307877084287641343413812824314632291054132024899998138859483060903971214585715654592197408340944360607444721440955972368340920890874380320265186279551467131097876031505547835398173514105064373296528265699549428500921305659123022156513320028293139031555410093905813810009813727404071377146905512407635928549016292253055438799597663105738424051313104709334557301250992482188910561479115938496830186312789287929996470273709843213866200500003079609795198104653985200633114651392706762836080290331633079507510220419243560487941507894555072644706847036784445013554444989297937321606234984741367056009978663700296255203459082565190996674038756238172897306648914358789499931142918123853866165890077657232512099586652281032160315776523530507449766194454785446550346207593498629691837689212607862757294069951373787131385297758077284438271941515985567509803743397482686199218102761696469740544781725933348025190524402739744113919342205243841717462915933464239928335743965147240731659652452985236431911260032874398564895146153339563123100400365392202497692501022593101904345935311975598005212225999676300269509961943090792558494301695535806661834173287483784121773936629300168992081699652041879623538234474151226604120229938663237297966760255651219681190407823800991585812346816752335484144997791591174259528761607179658762293159545499206828094263317057497950221997428929253400095095085136828340322410029999274345805635065811829331365223867502688793328096167776430318117912361676567180625598627704723810816386682813409480515667711120229544283200001027770917418040812968131695761731166710807608999591997615793777339546169351541718976032713594913278226508783594492985035092182755190719947295068791104055578149838676301075476076316477670905793555500465144443878402543378465603861812180697843969044280444669825094981)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [4512044046790394625183408765492096152380496204980132702728,302340482130753288862875185253927609349313118922533438,2476109800747425235229465274944,114741616453826454426903715431179524102084602817091,2535598631334360073257547164230,162180744597126237475716571027415820886,210649694220844116607494673051123495831770378754066324535749569126,25110883744707891718822420113253639529941471717867743850457742,3367308141019678125708656044780,2416724943979443842336330509151,85077488393303639970873769544018357128,3289324142082262636368794473280456088588782313105845787670647400754111,506863012235299056954839208365574445892674561860677784693687905217,162175876759327694489543861091487771593,3289324143488333425095410964379672919387299590312773407230591131642857,85078462147038648314173806887490612203,1808325071313863018951195738496730533703493014676299900480735019669586652728585215]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2392679934958554145407770989434123291226222053085644301165367508767599768675355868094491906161607226114338564814000268190250252632852578143829144672252086548239692085029403217225429963299373473670108892279411520274018590810779592722949776400778662413003233306794176506350662386671330910690707203612817211228490875139088940937759622233650363571100382656256815908275419038532848945447646725434314415684000415359592825098043556842147369789674689522370307144854176400272658717708819920788941059975571870879799172211512099659215748909069672260608922352441765826996557937146400000277798492156174765882496343856672218837725975691088599153435356442737701425282088878366110592648338512136460508862919124963607653425274471299122835671824649633091851728765515285662544414291065968652218632731573840547962307409416867780827932620733758982633758762862364293904877373774231357142391487497031084897969128847594316621687189192619307431788013780322338205606770549224426870156425501657740547943204491084029616653406556987838382050831463170212215944276366547343306321282691273756168624280034344646412988914981642303936506818576887926704022153220077784778642790320902929651188412030869590026564530396101094616800210999023711219419639018609482223522946712109112876743163845300522589386791120128561163598632546102620853737091678225697304024251077758413992967843612308885645485277864462609349827875808111056481772132104640034486682478794627625193920997112055139363201415970871744042330899381141241230953871218905481776288430878366301672005089874106240086686257595145317572379490667181158536372079192541934626940413582427432856488262296936624642128516307228254502853424168469094879465756615790517803509441716019927499778120776976132952239785688524545851793203374155037095474944481383590293206019733608709136302455590150902036739880424462713472868492540862813801538643705821567788316911547704617287645371929501897711487294667782663329775996129661053680451387358768679990381447091682601446644912916744929087036104366426744727277735008183582270150386386102302850864078582556558930320298262832700882341497620523325107997805573632647913698928306579324213449920203803600277809334243105765904440451833216831003771932748167126346366504651936091445284895893470470394750435684011985665679871333399270743938758083477939481093390249811730023620234778230265223843261379238446159405767318511403938166094678972377442128145641207058131613041025641311581809481236546150101051497983857774491945317879728433820432164829141821467558973416106342912086856455459584514986877004113144853087342003107709265402666705525088943833090563986077064954075662771269679694425289091102041018804624110073391735319535394954922502991656438018582568351750686260561735189786245438702312899241237370706813121116225801940961362720930800580549528248154396311748193800430927720437327453100407610874737399589805728875372)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2179001769923538232430102604905,2476803161168663479262420422973865532049940011605798874308,2535552680640932999160428195073,1393960087801413921185279660305341567790425,1709663027287422631483229213035055180016994,30506893262560674826278969238384000,152332475609761617923698053,62071120887552982172957560078097408850950452824998917265878409,3065293421482577815628731605985733870350032855923694169568,14136488660802743356807861853987383859284038475710735664654280682121915889,2535567187750840335532506902007,7009505211838146270593590695218756741747780922199729925810833242532653847264764461080220773912352442104081919]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 63111910012243036355715124225848704858317005634221459763483381231648520525702696512196815887430809947927811066499956906673237407997213404563876444180156413590491469659492173269463377288704486092664811887316896778500708550124262389893756425023513176976120986162507793030137726753515508362733041826906873502960704196940191957535481242416929790680364258931510551279033422135177734393909163021512188427920446164723924669811723340693325880031222169157225069623998689822521011280578063285107188952065814394926338872591272661834492336894207833417414664340429828160427255788619600771109638888257079476426571388042841336535937217745629803149091783951366261886010842503089055970761463480778188570729416246180950525831548604987163583191707980469560117429316223454505634256255536617098208991897956254105499895451531084981158123841325219612876928614592900558961250208001703747195286040869812706896588367530838399777109832144559601787110295078786644036760245231464912958049972001186170369688521494324471642997347245125812699706512510423285248513757370150847709377252374834674172557321760529039607480161293236659362511421011484770959866483023760826519211842629288576649048952935416056840255023290377451103132827437105480167565631853409289493211667948205085820038150955855347951376819543258686295903704082710885710693484727944468224149214720249296490493364923337851773744972486142895082061237500737792396163660674507111390468146940305867111484339344701610270754529465005730386021927729098826287604622531978407241546096961512478872325881829756929985732207262756052916632516795334521198329117464562471396524664192272843561715435029022595937096873985218083206601584257611489598605372735381320511161728115653468929841447685813746628503414404717984348044062336244786983903196973759676186997086336798775498569909955367951022939469886089822698649562694045063235020259519454763538409625415660379511117951975991621268088656217131175114076950788183807569051455151190583338222101721302280463640104223713085403294626238458870374067877722714402182639056632864599685445782220060627519230283287491859990602111492428360615911368880974680549417032475490966376501682532540579055926453044551554567153810532056957293691002331708677800540993867835905749505088633200669370404424736184825058335250932572381902353253479551525647946894397411535400746590835971279988041577102159280583069901044432424688037666923176144603972611943119020306268680464014008608373104017139154943602598875814544808526882111469740339196527910971977664057790972524662793129571193096090644528431127710656331052034076969041757036545173577778292232736819143540559209892442379734642797623713253851895823068687696974964527960866996396901769573212568088818933424068305999571773524578879486005979362056266170207936391193330908998789603729682572795379873295889657356525363427691815741095141517561016061)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [3050424501787622185336264355354,2178967915869959563756218248791,302339750800098912037551685115503112554611556489817723,3138925049019740243070645299277782803312069787035019701958,3050435389646270299072333770519,374181325864572487258636415048511383546446821162676086,51426627686735264801130932843708440950671064632480782155706251,210650096421260767464851738679703243417164871245884937706276319220,363682020276652858039118094391271041921398633101538975941875134455,30992789678531565876414272769617912,2561504323391780436188024971988734387603837534282353609218214548926460,44193836990615061300997851872983853609717831787298890885558269,16714587392645397427136492076593151]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 21383238961966183183271659718472372936607536719879296135963174740367936892461735226584595483597501382270845338030052061042493253259086624309073148043235871675404673851919247672273398777933782729936914489454335737188042091969456285505962744199326716670101771520611649121233232855795012172014172031484154096198697057794682053018582312326493758110165123960352112967900745961833323833415377745552697806733174793737266337725945905443937653914659582274669583363798793807462519596608156063735893433122166973689301055719057632316408062750625221406250031519443098813339592236290501333252130631576080567040745317239471733500245901141898295890492675308623544791972910740100670014425617179613249613272648153315978329878130218282190016525223005040009763852953077006885160693396814341550053327343427492005402712049462985136863840095130187162347511838131559006177925527825923589171674048040301091581884677744277225654539113790333462207070844333429277956682029629337692096722151996654003119838074294198430319383527196299409881711678855894815717905635617212882861368491842872227591129915686047993661185075071040428319005804940810293263556904100159213943460237078810495803061216010851057035601470114668310661121495534491064982128528650108914156830330160948238885736858033783305932945421551155907324914445697082730700923397014154039229241081230973525207961760883050066694956392753700477092754556118434526077274276009921557214683549390705754012592781214928201414321611237134701510679394129760306238796738962997056787199193370600733268906742239691108972913072607472619929465620746858799526104725865591731456185185359941272230686699116775751471147766928910091807479863957802851979899315187862047650429958374801282828712791989481737212742984461620935394824138677959968592478635935475899806324266404532793049104161521206064789298815252287045683420060544020860738105303581925841283133289704865950622433328253487463893580935355879180470664309012940658414489543725652537853823040284491770637280233322988214278662767136186383633001643024581756115492165228561937598552781661044892447338047203868238879240630038251483954993461677597851784800140716004373085523268529286545109392780277580529425481152218083829548138159820728949294277522946351721830106196475878325587570644551449846363584607948229093654593121239404626765135114012917496518969124754913913612957205408396924048237961392353460950785613802470493924057731942121843113497001667730140428546571421168121603120718695909865514794599045248059889584571974890469578386063028562111284802208788451907090209682693637693663329439156559131929846957000119660477326966770869167683965066696050959277715381305295922254067102187981286995165284894093743072348100228471786000842268374212081561510783974763821928291485359195408686731236942878519232643555569714938565752262168)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [36906707861340198493097873142930514528090160820423,5394947053961048336326758484215993223421836230752922431691,1881862310573575060661037986119,374181326399861152750587673949595260639863223869698413,374188268711044436127694126584836409165393481597120936,362208704630034472868173117535411977780468040381952428,3050424504739119251528302064046,374181325864572487258636454665013001111074294871814643,25111374155253590216271846837928958244267768329668805530153471]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1531708753035573134924857486737818653881042616575289976041597915858540647847279166162211370562262451282857124045699443199107075001515447472759191859799228982794077703317573344660531747957367531671692516011520165829661838553210308049815719021546751061841389510174311928525214101214933915385374848459575466508655914205581759494346308076378929755517692044910627545261181051174409793036906417834355483108695508487305211925188275523168032621067859406324593666515168388706434589911059670311593617141703428837987261860522636655518135037744675447348815647094610051117105315362402187161423856569613868672863454777321325093597555866313391424892933688810701209019472747783985940294154135654370973304983328538054868589072217359771684003086037665214469356949434200133968930119183401524738726454150755785683108061678082675734516377014373234747746466625221958378300545000412514441136312718442416138286375455103359755902736634594846892516552386339619900536753758474023443730160216407582362159139103618600786172989388019384845692100838337062901074132464844110786583073866120817872377850169711266640400642097135139608649235320370000074393255450832604305635899086707321478380642240897808129084626498949040026072609861440294436702556264465129828985210323707875782146641619438209329028057211560255315824285113373668213168775700125182126549945435333902642829910174938163556579876040348077142485358384645110747950146553922064116146786003988033270486847797753136709447769948427353763283670350898309497355009959932929868515677453920225128869431366754489992012639731230970656813245279667133469145397730607853796982547248749931937466827023103600132959725477720544057910417057081857444495080996134322403463652768125519235836846454691095454918925959052696018146454861253664706845963968322664677971165422054199289927049625023930030939295808307131074960105420917713726629856650618313056481672339843894292569820370152055947869750012473935176448641744657838042364273721718937551544377375849371433058948515813714660734811517071242417297320052126018933169235238132493430735155845963812814787839731957403606702748131113553506190563532538562005523073683540998950938712332734573196213922382956099783591889836253455490773620256066708836455597790034081097651355931547542326742376228741992070312723740676557354611292676428275590305451051583501455393026468189812885391722675166056057549791211359859881621141096194115804139731600712259122684602726256905566641775906832726014557882828382006876272288499474354788122736337097515909075863052858534787612828970486965634286547450319964696145680586352078283533568107581909431501241157963337370020098364875998246158733570294790314966297699602967232390236616505684491409454706895612503835590458296592754595293872209875277254435869574708945881383718396319836262216024160521627954821850994661)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [4505213361980004698864486467642885072618976214,4505213361980004698864486467606847479506990039,210650096543860407080368754021114440316050318165261569907556283355,295005056259504555800032220,213351479155282403686107757792408138721,49416385691332577994714358676953604008373683784173288797172714,696982703249649478249851419846925911847918,2159119771468162565584593777648,115805342154145155246434909057517910141668949502684604400113379041761124873206,379988846829219838224947194611296521261946761219443053596155381561571832132607]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 14310669897645629901870210485505567373037416431143569828863994903853345676069493899509361637214523942789174792190358931512257224665328650577238840444626007989221771552219309129935484617042872309370954337723680294988282197600581876656193453397254264086252908913707247236372681008584926494076603756151965510309366624559908231306171744807973582691775707062889576650506788169608365926453494186807076045368204496119437296818824230788026380816787160834235511601202309495552577259219782693292421757979275980616015782130780823921481097159313557707725363861839814403488110474866013450992772210416178391770819606743392856727200194473503740878398813199555568642040747511067953824351735313609186874925515232938204676583917951276177476560657891479781152991066980685154114463021653328829433482846745552031084144699238498550506042766577808340325130195431950324536749304608792757105654883149648590797172081797636875212807395973570214636613894789652681310123635100640657661931378787552280490420587405097750074461390691350997837787620548966392731073086406126768049403378392091274728959718488830877750268465277090985177494051207139975551030632053073758416445318153626993510475290407341181671791967319109645542082332085724056157840089931735633349602204680793440209658707144012285816752983794273473613853282321610545462248368013060424782822402021546312150193725207494045233249536411405794906568050827438141791918252484197219434294199935939562983134026280783685258427370169773728615353670557706420176052771913496598798416265325424765794228367114352200666721832851544503755466174842066899130250648138551065114350163999316254706878218633006797660118304929544167411997513278292588807687372435241671125473199456203411498173095888902255945279887334876042264638898178393212342943683490833444582734217199570088413552451849538894272485676685651920068634350022974279354367467625140993735619003964812499129272614882257999105998113040903946456163276186120203020754928338403999515701272194269862887183471883968022316816890022284320740511288084169389026280046718280441115939963851451758928459902428360645778512730925499524484392529979263434684767646337807019695724174384163478169447096888760885053497748581593656011616295263653423023951378650128460067563317351050486772290034633538692819801891816528841686755921464717837379601960389649091876858575874504337033495402417425560309626934340262573533251180116118373753131584278053897430698147604888308409353810476920629090658497117978891866959489201352672625253997387314039386674020242576987899484677172723945531295830622067400484030113271454906351461209947674467627624311941656265983747028929574264987266266947510947987495282814306775579320283042787677828040535561996757943037014969860614871252234310520690984341112652252711455834442666009172885794414439239297844941606404269266496155610119977238496983250430845825990393766468460885954837607168735823521)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1725645590887672295638921799519664423793142621512799773675952531764246,3114333279521616913473024034394298688864452302176854144094,383167734770805503657137655337190856776991682115073232,2965908460113579309128482159464416134444358995466745357183737945060567,195419250819054006117613058340387838992202235881014779339667758357927573255463,1393963410872017459767019475234351719281969,383170293246186271207565352541930279584418405496059343,25312216890861329855831234375755709378039808966594574519039475,30923274868849514911027504750849056427715913315279679715048978239420036602,51426627540057499824479623540189278114235258423804421510460923,114738405522237460555128453656754115749169389401599]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 603913205288746842993159553668719465152692135397718139716431247194772266298641241073629505497051668059766489149617530418504600712932600045337343360190022667729105621501115674508109518660650811167708745636891001882468029225630593344382851685180776294267131793628754152808148540669691824967054439785775415489532541432085775036980598319986328495194653582250835108541705144523513472959944276398431358998449793802833590101155369433779041167119776235189068133708481912201283585159868682859811025443432079904906871789934088147350860295881464613174723891911803495369448358042725666211291509231522823451917832334276300832783444629713126906643781205881467002086992594090802615651535782375230696139656018601341040774909548111065131459853266904709250435033549117332623929235748160449297739111341909620141005448726518513755444676938421661537867867515450128415662583911178950528450971291255904086096518023884592295934037574301478933016303113087977031223124178552004272281936305281678310028442102191847366060811840810121480267913951805421757620796817003940136637372005106728179755710333197008575382020948666286111930962263520290882316587590035200334249866665065616581220548892641190279080861796549733869271875896583329438854058054073226739718485993615038950714206035437078223540195205948646942193501626282291917862886089598405477011655114066517043543491091327809465448916851883186285169308780254554938284662065596059538131794507401246310985876824350182619516891753180071811710260145008996629043331768274571545925077668726660139194236975923171383424402499248376519552900280135179782392135086817426889414074107395043538939568744096121738998475201456148395659005200896409031115871697486457923229170884145574566255555583198484582309634358690946985988012682218986940277312393561163543477650550561591246417320145504476441724841164285818338801229845366033049503607656270726533807482438083087922456410614866184183965312719732266893143279379272721941215217087647230860497109119377396791292693700101855168287671673785785511841986249798558137079693705282912708751963141764759587174791593123710779736878421287227227520401753837695360856761896673316313318662906211408398738241754172349180587053953269720629144330448180500587987717097124811621421677608700928901654789442890106487683748758074835887938037383321411183086112073889818446203837115691672488330522197799941245262564668200889191533875008659760715537274098362822855566972214195696588156234842762194888854884411557440947469695299942250009916229561112653191334880025011641715393222845580962282492697747768644032060867641346214650201298923413967109253438972114363996603029337287856110401136607010100196999903718746472400430048104903263714307424994895811470809536619595937524194672419801982234564678582358094713489107086154698480999084641110936)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [166171350073457306536847184107223807602,5709540723626815599025485734056233333187606397,23303078414984974126300820994801824475216896298758512446994322,5394758492116639885755846033271114156156848845765665552281,374188268711109778982368437041245232880854587677276089,374188269246349441818586332499764127399290896986339308,374188268711044436127694215724982013904225632571029488,93545829024892947787603506453420067813595066824694,1600874502709717386291283318948725668006396455055818417364695193929230482187679743]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1186064357393332070872444486003569498540753892544537366591165927822246878816918362170444041391820668443352899415737161028216569485216420434265666447774455451448011470459617259434507940224888196937098442408373075793066372227933686162112233055423441995912759800588108315771705630626454490668371090077099679302783408743069182696356438354285679785881220154924551743396114508884591672785778350182424487098779087309382238336339912775363044785037030255409301811304831204792596478927331102264851758459721808375281963576760561477363632470616529469741345384023451074375797073455490733522655691189789155277697597296704316160500774012247793943838799401438538618715092586251773945029418716956654818595876697150118144458649851548009970773977793570761901031844519717446261324453875765491481628236394470494675432825991843668845405645457399147171574964812186588647829810227447802204148938058325650964627603154206558707922464200299021990703822666230217164446266311428612246532346777421790204803775622287121422592605328751580486243221949163321568437663109016313641150888086440578771853589420757124124543668041573200736821033146816896299674253648464402615630302570924069000301767210975718549472748796356897247527449305754472850014085318645255322559477663268576538735383758105772504158078050519446694936202886019936987996023089597510664847901235815014126611276168524033766894605976761232131663899110034628361301174850282306968022319408601955049308076657041761779976063613602193777118078900974519169432537231727166871285482976083884613755506802372120523707846252089300103897732110147454207667187848304801933933876476396820457006629446520178124969966152828114530316884035597931146011112456961761935731235556420900509440396542750554245008888652802802022088735465085280211737143976152457709433726768983731922312369166152679316516196054328444514159687198492411158200958219482879006867813622058532897679233100487874020249517451070495046013210188588552781427860147454283600659802935587975038777945315874645641643839894503851615067679579777070551151902328275112908223031135224087122432340764078263215488167075020863545330623841176594776310185217871016974262807131200010206848918996627060982811252339858156898327414052194111525014535673201402881830583315068793754633041164562216897071137988014441458946414363440973684918110662060035326603923388411578735087304279257476028460860479052177389379500648375841021625020637833419873868464133469875730648005733902280448356443181658509404199858418166144468482434723628729262692943576955257102270961997094011028726993603059242004785072324513366122914493084892682483509767310603323551080338349801326322761988494139498067797151466402248356969731492635061876688798955924201812482159891852455230584431066328295845680399443599771641870245950144729485698496699347472161037036063615617)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [549952802976074792341856258252787656620416,4505213361980004698864486467823022460644030849,4505213361980004778101111758098701412678957442,5397330290847386875043985678239182660382947715,4505273260316808274305479877364653658686814596,4505213361980004748390550815249574815099976069,4505213361980004698864486467823040052830075272,1053636360776689440493529105483601099003430878457559439,374181325953846248779975211123716893919530852742003158,49016122393945993843327298349448501260376171324353893728975351,374185711083179107047587270141215154402743942707083771,1808375733003228886533386974757509224501072808090328777313360384571568720263444991]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2550931044205325304522674060778592641534604025374709024902975664968839062650090274510044770279169775543232321546219518779832684852949944011024745885225406254859343872530977653633652995815281374944466364394675051398493641264121469176087137525641865358597191646174297227954130219129290184922012066128754646078745851455793474356802310644349707201227018812462027760874835251671500331779207916448841171688346397269794070127037127288421777256155233219165166591475672015764792499867729474175045538168924508338349066726237363885228683019662692202928476150743730070068634565083027922292308777163205652732736403650730699838832056926875750651627465540682953583744889626103653029976485687538720796490302590731989909027823208804041704393346277487514531974025433700762254220880156378233448382840826418710192402169760869926447911804030722703814973262218506409639835069897654391819371263061599609762635049435323457208199478081567829079249792779107817854832489756848211803696361004736974484328309415914978861083645086974526644169595870935494831938847520287665335339570683115184702355640442962836380319718261838611870257172219940217021491669897219340924488457272481798650354215273354087310665051515933378023079688934079806140062669000765394155139050321478240819339280632302875694369022718346944893476129687982967629850238432523959249519080217121705871342696941999272461453433362975401531561448760408876460236257937060765817915221783595713071032682868952200493475680156872186474081827518894867948540344967514128981614546926853030116755793027325135003162046673593321223600296215395953645207768263325557451976807930289533377557367651230508455452390519387139834653036081411176277653599205272933879039546687911452896014058986213858862583582483150477208658297232605411615168530016273453870882652561510074606082388334166648578244933657408986943921605241745763387708085069764376720515833893928719693355884234418731026060234954251042549325064022937502541267994228621478782496513686536338170541852165077252215561550073329374051420079643946904433344677019006525007679243659325290497364963532594682074491384939400849876397838956147820589980672578855775859954274393198252286999018965830929767386782833176251679022729425535715604078150030126471644107637014924728210099188180917982890830944478056697115813253706032657921340280481538304110697910785871000922259745168435413707989118194359655346870535630210686272273262193731358955270979411463631855850407823103838848645827135753576672217808182418644698246731161952155425751874735640647227539265032196622323967690982127261806786209416099647725332323154347054635363153519610612753329651207974323752941916406837408165247472668413139832886561956896665440548238214363759515413365117055205061289837647249578247043820974515803420440064828937067506831880064234278749)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [549952802976074792341856258279175935687455]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 288 s53 31232 (Replay.Compact.unpack 288 31232 441256394924584874896483761334460685470816360585321361652100696740234114442010602170969051876556592819516345553256912496495399841592012674445467857742287351327748856996898690277970418388864315345943733005589936914660422573827822346492749481810022128729223846615701157409280972330658939370085914549159403648226792896254625059729288694370961954259002404978529227027271527072635969573181962861264866425096578500730293188785920948502744273496607794444089787388583509745291856704536449243090108757391214255210984373989273380149339272443227425827968950798427305657366790457483464753133926352610648057591891977087516543705550801709368541034525640359861698301686440550370943951574200318482924077598915936267420912409732909102146740314145541451695855750926914623756732864589657294838215917576724863655347875704981729651063182221707225355674698270043414510380636768577887592982420301022441666984580052423237798019218087923092849647935296657652620641730009765258604082151809096402628536626453124980317672968858311246699796059261328898060268709510374562586803270623692388079306332251312529226095640694972264631450601028879469313083844775146699792806738562626358189257173169760172826677094883712667965058041450320434215685766881654295587787012091780242079734301820947262190761892065564276925681869510729630183369617873287584615445897221951970928683930999201481388483175059707392287740186440644105592997739316677661739490575491127119837135817419162773379001386961042930617105233536092365988839293042503117586032608991264481971874838930092889820185733276592905481287816938084404086604)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2535339891395421526736339738624 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31519
  rw [show get s54 31519 = 2535339891395421526736339738624 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit2 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 24 = true := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 34 = true := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 36 = false := by
    have eq : assign z 36 = true ↔ Seen z 35 0 := cell (x:=35) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (2535339891395421526736339738624 : Nat).testBit i → i=13 ∨ i=19 ∨ i=40 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=69 ∨ i=72 ∨ i=85 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2535339891395421526736339738624 : Nat) < 2^k := lt_of_lt_of_le (show (2535339891395421526736339738624 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2535339891395421526736339738624 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=40 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=69 ∨ i.val=72 ∨ i.val=85 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
