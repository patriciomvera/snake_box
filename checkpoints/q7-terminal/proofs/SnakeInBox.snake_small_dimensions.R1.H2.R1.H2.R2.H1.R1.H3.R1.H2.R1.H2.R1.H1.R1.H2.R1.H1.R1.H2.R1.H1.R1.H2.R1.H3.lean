import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,28589718409219,46182978195460,81367350284293,151736094461958,81369497767943,151738241945608,310099059052553,327691245096970,362875617185803,433244361363468,327692318838797,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,332092513292307,340888606314516,393665164447765,464033908625430,340889143185431,393665701318680,464034445496345,393666775060506,464035519238171,46981746716,49129230365,62014132254,49129426975,62014328864,62014591009,278079800105610851337310242,389272487235619,406864673280036,371679226531877,406866820894758,406864672362535,512422084644904,103365636231209,244104199245866,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,406868431835188,420063108370485,406868430917686,543208410681399,420062571368504,420062570451001,3268289863133344099724308058170,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,282920816622902522117689409,178141555494978,239715280654403,178141553659972,239714206650437,239718501879878,239714204815431,459650896138312,486040249208905,521224621297738,459650894303307,486039175204940,521223547293773,450852653797454,521227842523215,521223545458768,208928955142225,244113327231058,208928418009171,173741896601684,244117085327445,244112788262998,459651433074775,490438295785560,525622667874393,490437758652506,525622130741339,455251237245020,525626425970781,490437756817502,525622128906335,208932176760928,204533591281761,208931637792866,490441517404259,486042933760100,486042931925093,552014705430630,490440978436199,512434434576489,525629111111786,512434433658987,508035313406060,525628573192301,244120844341358,525630184984687,521231601340528,521231599505521,525629647851634,525629646016627,516831405510772,31947657333,33021399158,31409672311,31408623736,33021464697,31947067514,31946543227,31945494652,33020809341,33020285054,33019236479,26577834112,26576785537,22281818242,3664450022650534889795930886275,66311590020,67385331845,65774129286,65773604999,65772556424,67385397385,66311000202,66310475915,66309427340,67384742029,67384217742,67383169167,60941766800,60940718225,56645750930,302267762492004626020765843,274910391472276,266113224183957,266113223659670,266113222611095,274909317206168,274909316681881,274909315633306,257312835670171,257312834621596,257308539654301,556419732115614,547622564827295,547622564303008,547622563254433,556418657849506,556418657325219,556418656276644,538822176313509,538817880297638,279308438048935,266113760596136,279307900129449,560817778692266,547623101763755,547623101239468,547623100190893,560817241297070,560817240772783,560817239724208,543220759761073,279309511921842,274910928015539,274910927491252,274910926442677,279308974526646,279308974002359,279308972953784,560818852565177,556420268658874,556420268134587,556420267086012,560818315169981,560818314645694,560818313597119,552017925607616,398064284766406,398065358508236,468440545136850,30506893365331175986269552153202902,454574999821002989960433880,468433028944094,3723878398533656513547049144543,27585315141255268490995351576252640,36011917996005155180772,345287726633194,30830778016307463190435649757778159,111413072112,102286266609,25475914766627096899847914417197298,36750057930947762262262,102285611256,86176993530,696956778759917285346620280948422588240124,468434102685954,111950074115,102285480196,109798592773,32470161148251430588679,295005647095979992025796872,1938453072505124126963317885607733932200204,250568889313218673551303019961871634704,297431763849446150641553681,236971304111765484544889106,3723878398533872666546276143379,3723878398533872686337485443348,249909873983393047769216939650610630934,101210689815,3733781910583005487027845075224,637615539443058664672567621270640141873319481126687012,33207976841616005435687,2828570663971066152,112486027561,101211738410,3733781915305948501027127824683,28558900489821163078034899139006764,28558900489821163059899554081837357,110875087150,94768959791,27747505070471363116819264557584693,3763492480381300689674971222326,409051883999543,252568979091303194586183087567119716665,16949764273098238051742470418896503136633884990,32470107067667943395648,3909597323735077185,3909592900726427971,111412285764,696981372966780231897218115857675073884485,1911606726309908463647973577031,3763492480381300689683561156936,162183665868291610893845926274540933450,2228558062140731386156382589265,309521907741522755330183506,309521907741452369405120851,3763492480381354750475570647380,85080571636512317136627024050283909462,257530126738967899341623641,2468265072334999899,3855294611787321692,28558900489820572764194748761084253,301055737060873274921718111,2828570663970148704,3109858921414632362678894268771,2179001770663443881926211047781,2179001770368223919152820293991,3603145811899355496,236611995357473429665866564333782471017,295005647204097169408266619,757356369348017232982450278648933815048300617081098751]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 77446054052175252025068503277725616705207040866237883077259462565105453754656521125767634332520824146710839195801508399812759673825934392965062757728595824098291017816058775635589980047767441891721282298711561854361089555580955627011459619210518694445941083276130621160323432972869246657408918943071072817650495184239914132113898311344920060764167153156524289641446658510980510191834820437205018246230579981737744512129974688831725346121007131022239846776039390678869866999915289180775834923851408040157840846873115020043414947233572006770541631598068260163867434398495956905325687101617739117157858628638430980413546351562063664155343846653101284432659695416478812447500730806083762159659190443116548871589156142609646058616898481310308182176267827835823935965786785378604010617422785400469921457761356000933636616376192330883549769004988374757752286603926191929877381476745479545710526835197229990091195421893528456600546006300184843958303505014150880668300062800824035199998242105715187702367899381177919594093755096374151385399731791988429226285842161592964073861577826971240727254490756030487720990042154089435471069504409938256559898437169247210009109224998303702454926247687166871821004833922417389894270094835118509149836378900018903536233550886969560162768109684092503476245397319454627852082257451468995923223469516399461770487175492984113046699483489835859001043467811151230444806836171315356633053196326220992020840333563739179163251983100220475247819215815746696877780825770284887420227257744625207830598892196359807661904735094569060791368502054918759750588385473349309811608627079843805143582956622565855831343924106527488414690597705871280687955292481206150434837068502569446237012141115820387076353203464298015756333118824032214645975902311402615653964252732076165972148853647567073407513589323052619814914163705110239865136731381893279386840549408465291609518898853724338835079604337272566941002536263847759285822891706698462603377857328228738689562764619809378137621796302711310914749383521662526475111694147657347397853541665847991476928373352579259221941322841769226228094000107271517167477594800737317758807309744221207280179845983742694406957449344500055513666797513688062979928343979604646643204589862814837527803320106417303517068384057995239541269519585684212982852880813614142469197554321698531169684332032668209610721654174431155946997074749702754881594054515812074762059788350639467878223522745076947814361803864199399008744664713789769562642350000787410013994407024440137365245075028603254002853936624783122398918692479639121973114816557630835338048217750648884534784667406411266385281474578846296549343845369648350173177582367226926355592286120605845997055205526427439173305013818870864521149636734730935210315258099206996216528669203965697869224024537571553713785747942110208552225587134078346913291779132681041242829834905767647449226047594491449977840105263636380598921085870446500738212223413275624513858694832415043107203320251744648154292837101803482502377893534954916603189802538726082764554595934026800613912098955589243656293931916512083323460691558685905058638935576838103697806964049500985714397739218059886163279356962854679769963239820519753535184580029934673799271264022560247640442475804452953182942570794220494523286035705443025025644600802370471403113400147827478151672167816103660600264916703290848443656194980538592066173796608896404229523964828792758335723211431524585310587510068830901256635923715159181583491389150677723479806601654234908487974656617270494752952291315627971788063979844206145342942893428034212227250170781865892168338863380284691127597178377322762654299334545654396426842296272515692330759037193448773616127591240223305983993062848147210329956197445495137981256576766569348554507543415248975554289264344646103986076405026783234)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33207976830610420044290,30506893365324092436534248543588881,3783299521305122741461758972435,567352831906327,39195906587,24795162540335207420444,29517817253581004345885,29517817271173190390302,324003336069786156507730463,30108185121534821667360,30108185147923100733985,3711313577287062051,3711348761659150885,3711348765417247271,336089347386791491111817768,26861305980577678692905,31584104822205959606826,31584104822205691007531,340930363327552033328271916,340930363831959589640278573,32173968282603196322350,32174472690159777059375,32174472690159508329008,33649960036470056161841,4143711926126645811,3351060798986621493,4215751927441756727,4215778315720823353,4215778316257694267,120960507810364,129756600832573,402469848453694,411265941475903,398071264023104,411266478346817,402469310534210,411265403556419,27452034198080779260484,33650536567599693697605,33650680691583862575686,3855534333513405000,4143764709665116746,4143782303461773900,48701314078768254816846,4215848693592887888,191337842971217,200134472864338,472847183614547,481643276636756,468448598135381,481643813507670,472846644646487,481642737668696,32174977212080062009945,235322603573850,516832481088091,4215875087778288221,20771713134087215073809799312282208,4486062474086584929,30992789678531565876379095108883042,38223563444901229498981,3763488852275532137509664199270,727881529561704,27747505066844585657975389919941226,27747505070471363116819277444059755,101211411097,111411237530,102284432027,5709469936918560072515004891551619684361605807,5709469946223156062821293514314445933764678322,104429884083,609134273761973,101557443197612856434627254,12488896484581893238355989401732141638922408631,1053715655224404656260171102906525287379524951521137402,4060585995976298829747195679489,37635699906033354150659,92082574085,32027385062549857801002,2416692306082340262381890442027,2466271564641497293737410827116,20771713129250330392972684065051504,4139811735620833014505708589937,4169522296563682141103287571314,3050424501049752422387882791795,2466271564641623431916009689972,419653684047074223209553838654693453721373265296306100997473833856,301058098604371898172445569,2535609513438380746304740889474,301058541002038669656855428,3763492480381030438512956445574,459410703171527897864082312,3763492480381300654490598871945,2069121502376488532259658396730630276780938,393640733709204,49016833681418294042674896696670310372247231029824982048379809,3733781910583041524623104545700,30506893365320402961618717065876389,19554352559233979247999911381570491,36011990053599193240510,547623098323903,745383748158053465130343045965542476846390947089257410,218002235469401622465695805461166822339,4060598090105047969224826229700,1845483489372052427150460696559556969399964689105664291396903030340609395735401462,225278414936972302801498972519626496961598303512778793643781370207245999838207]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4877823819710890223760274828106562724678220368069223541693635703820573457318141022550362468811081347316640274431807198479417102498695056797975694677828189017600345615931875975097971667697524625578310352736294626313238812726630686020904102111577915925773082582399239916769720297629520154326682172522343654854773038160360619568702964980744164292728890541385288500925530844487787965961028567935860035633506072584952292651443958197417496546044262594387629244128933441702945432181583467446522000407893757337940948042945054896512384745554377682793567700138847972805382304501946986940408517221098206974599468904457880248093626126866523468703113797328705006540304544563005713815595509860473738764285194761842892416729684806955103114811392774023810797327328473955927721950300987497729376437039672955732975889367044341294510930524361561941312534199284766607160729923639518601771541032007887830402175081757773410348836564377648024940375708410359183200244558113678295721893266956175943765433475966291451943399906600270870757853432948785029375194846005625495831542406071378902573007171992025938198440139712767593923007508400103676227919044498694170939286969313962759480499853302304692019610227605223066598159560273772839267295328859022480410806149564941345389141655079040504773518569192105452006386407768026910591117671096268665394490098907779439575420858172872516990256033929925898996791212285997621778219293052222487348418301580639615201138013719253213500418601046618982530188380202521209271637408317004957653348443484075106151562778253108559648334239150745050215976457969505886032313375172326392865200628870483753808897754815331592304488427463392394170098073686533869637130842576247132382935254894406002673207295025876200834124979968382936425141316517289979078048232234911154918962036455329567625912754100586624524125675533366794658284444072786858982173781796850258111149081353835842265719505016039349443345583841891333783833013671615422186352978382369704006353355650033555207674346275805210684946455163926264778967957258740556599471592579953643444202594097349520326984414339946186830811748253760308606369994660874271661366686323340060211550448829989857008984926165606597995952077078385159043098393535466451018075564320226417765858115554508327359576946784752565156427995373095408144664126327838967491767598526721872155331510306809595465920357845447162729533245661175580477918517247370479195125291383164013189231190617591343014508627730293528557139536082049848662052201308723879394374436614895998135368140794572948076112191498845345572791517390257205861588763910114601690830491085306721778586839678416345568869352955160073979593969454942792600989908627231490684838743717968682176543745108242015012970241414194106980398831147600710785861523439065899955967217612454835150979773015100778393546624649527364185233078348999121157891175317138427244701224389689711812828556158762745944611270505911881981823831305629237374380988470910415502656846180058116677069962428660045430518764800126668765296670916234775333263383612117003927772935612298235378042681881888545485763302759414851072057822944540631770653047575402286901645690110469172236736520924099923287101602043600004694821045006170049639002162742302)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3981650504696468557,275160580959274943604685319674409391183,3723982367187467326350918685776,295005647258146966304592987,251482546378110312668206172,2535609513437948295185249834077,272039746142385536235869280,113023685729,3496097431305398786334775841890,468448596137059,2416716486811801317281138250854,2416686261453242209024809800807,278080538119499985328542825,2846466286233031786,94766929003,8608964318364792093695503382267157236914361460,36750256177291491480710,110337496199,383170292220281214672876385393122718106148769381520523,309522645467146318597035206,102821303501,3793203032468739777818262508750,696982703330798930958641621352487905662159,3109930257630332575125210993872,1709724840527343379986451813412339565073622,22717170354137377332263135847421143,1137534236876143166746162554587711680593435369649476833,102823269603,696982703574227489305465317472948042208485,1388496958548881500465190639003944322733289,50624531894363444936168812121722289741946006514977041254258175]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 143238373709554287238501771090521003056616088266435396283536223382465170579505251285697871696117199993152653620616337370863902356958049248377240304095771825245786491188604240494517492593485762293479179994934028086175238712934090517165082441384014184809852714326465290208259600311322679279647186200874014751883109413608257713627997791007870855996253131318958413757555344914073009020766934722624606551414407141279682946094150812048692000780460487365967159453276530063384283638426570697145361974177741554887140894154775177875988518620525482838963264428597806166692923706314927634227077942050648017458436588900272178508079674574859570436397114939756879516780545015561395603438098400434879484542874221739755106123124292066231684053051415216466028372353578063804103867386695991018615521435040527704491610646718398079792588978682568139263142689496334243789890364403673751452846089432626572404673851671589834392002359643990289639085563443992165416508742815771783836563059677329884874377516312679012390385518895541846974885357756157946201433908074736894557977780126529832125753943856930330873516160776687069163834950477067782661665736326458892898520688794090959574323901108783421783997062514663383077897210144345993634172533670302441375859095503040087138019972046255399243748921837402875257292745512721756336274214377988364618549206618657307291290627873462720457901912914772028714420465695663043686910662541742402643433393614370076188464703657043247045869559930364261651231154758226337098646380869810034939716558956917122932828630492727943766569450189483668551138248861098739733641451656801193100829659646907626833704276182830246825103066509383858939175640986382074439900389015260772898551766039428006232836946544518005911461727090485435625938721444809762277803517475981493780180487023541605025573039918637581831775737556598721326068539275393803292650164759798550030625713640219297165674586675334939927190450299286449595483008651236372299003482668705186257450970690266280925276754153842568118731451710084227412218399282980897264216301996914839355675570184701680235631001721898239832940433246630150539324761815053816541764342411680931021117595327362740019633754083838563918737349264005780470251101551663691040956229158043248009296820273740735190188598013694905366449060175856694778146556756476221281811528090531062379581264497329041513399921845860395164976277096736789096759685392475326631119064120990799807559497551581735452254889126242797047672138959666875860979494525285583460234488117408646608943184866503549799645492263255171604670478781673010920203048085671738235946743594920161567096881641489402147676120350276790169110853088292473580509790332861598365548187894736956989384373667822049666754694028778610840631582762790446991843362647256744087858091083311715494322920570371927275078754686307836608482313847049561871533416271634)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2069121502376488532262019579972065099388428,9679683183549491135212634941420743557280863763,101553901350693110162789913,13737890662200313272906749523541115590641063450,20284846161028591721209543445681738,4219006047621419924979259283019,22717170371062338806881139237852752,3109856503562993133419739551343,987861115283758384816159220931956333818506694743037555,4233764126655846064,637613710826493975226181672955443764653286062159370102,297428516934245611226208119,295010370129103360006690703,20771713134087215127826616226355113,309521907705489559727773610,44196019524696080702415050708506038284023699098228983255865289,60156504533478863879244473347111260910122316967102819638691274218746172400199156113410004685917657087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 59741205504987940417387495592358724586912944581691936971445206206618465606186801161349625571486421841329297374674598637586988118258761996109218370872707833291067938858832741750045900409884809978360869719728044522772333488412614460471713541810314680396977670896554472228647833939597654578853252037753640101379970676781345537803249866622976635555054856638811616317684110627385199874454996499806508465737883983997439935948749536621378228006240649400924008285948914325712800668708833581439208496619114437241550059217345469554864998282124560704257352656901824521252691440774615379055127236102299766578480557231707070140343071288956796731789462533690415041347572990970848368255778690395682329387632173076350856394599452512588753167047515686510580644076328570794088156784469793372785304996990749994076893249609345974397117407007388610816645571257765763550723104423243142547068500877084173660854027386128733195585485497180736865394137245547431757318044246217781403593131011035841455725020510174097117120629333756960763996527238719788753246519603663193117586509714333619092840603026885329376152719527891359365636161241405655918143892997277036418739395268332180354709494883888544659722190123642604726536904054818805810377311112388722529859968353702946450396613559918245751297422975786510167407631195963854741676498260281221087139912605335854012806038175029511805113399716568299706797198196146061680015923758299242236308488512254027811712227832598884285091884315206388013384130414479923318607832868095357211434679027873396855684821333656251730808609603651555469980355815776894585428023615319557571225418645353442133415182786173801263371138184751007794819552473185282106868457836403698872641721871242165693142729592965888011626613150975344834210437186083788747688435127376576132971852417632230035494465983716680270085830379748286341110666438142820360839294140166690029356605580638277077986824134212211537678755155633431672666986999278371966154863500519697109539859321817846914785045446046528015251952816481407356733498018509631561455781501707795131147556365566389134415102714667993669971662216715935202412751415063087319786905446910975253789764433943459692993783273959806609717019176327577666613366215417657604058500685096067310282847056872829746423183625046006272990073153154237683689711352683426677141607961727283191282161152988771568688345704929251648527304461958889389032683254146557380914100557917896615371149433816467418124285816618692839258367437163093199911907595874080315198030900577270238026311914856398073530361632028579300304345666462402184731613399817118848049575431447144397778304057556508731710438180939516419980421840433538073336235483453899947335302922534116523110508073240020377079454078188651716262534335130116515479844604116110863960004460913274962594763676226405656638760470324025378812)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [110339332108,101210494989,110874171407,20690533973234595540424794495195152,4110115682525797128192438310929,396610794333890454909751182709382760541062323102427145802550417496,2386957563523451315283724343385,2535609509748563508814213519450,86178109531,696979375635865440794415236090391373355100,102284236897,3249035627183230612608454298498507325063759895203225844362064180091022,2337513710559841927693408278675,658572012045118344520138930444593268063899332226390173,114634299550,309522350427347328759077055,20284846161032871924516318848424167,115168024938,101209381227,114632464800,309517775202462680950512034,362053791578520344599798427669115815789780573469441289746475981233,26947666773497544256763881651334513252047155480323198232447367333588572661,11062503666920495524587480702404525509575481855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 297980492536506433263231820147731753552962695743497583471807107909649776365478199750083229377613335055052292333068850155713895854647895122118467332286945501175121834633366562969938997830413169597485080215087588816763228680725366381485269876495198795571560216525864696122893672155194300990846591836197855139392826914144857382906582610498064001728343248797525589640364720099532129384627887171259881717095027353448242267235552185752048392595051280089754961581054002347768904938921131968079999970523311631959042134898595049727182761803186376334390395655511856378354454500758682484267609176544933666753857033028699064896474524792806555363430059923328636160137220207356143769897977127666237772874045181583993545599137516760854079479531061035583274463769726962408117127454006475851492973746304310451323765035061061392610774968135064105613427198205364825457480783505469463345854478165239318958044800831498444675645154778337429065722775982733682744958503552901756744528321719019210366891417635814357143801823179737208265226300600514211994071031007574753179276651794404532273918695175349528594681839933455327394999679964424403522475268568178079672714549160837063983936875925883200461456578668827361086584554188203169490899766475663894439390226047455435858983795957983467812555534741010456831198111746392685473432193510190921177283294301045086434008257098559046963579213821152906587271108229203523156617193850448614725995284023068697661072547594936500373695534783122303110646828038123425484283731508861786886303456801587628156720873052243785990375007837092622965288868379687335179656821498259297043975322583165529902456983388661830780975051782291994919648858947908854028737839801472693232954166086610367949876950459775179523448717421290456323950455570182580435296303391475552720714936049322124345159650606112964567730590440476844324744943987125982712490401237166148235884413961552662915588408993980177725947311482112742914791513055831087941346822420035772380720634274586081413473956617818722524228193799182091453812436532747781645006376073107939773601184303051668550107329883679788273435425767063205686646079065985358970353205306474627916728400031376536406894963478608869860030284121670804704311845760373612009973869340868128952247936064036763992326691422856519536062247917349227478425980275966477367471391755149057504855980503676769308280617451844347986688043703042346423559617767452404411198224267280169526519691197994923971388996626562518343923911584699478388341143397074724999721867485414539619364051540549528903034195355826700387023182778889757337907076536495262947926064584526191912173568035622772180545524396106157329806733511234488829508253478635398692874729188754110980889282912062420295165609372484873843548278154716795574770433532678335161887474558624062182723388404851262725804316172743222084759111920351842798683176322056)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535609512109710710468713060909,37783526058004213340719,85080409416844732296273599627350252084,112486947561,4149729772638447439435330886378,3733781919438559667069225147115,3525797111177821447951516572409,2047223800130499289174286087117821508852480,5909940410886059517152320538693359867679883978180517239637,26616099862829574374350941633049018980717850192272999383313509107309812590,170161711675713076072135289223885757301,33588908374265346747397268000873337,277818063226805817298431785350772956033,3387146614605051960193750604674,20771415992205140432098727211342729,766325604004074834072324627678942909849351924737285018,3249024104633591895738969835443208493479236252162411352248604321979358,994181488525850359940071189246127873614269714274255723450375308135367643575402017300460739583]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24607997665870178619703164367561906347743776777602752564938975588322705170828263298240058216806979918303724807184790704267174942151178505488796707611648610553449072929807520561189331875891991121951594478244728825385890275363425430069840956372334607159113682235934510307422918434869712979262977062457833025781381619460362436072978882322897682364649796844902367055340389514364470280769116794031296997245446596436867541980721682400749372674373610348959384325797779592903446701439015933441570800058897133627966514062747901413062687129918622972211666873273839440976753669694161543029604884389739163479611875254638152375177995248742368571936047315236505454184444697733663066890740438318759943000667523973284314156305206432204913071704740459637274024852368321017411475135756909355730817032395829333896324556621502701714044109096760859069357788440240805636323523692127535759001198740545048010446663105963974950900847616472663702402117553376974442682446569468802628273832257118590067280797046517563001957007397973380666799409139617259465907046139975377113185753713670840334790601625185995990202588694455774429523775641166859157006013570867613297722619789790653627166266304509682931191331815730243452543387755310869607779012131145360180704118853270135838960855042641303359614157465455856633719449631820159181784777306199650396102171680929477178301935416166309790102419802799035304043408984689332275441779097255182551107357118177141938585922782865760558641475976077051441549133693194430171645139091103140745913602185632922226271366981829909566512382921153626011545976849366849394354954001273137283039576348363602625659060001509166714693912457481998569590958551274937843718079533918851880476762840702640638340888126802939227590119086730823182760068788056550238884484025687660147799987459737809668745651236849444956376716102529987189553405535443142659717027458404771775885278269802766524027502882775173690212849969522859261457741326952799533906753715850217792542536771128112598322940339457339302166666823448665016307375504813388258669790800586533321496165378327905626233409479817776151656291948320053757179352294439427312327688648522184761893903528803514982381247673928487808058496286864578615037929473224561163264919166920079415800569822200832255000477807916832238513773206604216814640612013048204532520546155271407904061652441286438163716537996999475151803691105786209289660080497319723241064853736895095661768427129626370893168922356850750175498787786080883062553463619374460253554130246554510495680396770925885070606303894755331574503766518308231450512753013755812234419672142544238398763649993569918876549834955036982202580980593244740270470384018401856154488616754612814004322609771029202655198535457338668937832513135642886424519648665288285550823625905181151814604305351296)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [101211872331,20771693319789193640304440762834136,5909940405039562193543322940854059704006935787263205383397,26947666773497544624622674565811385293131228275274094630654096073386695927,2535592584787088904005767175416,261155133526665655663467769,237277583079404843588110059891242179964,113021459837,102284041598,696981373615926288814909220071280999538052,309522350427347328489659781,3783299521305122741461758975366,3783298311640982981925327019399,6106183663081800767628159612308495052879391932175088164347,2047375331797450693488095628601432407678461,19797810808792585558114927636684287]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3175360474003111648591619535710187299669388219735426506869840575544125991135781423715163778025652437041618627327208006785832114868617971473635035382926201359460293993633002608431631393656978165798359231472826367045085935694477439419576756986308421903775095868936520921468655387906240618724457220346415414777346893865855301315190335771532425924936729149620658299552683692348278502257913436645673979903817511983250942290680293090780674183990084843102896716387411319684942391231997161030509641674512931275311396816593734165480638196812076125412548395853072107889836732394036957012861578683616827737877085468438172167956478156231142973167514777459173225363399874528951306449696468728546564099450124261697288233508024102066983059717667361390462082308975418515388908571157982419031517445247468484945931234434472306857995443405621666622915395107263927217346174507815463152724480030000586914325438690275908804843853678509900472084181980905082058518327133150936190933367434715457339084757966241602721527425465605356327503153726301149820508270329311219409655371491169256251484611127100201935096164431114958199239413980185585162727109938355341142266708214531733497778562899647611001022017367582344922566739503334368320820873916036767752585960913939947208544373627865540354109728085103155895602277896461168750922617561202122593464677572872002602650973043320672264382293536212392456449546217621921478548185074598027207969788645245345543464075564260663093532843138607949863399785704849995231954459896323403691458728963131067292964543323663496834074531381320107653338957191728159711869043371446837198069790563917846359340113308168544051502121542408268895340093400338923991688398125954231018291879530059036678646868665302551608933874133330372976449557464261883815099738343386137324696241819156412557367665588379525587201922089582469790494439901311254576279912058358922665083037643173431075491103366413592052072748701785685310259966261911777298584879185724705304480306462262332898295104355528747776262939304391073341363301369097412248530517405971255676316812946067495710921901981115914948935138903528660370125450344519554810901783481121674349146144252508167993643535009814170430623605785188768132035208920183222089970635755865255838815334551472631003126533431005437917236667599232813350522731612376381912407554190192533358132367339944693567958978892870369726054076441069293754233307563451094569715729301676659350792964827105110935301968256486200917720892968003610501128156149714705432883682823980806581053435732174385704593630116456927433093983753871693479378436603952302367782604620386147171474521224516582618669830583185008320622597534366445040774772739284479872703643922985680935062712854789495697794901511552768404313116605273683322861213000053193924040186009276864533150759285214016158670060608120954164)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2416724951801295813707712208384,111949291009,696978713942792046971073328147257774087803,2900663432448319101,233964330687431858985564340726730333825,77831965416836973099826149154964889730082245516930,301054408931359562184466051,1785945435263309837466267668918462792867469,3477194569871138446,298635670749404501880970895,233956541588431926896805751359567568532,302259202013680962824380053,308312096280054001072414360,2139403405146746744934171713179,3289488712828334049208834997239720298450714542915743618954102317850276,31732021037371931008679,36750112053307322605225,308312834257920928134241963,30506001942105612290022095569297068,301051014243997454774673069,28272909954656745228777516976565249643100051106674534506717006986044055221,110876401334,82955902647,113022508730,91545837243,309522645737434884141358780,3909566521305734845,3909566521306521278,94768897727,3477185772704636608,4558164037853519553,2505892906979944852955986403011,86177914564,115169992389,111948766921,101211348682,309521021829358088429117131,111946931916,20528264756611389824956225522441938,279293744178296237845061332,2505885650621626557101383458518,111947718360,115708042969,116243078874,4288379048182891887775764717275,3441099793833467613,543216461881054,268413411801764561581711071,268413411711560621195206368,305890702523649436389351137,413470488450011326327758564,3783299521305050677269577539301,538817878433510,2139417920077911419181570367209,2139414284149948771611616124650,309522645665377284733542123,538809288498924,3367343204000553657863777165038,4053725690921361135,4053699314453061361,1225163413347464398971616966073839002459900,2139419128709628192471013138175,3733769825604958437173826887424,3367337156567550485514051788546,2505891693922505007149987012356,3356868820584547154628046405893677500394949290154192264693567191654167,2466237717226872897385677889307,642530211840993306454961979872010243284766,152878096391655033524834200723002760992,4053699299420675873,924967223257282963825217566537584527335982922650492719,309521760167592162865585969,2828601454055202610,2079929089491877701312470163253,13738402495404286789200062148796603257789751096,26043881727981985266321210938629951,3060342529211794655077980970816,393664624467777,372358007887384040822153027,411048357058066173695500101,2047372673909416101696358834950747172675400,27585225974511820179247453560250185,9817835170175732827109433073606475,8609094984131907308454216425767499300405387090,115170385747,3981650504697388884,3723869932510838033847187840854,15744968640374217482894302666854972003862585185,84567301986,3060335275214119078536250466147,4053699299419365220,110873255781,2822616937747872391401367609191,43391765781041312338456198232527255566855439065396048174915450,305885389230775280165592956,3733781915305984538622387298173,5296942208059664631142525230886770244399592139269375762316,18554916981897254793004451798469615983517802381,309521760131528172884664206,2466271568035752169513573982096,85078462236196931347891602451451223957,4120019207563023184390914056086,33588541916203553834712629387075483,9655298583894582734454872869576606,547622561390495,85078462236202976420017857306657693600,85080733895791564201593695254730121121,30505942512520507606339600282034082,20203716492392019095966614821052327,4053730104537194408,388074043542374220093333417,2525703575124884535462131933098,36601799413621196595116,295009779743183624014012333,102285090734,85080734143383198393100473984323559347,116241768372,3377206820907361338047855206326,37340551996459176796088,4269795122701574074,308309292032646041167404988,393664624664509,2079920626715974224237244030912,20771713123204816301605542233120706,2139417920078073660926666219460,17526111601279579430322238547599302,85075865770822368599975559560033869767,4110115690790947402684741459913,268405146561409287078223818,327668424646604,85080409288095339661941498308821917647,111409930192,80425352865410923026498103261363052499,309522350427347328490184660,305885979526554850129715157,58492928645972421558100986090490568663,2535602258555117275268959969240,30505982130228542017157719531495387,3783299521305176830838654836700,455773889440793453876879325,3050424504443899282153278152670,658851136975565636971691910924628455464938,3525793482629349026009961340907,116242685932,2466237715898202841750119161838,113020542959,2505892906979944852955986403312,301051014117843888650166258,229719520333741153487626227,2178993308330280545306609065973,77050191862,2783002856490740222604595634167,766339125392377302149847161327666620370590492368838655]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3767527386665918885015263112544258089410659659147607444400182608147204773236883901868112344876623071454016188858888778366743280460444618020588627193771474826519089174305624878659713187904975157747027202073977612385253800356292848398981856804566482153446222870594547760614280200948744261848326701313805140283443286527797312463547882731558268868184328921030740592368851820243777149367240546858397352634392164327455741777069350356264749811564575157935700903122297217238743611289856174607442208678873768553048216456359739565535209282125223444528957962447493067242779897448759688381688853635039886519678456333376556007433204446024658648921924365664781594620022926761905517943811864530340390792151764761700089316295605755868434081252483879927408866697496320257266836628437453228687399313674471809839639323994937206535788493847802595903955607243305018532260993689627358884638940281518064393517356649827606542337600150938827236319326017582675494999375157905367042640162813401952752214573397328196292740797942631136819852470787068742861698476498557076825768348101471801853727605495980406778890514147597666138339746664661379674102243970505301505684313603932120671961974106557566006247424100427403851121123327242753331722004563838714212692667405595673714125847259125027342630311085577362272909843604090100588246499484496382757938093037097694612202813150219054229760436145915380028141996973051121610420661422018181090745623067183383604619791248816744414386525876181164639427277046068901177040551394089992268216987896532697700807650885935576643995856020423981675510453403891368965240217511807028490329788385686435413922782366104204984566899533309420831690671061273046497657204152641355534028857099230173403795962088937879438634567233835461657534707139834813412816077802005442100705667733580919148677916682079182882046446635962893684876263036109197701169804923570832110019263632373359290668379817940795279236720684593313190218954175424202147210642399185155147430561171220516707355080048932423050085361142139898655165954164797312016103869161816238736154738203021052031485732270547636091518035153102468735523163442912860968713439093060838717858742897826161503207462281768955082409580298530547553684207818239326172841241953629278434059448361074718649299663942217805730205434922884482635651556773139941865380425793720354269468205873965164347459406239989307814832731504449419597792889859206452768088577410843121515684654166766938253780681016809371929821223380586044083277291668356232359930435123184741898709719892790448376902948640011770775219054825167941860298904130067362967038274806395440204343652593324008611708213028510625551217643301675714036282375603966692445637673944587758205333207008457690109080847300551924840005792789352361336902538047707817084614177521494047661910498187389844112629693503613473519557800983075872362918208194122251788939060765228131285961541220718965697249656547320617704246624535956338197317734289172023623817022484996902175502076653615671971388579733353862690933704093850860495537701285621388937730815123167858175181611038133658162993876295267212713203239552459154334468778375110735529495761588055497596097683350138386101102252819303816810062569273654747066991758991073957162634890959907193972098859975533098200430847728983235933192843935632136769599610252181316)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [166173702545806718897714114393339371525,308313424553731295431008263,18256308063624137442074996703797266,2505891698054791874441326796819,115168157716,3763492480381408725488492257302,2535602259293131225977212674071,2466273990020489103136084238360,3733733552221550857218802982937,696978715159736631650144885105955707691034,295010370147111160102133787,2505891698350282099383929151516,35569466286038946717726,2188929472002876404135522213920,28558900526089675608296515823444001,28558890615315806407566541582213154,15254194488525728526929091183091748,2535573241236033216411201970213,2228558066273594718585722773542,2228558066273594791161811705897,4070614040667678711781740519468,37783417958417406107694,1203380024952541197647945583918601238224948,80426164181598483535150519161618833464,42185973751597887160077751101282834089289264968882945262231609,50021243560770665339327199755855700593182809529524606902870079,86177194048,20771544739177414800245473228103747,2466248598445738116050577989701,4630248034129551430,3855518929074495561,1176158104351267937225403544191090550906957,43392476921829632833875131566439075205292442763277118508507216,3367302095947641991225313730642,6106135773694638875504178894943258683233354568034064932956,370281917996879651430370842960261426566619325737771203353735995503,128285431239443295781565647435125497973,3723878398533872664338930376822,3723982367187467326339911819383,22717170371062338806881139238248568,4017683700299800697,3260977809439727743,78433863750121253229365445259921334400,80427868003075456252084547428352139393,2139420337929586730020476231810,309521760131561166825889924,2505891698054629703074910249097,115708174474,261158970269176840963727499,2060181287704392399250813886606,558584391508111,3763492480381354750471275683984,2535573240645719407059767664785,305894982168248144163709075,229723652836803212342010004,2228553230421985696149980946585,696981374102783336584288512231770889920667,2466248598445701970702373593244,2505848169197843091267099697310,538817876074655,4630261234711535776,3405119383649788065,14686049306118177408229581032956067,3050432971794649077610860650660,696978712888096815043700384670390925533349,3387150241382492785279350120614,4486062470865821863,551988664082601,3387186512698874105117072892074,305886717450398385488666796,30505942510100442195689713325318318,3405132584231772335,2505862676308110854167966261425,301054408372735060392059175,2047364698541441415170712255066095569477929,205376111140952779020607747143664017711,43391079190109909200628034233791588103977469923999000912109900,35274390528624593084749,195420465243364511543771608662612892722986689790786350757599346821404771393887,85080409565408419409273415886410096992,243022574271912132051640678,3723878398533872664343494795623,137391190420599654524171460926016194129685206802796,149555675637343867218898176021951422833,3723869935315049426208776003955,85080409565408419114035370538346455419,195420465243364511543771608656401376932633913151576746742338086361568693625280,10036511496777868567400359551052592476600803788,673538885071745976042430540937029080466568558887313886,4120019211105194383101298778594,3763604910925408868345191473635,2535592584787124932802786140644,4129922732009773215860739908070,3773395996563116707419159273959,276875892503038181134442985,16815404409903687393688016553646282997443994096,1660190813649222611550965164986322635495388312181882318284094323732546066345239035,250577408767154204468748246240940925439]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2755275465653187879273019910852076596364157136764272726577011144117153859710140086808561455591402675263173513454796288809207355829216611126972709293667011714160921246855923052593571238527309860744963308591574889943545413573175135879815148064153340473878880256331713535991178935203999404482385073935407072946463336543044968279563391204331368288332135060308710692162272238752990817103778574449438054990472156327462542268111237118340914578961377279853989425785056583438730375395274827584178941240247407822411335069241615506295140809951535033422865444651572567447243914490076520959701486963815559367628863097684383656624394317082008445556001530847291859094648219691505610097005889719652366563643559127383363001740090136923759713488199191161389936998054968595722764627381137611940182094751501388239785501197083609364906600237301227774326799088770211945295991590543698149137795478672534450222545231226946801095254802385107308332152465596983937226860502933221716955803061691762364316066630241083900583801263576668760649026096305179403938536432974228607032543561670738160938158629224525132036383915311160944728994743988362143531340362768261434838291814735084415740735309267556835732754125025630940950510939508031274532051105416718876536005581102271454639362080028781152483314637445827873329784807456934463352705103230056013346915907830583354909234625178866850166783229892061110804866994762742876871499359181998282320226439436985817882402160561666739963189680901039893972199295901886314795065014037710170247742119101386959797529673055228940158582403003068077679160076302925809056476059927127530623120816561940336796301619578884052866873549949965063663763961997973638130263467437219010081882937918435227944795644931764945885172192557991750920905638371611631312652767812016012629068211844149395668715352373548198470955783495422012440986482753028780927266627638301296577060538070023005194928613421619207536841974081757847121107814859063496978427718005658888315411776046390965898123233111651881381833551525679458072273368749810811604635651718696235358726025365546373746314696987309040232291716218689754061248783958255669486953714453114995568917498820639770190266392606087534561437520752260666038380289582495295090574189682460709831105437437330983268101649099517138678083067604679074563364084176251850950580988342452685147512055983097925010786477309791440695187220797286040974461606691805802625661146272715664124119383692659838971016510546267170036682692104417053179366605973764425968838851676900887362909169064471039266853273213476551675321035393527097721419328155691499700070131210648204923445740490606381997950575434361303917079974735833692836137277092879612035463446621089175866263770325348681805725798478720016711166204868290618601181497060436866766217088279301308100514450935359385242771800788389297842996949060791691208721925382494221548111499559838050966381927297578924692063184152437122438353732951506887895916311338860324787812068943066492615917999541239491773033479062292319224719007871146852802504339704106407218775481633472031641352281041176336109781413809033762611098138299687265002642468336547085629307278068844)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [355467755513681389027208949583482586013634065024974984619822850862,11062394778565036960462012813493161023825814326,19960169131705718057456368527975226,85080409585204574687299987454724547391,85080409585204574687299987454724547396,370281917432846443411709653352695685804585948926680481894853387126,45200429401053469054941723398939210143882850101267903709356938,272040188053505202720514959,203564636778422787799794986618735630112453329007830136925209757782418626094018,1667601504599173054454117612393215356790158816509538853146804239726252946566063102,27894738026043639964671]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 55522640985156358890203342923549462594196399163257676842762185675356108537555869523917639246421366510668810901746987133106519206050186243299795208584867603582727535577555517188902822824042144189373940193706143208492810507525383722681738996636666240833228843047653914084201540125492069829860618272355632440814809057118827487810795262135661755413305574285864026813787290436645727248356605532011132444093833464621610056715193564411948547006140414666746908990949136904835491618677305800613425206412742795723435662025890530517645619617447227630058942996931725028004766154737992708499031037182035198586260281122583455901568915559368258577036827599334802405217498284436162322052784388912496711618968575158341487245727463771754751665546740954183970063878059699117163448068391566593484114627376378639954267611641316051150926058497122747474803392603446562581793534392657558577853055905400525844590355167803401567829415262137633950091654190483640447091107298836533663368542076533310301869240870102403560428888205471485300369232904156039799476296434171731172014981382947034645771781299522993676326184254598013541276402457614004481286609241837501268094665585793956236751624599608913420439270967572991114424993260940722035077858486625427858995626168804822210034844293440661158610783401014964232494879437291714579652225313026309669895723179824271532413786338519400139447463972974000557834935801045332802619436548278469787992131184914973797724125176410888342439717718633319549644332121388400902908598110794070496757212558347175877140978830986326161828311826699007813073576906371107674081964391823240169920895235249638591195713710771093586051309950118217934670781647383274354263729925392037703998623811078270316216163590801787837075955243546188144709722469167445294809545958122043822904772454207109024946468751003850747429674461584490735358823148715575252313850009413097395689303930086673059655954723954944831732687315582196392910541729622432066910783191224101565178191419941226129507633504167660885800447881010860231749112891685566853392194784193600730005621786095321334519068720722211927863152121478542742224235246779798911113163744541549746960040575853989110156742571936351607115708550658430877119808875766391133611175874202870753881916034823380434493581799950468275369058527941242488909213199034768337799459401041878552123030770988378021983817593528663555001862976468577502485572253689849191869486391972054230851246954132042123385644364278266274844384287483859856223464827023327091594431838891265819095560331756592491706206947693184179369049481851461793274720487023890418511213100962386433665427546847734569828127870367128310345778964876745148760846254454197714852025264266609313305213798795329842379707374119987164128190387198963256094653000504310776017062070861)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [261158970233148043407828017,85080409377237906365162722457415197748,464033369695308,3405119387944756486,32470161110855148250376,3367343204000643734258934490378,355459720627228825827649880969380485086847219637060685151902803306,103776251315868329384338292603204359471398482748780,3367308140872104142332653872520,33945288105427861022117,3525793482629348993020049106342,1938453072505084509250413354152988680791463,3783299521305050677263940036008,2912005017204536481616814174106305458603817392542129993552329739249147,461828554846755164491032060,14006065884959771518198924507187058036291839487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1472008319950241768399348935353042318453062761965351497796789718336345164095913171347579256939073690741803590252449708093215510533471817635066857030147994709640914519723438992688696685585742645578405242949040036150928395550747971496543310588268634546384329631976906127556412353034475983532361059048111638438093788302471627127416622928750025513198917598276491228240412490443415794106361502249995299609623233343942475031132497430399290733178597593306842706111514064942921169580420041653572269148073626338758083582104602523141035915169253622575209390579760523733094728402528442428890248009293362178426576569752416957974313114159104244238843109969173982540898270994367354949045000064846644367828806997727254837410817654601151382329559152203536544483157316685903472169719056488916218241037263652731754881218587699407228569599829502901529886838118492546029372533419027883941546071209050338866968214521501747130030293106663839844917292363758338955192578071145052826393741080683619351364056942881792282981259364864838433309818911174843749327448714207110425830082812666801530988981355705954649507112006116476236527052264105861264576451818022408148172560296743463571817642227908947529820649945708467716159045243420319095954113576596420600619401954662888635635195012567133813767083246239619666188958928958960455209481135769524893593648374072687980755029728414017635843606069047445816230868054659404113860355964115034140748639211048384575476532308779296924074702222383709637459805263825995746270338239371761695314832275687884559041429606933729630348882109743107522014799865580261899069397259468614912874361754092908499845695422068567593439876529436439586368009063874030010068454326867331390376055779032510570493410645457863805001424621308523945151531983852619508047145622076877107825069406808199758743696902781640190915405178199222839211454983853087791044270777743288122081050494746843702317549460270281422784471226470551917825299194971921558054461582942531245393142204520361964196320565736288670584576268021649062738195910450691478490853303119435759467246531385652771488294771238734144665632474541733959275627294832329151368507718705917483250962147107065567863677170744349912427302313289601471136390434773654255895662048802649273069252121979565908226603101882315012064478344272375020223638700351298831995920646662124730290163663808508060830882229301906086932644321633026631167948617364352571606897164646222994785511327150028613552149735018279870603105616022584657172401739396287721510809674730997255832457256528843240705607093583846347244878491535823387050051166313108393301555376012584716254242886161694935591851157869717675951847253771811297437733072169834199393675563372968177067507165101267705668868119453750182379271123222042857642608082027767276366014926511821197909288007771466132041195422596085667995004888940589)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [23192024779324015594056168806965617531289595330313084171482414683605083662,85075865770822368599975559560033871375,305894982708768070848751120,3060342538067312797524101572113,253902021222753659859346966,253902021312825652406756887,3763492480380868238557358761497,17931789507548154728430298143434267,464033369761325,261150115777978264850507311,2911926032383183297129669382257306921151642245274753459050341692778225,227301668694507496554768135,2911991853168077911968476934352844999799777530655204924913422950377270,2911978689131619342320139694599384540995737668768279856274516161505128,3356868826008085659630987143568383320161359295488824123092035961104252,557755503581364761254014273431476648710150713579506423279463553872499350885840431775007835352291529107433,3356881996472934008271926284651716809088054415102663990108519087613936,15117993198467648938065351570755279788876186471113922891475286247719990041120086599679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 455528124265085025922397510137425461680036762493976796678710632405313811415320286096588809154006947934019547537450743783720687806832895518963052314389793931544422904427717269062310812856511856122739673442536090794757523858675177058900600327785785495263435964493482127468085275643351854491837351164023848081898654978591456145648190611416622724807694321772747052849007795427952642515907972723210169573443306849501464425694580895996801940123826947281449396781267843086429102136864719912108672282224918033455871163438594065991564630203007277880932185844359367018232472088931181761490234087299656445432278364126402774035060673085995412374542712343613161003156553174797815736425424739347588199816942737052374603472473508916540538775533035623081502691073644577534812736361074321385780403255341794897152561718005221686120820278723754693621888988704218273141604507454879032071449543833665106982273254889284137437999895881018956724940070824395891780665250708595374720116381867268874547687912595110748802961142896126892729546761568161408747070783440419573718794746401031576006069809808168814641001011314376138615162787191475379192332624813257199726946409846132120429483485148712817310210524739380935926020261720137760641728905957115986259576620644762942627190415439990320652770408867097080397894866379312519356729832286578465893963932120543430781428537708465051567720320613268724413344881268822935482622709486977392145396489934243618677539180837497083155485028222932802758051916056392877110779595628369967086901677307892944351413662474529358350429103901075651950867764062558875667312838681283175683083053844736666749108167179716963884711164464458525731096189300971493925348658394440144443236452409233558827733257137280715509501166417793606631034084145571152385416613023167383037834577192377811892084759773219809362675340618162713462367206940595399470044308879656321857351783645218315166156147546427497798266988695282001727594115630478258565629112029136988484606944623580798893296069961011196966122090732864507164088537066066996917050523687883770929665620246507344272530331094783140867953254453855253628342393017840154367114975927809613109946273428744815607097689362958595044494437005255582677193843436995363821265468033272292655572673138535052042185542699291486460860027822364949062283301427995961547218745546112168296898412636721156510763827650608640574893069403359267213851260041455469453511715146435550837315381670681035768631257282849092869553507011475841864223131953764002796399979694386657336075713985225971310113536300318181960059202464507389971836845901560816436349458429680274264114907979779011188173975027367826747297166648205562271186557232480756718878780205214553433323472423167191526164265631741207092959982173601181607073198778741225282307285381635506355335399861854489983373804729526628532004)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [43391079178125229908292898573929658208381254964210198034688090,412252559934666803587459169,3773395991840173693419876526309,305890112173789270858410239,253902021276796855387793664,2178967920740494672309856381185,3367337155829698736959615805866,25962742186043669686324902279260587,2228553227175755047148752349613,20528215254728656816774550814501298,261159413819881673613486516,213350911158652800849216742856032135613,115706931646,49820376134611626652459485568946848429350735622419329231006143,4630248007016655296,43391079190097851321307655279854244357993045461231597426747844,43391079079347082515748506589657097522731541893483931755522502,3377240671420984715371491240393,1845458155434537792112499374106221342165081507236815561911099163100459998227114459,1845465394097181301134604772144777680327093836775986818521740959851653737795430890,169108964485433926573470488793081083527402591508050506188126485660449473819812067696355839]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 930410278441305998224863336652472823367694154822652634046098101619936684645696390822773257766028249995621486075047361019497390290756146321107648743323606558866176673842734510588497531362924419499842128363668606804473421017406386665187114532167867629208635823656545282100031344113051804000785359169930516085852409602981343167585575199012278165135631112374951504965816947071443058230855910922702290727286156887408033128005807411521339517095914326477765503520778947852506201656081927737147635927536531814966101214449226714668325253269659795442361319772062773328487339033062764874680173122168612969212777311249283639746604425757913197047462742760328733082743423846541236118211672747218321130742769919391954003869575121354126012925341741908445584191392457349930857293133314252480745739700103587830351641353599557937767056709512680128829489429776666037282482727625856739526910812407080258075843813005589318604432580061107296862320449972054747646948707145976306802584845962066292865900257799176479808759361568072002650788383457554181343585276386158938194994657280811620813805391880671115914791922496297944180442234904184921302322605280379316781078027941262692331359516305117301288573923223988714236117485022390748085963057921306505626160821124397196830482036074707361080137727195345097691998602118425298604192096965386569495708789018618124547122341570462086183441684492962902134601243639577852656308969965191061055398232970443368546854788646681351996384456656825367139119822509153999916645000670112921824528600001594036703576559712065774444543395142822559630246095630511801208800454208859401452022430004495347993076186216933481642547665007025119289496993871445064352949376673154065787555850445214760355532055954070658094628120250813208715565281940775644810514487779330650479907179805169665326520037670631549732235032098714338075377312280211635357413467954207762845924142467076831117893512877376910489665298174257972788245690604983255945777687821921935350578235684136419338025093239882346366532065915692606025480180191347616375918239274748265325239066582501116046164226418676349269526221877752050720795319674452084111436474327205905536699243513852718744768158331875896138871388405607428548239255434280436138215034231939842052973432122425287525494849229967818785326669269345861767584007721189448432158697429061706190468659633728371623111108876706740654162709856127033711064318604923820815863884055590429104769593220167293479126794661111045861889675936868266128095801921053924296092074832180615543162718205036276898456352727080282852246682030292264408214025071400417339544530037514196957730601050517764027241889759673490229538005852484843658254105798887661705057669165225999360383138432289723667712344306799962974531863907483632537235282564858728006305821503321496479565256118729702000291917997688830611531496802562492895336897973374205697204982635566445895421)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [165506411458017094789034281427580103230,30992789678532008598214867193670207,29517763210385475906209,301050276302176912354683555,80427705743796209186721612236208450212,3179184782133857213492353772197,4630230441943575229,15745023091536398202709564798879574753651927749,2525669720921750189614031710918,3733767407458171298338079648455,1377625204962054981138424988636404317825744,8609116764865172951459555762766826943852718808,3981527350535793373,146892432085930503468685570847589280488,896403263792242295716260869748078694392760895087332674754296801633581507245023953584671894268,268414002115584923433708285,94768245502,696962762638974782829834699979537490389760,5709649634588562268607797672161985380414728965,4630261228268694278,646577463736341633137293258155243061821632707196791559,102823144200,168167706273830821572112055185643940622,80757600544266084901756893431337685036722810923798,745374613549556815955937731243241080635645791698955041,85080734143377154207030551772196121380,305894244658814945802496806,2535592586410618537690994748199,3733767402735228284338795326249,4238846938763663436497638009642,3377240671421092814961251068717,276875892503018377040210735,2069121502376488532259658396730630276262704,22717170368644487167638683527588658,3723878398533908695342758243123,308313424697861878548540212,309522645521213707139394358,2535607095586705494855033203528,93181479509729049178355099539344261344883146501019,309521317409670403855231900,2069142770024421090913625362110526580730781,275160580959274943605189786606227827615,3367456857047807555323187473318,85080734133502650473727616095751121833,27666474501114692461457323891502001,3369037809536084914,9817686608908242480069699531582391,20528274693987530789730627412208571,295011108088938316237155261,309518217924320462598319039,170161711527160271948743985524848077762,3909592909584804803,3733781910583041524623104551876,85080409446555291025315261403993484229,24989127030200700483504968248896455,152007544974743516958309778583180425947716474678222,32470161148255189773264,37783490024808610933714,4053593749522492371,4053593714894318548,4486128434318420950,3763492480381300687475947514840,30830500685096632955806379701873626,295011108088938300935810016,25475914766627096899847910121712609,208709485307637860243042913880676150246,16771385549389606205713556529441638531110546409,696981374021683408729886701797839614028782,9318321265368873911149021615724841558600435135439221468153,30992789678531565876357098164431866,2387020436816935488611519835132,162184314954920156539219688601526873087]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2779831159558745439441492265492670237857423695904575916075384845621981883565041294570236852746783594521301860994586928540985482697483511028009093449764400805477583286582160080039855548346158198671828126204405318468244663371239794091081335995595422796479001246691200603530330622127029200947746430628359245088452263090346447159600213109589552353412184099166247753286347378460621055665217476287569329532676273912271297581216438684736056052653049858340604395476649991103214882044584876819203558098538137631669480250011192648770997340876063320865749558874274557691415940801203791145530340063755757576286411167210891733291034269575854879518382457194355718051562727134779794845583730285331787820795596992606914482798013381020239751643177977670173587245728043590321215619905004269995332210276518954894790367190610863280369240494602123284694902749337419413595238557977428637589288900458149209324753967838171209948318395023063193152271172981557057394425982648199353371269350716260563483039917722527438552335693470611376023143623315124254551303263904970208530827057217761739592375313527737174905015727746196133436453128877772867151764407720000452832045788325011419240004064117506888851419760368149612597547969962859585581466081112425807077788937378960034463162547614089657138827301622806966019667121163881191272281070173268249990844120451605111755444456944676684586215790724534320449234684049980422638189127479639684782605657971261308178917654593042335465818487288884414249527106974553296648575928146820488904914772757832523679911221956032402368735510790792927663100283278123263436456985869204906667888891464195160651715822414141907008427766686580576062550481103127784080210894194877622520692952723478675779706348157058297473836588467685482382200957355535541333531862645230630933667877743512579902841621166544870008740289433763960983361324749582132762332797957765347802104033592765867413233055955545739425425876882212801863800733449824087278768334835939618778588170524326201584827495117754122491029547329483331723508022417695538875367856567510525627536926906816973853293684084146455379948725555803070602587450910597987760269179626238671314413317029269320328352947056699053853587311195020768298917614239438941783262562971665596588046699386820518213633769737455644215111871676520648079797225976619331492401735665687602023433678459153615526831664632642616287448697229450932411290602675326063201537702307868439526650877390052846631180831447612879919359157823901289051167263739118075047927827687914737331698346716018597934801180392271100143920098789761409022173056767248779665384766906718595988225003245994595347903497009038870779955425854336431800692806675374922754431818915121382326239720465698516585439054753793095706804060899302351383668528865646473529741462894322993640846769927852871295786202446733993030148173437997213469224021183110178197975209058297830410543093360756592064487630506236483262793031727467410634682775659178820252258828492512041181675574549225426634570465110464617126145382789238230876)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [257530865419563517665389577,291385068013400438760287242,680645826567217257420647813165535294663696,2535609509748473419240485956626,3367337155829698741366789123091,37635573774458804382741,162184477164676966329528653120705014807,281708053610262798514531366,251480184870609704674929706,37635663831053085715499,227318677565578017557153854616320650289,302259497341747723753040946,305893801954709855540522139,301058541002001273374518509,3179184777706134175467579649262,35274444571820121533679,37340191303813672119539,82955775220,58490900147502390790198005455852809462,23041728506161468258095874416717047,696975387951878086046353748768245974445379,51227354412163313617621936980522529837865708623957286080392580,8609127665863885164719243966796142371498765708,102822358413,128159419940173977735015824,3367308141019678125708655865237,114096778646,2436534410725430145578361466263,28558890615315806407443396011273624,105503632793,864220971412890,3729330174547209628,50825227534324406041766213584077002484013872057730614220467624,472846642589097,225993748123297664182642430146966597036,4269801720039976366,4558164054496521647,4486062439458418096,416360263961308282165188908591545968247452879497728583144604872136,2773168248785530329362929954249,22717170354137377332263135310556618,186110175648617515027247293419416595918,33588581533914097254983533853289939,1524614557614944906539621125509312399683029,272036794086558495714749913,3050406367162404153155515985370,1393964741804221002479084519859043618008541,696978715322035523773821349377396588555745,115706867170,3050424506805154581182138691043,12489468230074614684549103394635017948674797028,3387157494051966750919270116837,3152895787706756583,13738620298054461313885115237059477290586090988,28272963877840285102123590345037677577972383431452821275879807604828548596,4583607296089290575748384487223418056683648723501749869182713688894975]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3644836614486746712455142924400532435940310668286272656595541606914168155602066487357957730953633844915528497606731925492101379749105413774174614367162910993649614676487583119518173828589464550690641859517332747813579391851961937431728386915011360893430279179517556571384330920247375968847931357696183887750326925335608372434100464075804499912178862615588952236167814321229195114835045181638702242843363394379739216426205008806059617777755470900063029265312876775798315218537133810577352895033821384997480211003673806478709481525881013217029078055605265775652846935830498919528351747799452991082540388123373842748412872294050228055802710605451235763993889386252273402502869378179452941707884190537273079922711700765834273504434712901842273219603758104796506050249310235343182951237070930543062547031971585501148309831000074162203544480919903646143519680975186690538462952743742340725027910194759312268619130403257569568344043293594138180059409117337100525027207019935018856450991562329809804260814371091439223047318501106251265654715164865312515226252180140613729210218722943992367033722249250880753821226432105018299120831262807929648825392315784298478640600226133862606144347864281813095927499050183084256208495296573645247909530053387600039605964357785444915654369679365631874316948429604101482620718502505920392937652334752170744867528526780104170013395253521821563343104358410609974862965342422160689643884737440058289305786343547928715155042533656028123280610801434269969208429045748071915066359916751764598307834673474528529441829272471643585215563015074910531230351885497425457683653152990339493577674994864189408237517968283183396635903849653924312712015216603337715965250804862160744774660158687566694266925976532509513668336205762792768787320590206314200901498157299454634958576762553664535283100512480620199314270926822045917589444820741717154505561450288755117410862667239794244990302048809168911295738779911078703923984537893011772574952243387554388567505506913614997445002300978093480891328474138315519029173372167287673135912686591770789796029988350893087666753208616233587546700308510926221583358372650882059331318113100577333324668605863350907395460583449675553854020826331041650714638648080051204553225082838646524950394147613676520635242875129434967002789284087357126917499321846093160406226498981715982667588798604843496959617431938217337603025521886093809490094797941101037521181437014500279073667271721345656174744105056047928894835582993987486171305343929936171820317504397120529755967018533289664978553928161199860917602435554181864577801347105330781545617770572791964920019632058320215776474794423918487841721576098134578781485349276089182292272429797149841160854373054164875869933707731290845150038601633692705994377284981490711004546327576771912704952246778331364629062091496176141423708205217467792522152455117136689847048176478827151671220169798440259960228674047956932581865334022088779501450393451039727652684396753489615339384315051446255697246210562488633621044986239754824625340)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [302259497341747719458074228,58441194949686898077417,512428528086766,46773717415497865997893809079955547247503487938296,472846644162297,163513948826715592325604758328233832189,2535609513438380744113234325249,35274372424054317788930,35274372443847674572547,92450549724256845901901606130449207024954731278087,28558900526089675608296530587430664,4594223630059450122,4269832506096922379,4288379048182891878979671699212,3451289536271081566087060105187300033967183686709017904698376417881869,27747218134252147846927,3387150244924393752633693908753,265991427100954327112658707,308311653612226236653711124,19797890041791246993900453969014551,3723878398533908723930865872664,2228558057861086761056303722265,646562482853746592377357208139009556780842321325502234,45200355781395265015955451695699702470675424052608324206145321,117291216067204326626548261488711967976404065791806,3723995678507222218809292894020,2079954478262363281442927652677,3723877190198438995841274097478,261155133526670056931209040,3733781919438559667073520119633,49217995226991307795000313740183059760984459546107538622197647,85080409416835059856608916077070036880,2535609513438380717723344646033,41525139137112591295168047445915892181135445117912264190254010771138228129,25475914766627096899854507191480227,1334048453120084128394880946381124938411959,14875248547834467998313263097954804516367115706684910846628407026567334213472278360063]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 425592029200748835998216669989401768166095393501433036313924696569082847633445992178302263282580177400417367507491772512699189367360854607735364373337627078013507678626533440126284531997757632516400641287338548219270666949275030397724761799414097029306390580084076377625112475662773301755990186830990871871664467957357526530966729562574881475560780774493128957154942582283846882918656368627574189262131818638844249782394362512213410211349281038378772968581147113064750005567644576229548391002699411782451170365266449710895989255655203384023726318133769701863055461193441622363363489039690957784392457130140431284422123968361252390848082331750451249882483557864703232450605983587406764078387627302017646428870920767555565689257235481536906815618973499176499607698511281545257641526382406527718512379778120888703134622108525686933763430349649134391508020879875195232348074503759727458535753780281578378717782061745910661596704314947512697460375360665995759184039288621266497930997995313462034393645248037396080925252624815070353620314293394276877617651926844800119628279078092158828019090650349340754836833891431193632273190704908666920388215454735756233914898770253107630997596535565590892248947545542521559185869429818574901923517954213940581355595152670550576512184025123116189408309296953684403831816681579993554088680694912604811779516882235803989582695609766868334513815889241252732840463542667342184505936141170428945184943563952329826101797674721827831396559337604191734266326812081459665062745799966524197223142342199436133506305978393843011970582764983905287255300565402350145672877785423644276668572476428314637571966269751928770886515151694651852339293331351489010793992745549036468224993039661142960240662850065074908811782772082205431003890611050825186839557486239545298451857853639544301036635960636306072418953699599254318773949082710218511486767825374188566696477552779270431996630992787297693777709782627432163586005865774240800968526156258483590613329443482864751072331631341566624201190526465801972225775539393373706532344777234925841475604923107774142503915226362596632598916397245106280911760448721319489704039253805261547241752694839746899501923130687997233576070543582066394530121744408170325251061654060523821028309777005092713557488532100809683722669107181972625834409985728084127026162264331972306241110866463137763783840035852406333565245829780256695933567305564633205622904224329612192162079756603108273830113662968191414737056956081035160621887339296865020808230736523102039931965836536915838755828885710744705172365759099950434739816340329402860547339234652488813916582376113827392209540794356983106010259702616039348056990151736285264043306585637852330705758353155296391387477796663337932514564294221636125597757284358565816639763021287510496966182646081258419751228735711874447295616521864781453802259916130293468810167612360960054134405)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [696981374102783347463882910898697907351789,2228558065830872860816693539283,5397411969249352907061276239535308956682990048,1012763410524046875134710785729531489563106,49217995226991307081316553764277701206664876122659493473858023,1382992619900777871544081121612173040169453,20771713134087214785553044543648239,6253315212013788131555480124254583296136153002310026408447]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 262267222223278274479842967782773463653085641753905886289765959451256711092233822159630633761806036225595778503182327196459974873199992573380832812543277711334709773872269905998756673164161611971967073497586583577852577346276195191014970130199714186905622839659148672206945333796072820131338206209292579984501254962482036408080034707358846855451837527851967015174361148035120328928172683781806443875817401860563486706255405378200422681695636500396857434938045597505742653753091805637585107174969844971038785491811060122257981674123458017413660757810422549422400430182106194859873618680861932505170005206414508277557755003831213745431341151012616891329155968043553071184166987280166199534984353986102127159140858044091207292834532703310421159942834451422225793899806427446143017581461268938491646470707359174495358404416103880259322040468505118508702829779101551669485337804356107118829708288968277263913325888304444196572602285428784285959124343923259850774583184343427177500444828575781306745426912515041825927856418078705740336547063568840935257857513528498918954759618242454104004126508658352241384242442139493971253530554500764352438158871329737935400361285376760745673522673619599173853693989658854757680197503052855766272873486277824829226572297913132167489421216881665767643794120607577537451812304055405709883646295488620360852295508375668004680861993793191476363525806431543251015247858272700281300815958183907189367441528816467203508156323957725287320547310705797460890660934235680680220051722582222767820540898828919286112416226530360548323681068733582205763974837747590811145086908447796331754193476110099946596495682644663190267604695217820569212467834296380351052952808051749540968848955597338750593691308783285909130879772603488731908597941067640113466240915446472735052619851414902637551997935938124851497378567079654389116019977628656642816094333579702772976313961524748480255955423465952249029108172397421012517345772075592450386817594224231784089789522046581591198882943474291041420824321774506499577157260830794604415862399393322879911710768313693778234732497807053814080337166550059774142858581232906422617101347225054773927426707765338187490284226323243962371554652388515358745835326996575050485525644541772416526480602349930568828118567996494731995722600566996707952726432584482061359658006976984259873957444754982760602797227034768655698341316894712490510096320915120410858935704380210519393684703071657909585617345810412965432218003773630552652358125487448527230891591030351322946466798823395797124670732049914515522111833214177179116939290840154303184944517498469089614888748036349449219901210973471700768981472668026224241672606638565260828141473682605233693315465669926041292305621670753376399141850842808980)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3050428136091370625695794999830,85080409278156758284847949072724275736,85080409446555289696609179166680166937,2525689064472805861821340201499,1388512247267268692208607853587410241466915,2864621454982066724,237277583079410889398664550437978124935,2535609509748563508813944894093,105019397459156566454308576113694749326,1388501613280131897312077593726989168685713,49217995226977788191171242912284317121962250504727676097835922,3109892780929924521622406607789,49217995226961711316348679803694106324230879029137676744176566,30830530399284500837738250574934967,1002341569342558986787896486347840135187729409866925222477258853500192501420242488968021554129,2085215505058657504825452297549503406469109110231572731215786114166190398872454663031141495916411415881093217862686882997692959110138,30588369515715535923259774696698879]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 153798704366443984452370959574715729317109783246328015057918375005361510014567622579648843639889379909756942313517927805341016643532070398177893095577048774495451434159113490766758761920135926575742814622023220208026065866552035667083132100491666752234754717565336747659028444723337975092036018235517381884536748032431439560124208969399763684975787608899332863725245738667466658694200995801004905700832243729622756353297505116742923484451789178937852101230152396895669000692751694502392319600802520018582699679220319508654105513304168342671688387349610576737833119274852236693896699510665170055346297072711072732768009390643521327516403749256589556209669964443767805972046571062843623572988704615772644755652653572216204982676745187078427056346128943242148362834489839648833351390833933713669423756917617781134723607068925474400875182041814978397442154399968182195016276557444818721434692332559233674382616057585579934679618664516655109301690614256006096932450054684137875739075861851464237092209523139899766966237766965904842859421632022074732689794006562514875709091071636191871948324980802146084429506210917215770489593877115975311834560642229770311950571469686288063633932752184363511969867040813841468790853599905553341582793527648803522288020521255907503000541710322651280383070677545901521320317469738174939041469519646356964903338555185333313605969581021045570261026933319870310849352331751870362611294097397709197668670104347889615826188768575697739855107970143811958797538342167326152152584245511560539898595569310829132890415202860059380671507277594377658068657879265663561132396705105650683489418230625622867721624349106352887620438871563072573184650595500770212087367507709577829539556783388809567072785562319906427108584238456085994383008215722133877680249737715863426477782991555786373849468637077609331979558499416215773628948261924998459875341956244794372182302070712206471969039451810722786413049417528427987421958833491766849367326623035987580594075645975755734611959577745448408426459273350925664563568938997462375624398082810502776833367795988601950781942104523349996937601648390413045822912269773894277252159755959443243476550431718025354577495189385935955369972002234946132103953107946377530235529608229875883855522689907358937085815484511866891568276287175101254668519737845377150440261087558302511714776681349452942821130794422129806601489270065360288769975564873363545720611032616431060556419010316484580564433160812107494881530688507437654295292466469744368000408097385035879644252958223344451925880145048896758034544620964079390185392079646831099414663539739379937594855056001301439577211709898481350841480241901248728686164759388493010480818978401767834648588641783404626266976924892420980028174314261151679206255438952322804186191515558781061675618093551473689978127593842053195373976370310945720371620)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6008056057978724509563989743061476360120340743039484343354,85080409327713050205361769213288133693,2535609513438380735317409576056,631625222361430574600788342190643834664059,3837508939080611102,265995560126508718927525152,20690563683795981453724519863498077,10036386238300503480278954457618937983026509158,658844488645086475197946986103024988763495,20690563677750319049715484291544428,419654487050187740917034792785721322987160527390738665952766244316,2535607095586705459666366150110,20771713134086034446171294494176736,19473341764272217500552294321599969,278086736225526344729146850,1393966071762393449945506189550689575056867,2535609513881156660471224088039,170159439827955186681187511344155768298,126832786244733361346289609047153383911075794643224972172167807134730538709409906509133311]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 77385740341055947759199927899272274170244161379809582609285563828051966175848823788299915440662550559182753692017602439530677357158856946658585913641732179645444493211498548896266250384901601868368255569347617270923164509991868360825781584331152564232337770736238015343386451553569334096309999050592244835968278316151862947716928860311457517545709144935801921909301142069813480266656933200630924626209235122599106851766098965355073230991180531671263815681015678923675500697897274135660111386536893730601064720006841083692316993171662109280991491184726307299757073151651779848939135271571383729803889397226820147186109360874708802200756072000516508742428811520707443426073864926703436016699293321612544315183708842711116068773070794026344096810641935185355490107746630879420693847239674317693653884750651154833970776787525631231438514215502363531379713240095473447852538607800246580905188686932779247612967533542576351526209389026563140500070225678395677847333847966960460554326046297138679080691818665896942805605045548316185008106223850429580537621352924681985142701727361225468173848872043297587612987824230574405250818106894536727530490163770891790260842359646348608576176731064699145629995403203803760798130534461426136617002235174772408807118325283504122455243806640513357878376674388818612583345419042270628048809670553306038989179265581768368942891342974445099475714622255657776393809858137312184808845516234694306783142269978559822024414950313808262831349287855708080482738206778990869999458216142776459592986036338046969771392117240126817779784863486032202028239703689407919207253362109256037988057559332622111239342724248196526738793274655240888967899260101268464185590446947084061866791620171287340354059926824591950024466787101844193928420738186137786832833525895738632836315439748590977848900700850332416320650445436067088433542131584617286121338761568109632171440775332971763058561796274950359214369798307174280618754729913014779379477500272542187355534702689375722861812991751534805290217509181239451401046209973710284686806212157180728548971995982846549129870351059460194642984956652379876237691651293121588051019097953298859127087972352930533133924839744595335654726768135387901529307862394327431652222351534371741109814514559974357858781740139049111651868215188394784480920166372176266122080522406099685385393714357014851611038981371488603368526260445572450249538608388415593647813844539362886294507258824558757800669670453945967269460105739443413033957448056951075692252914247776682530296299706463846223963312581607976727778828357551843953398485767736138548774998516898985868265060925299771401621341896175301317169862171310600146280256837604594733265002394097984004511902084735102744415590815484008657311768005129222465593730255502947478526695371773346906855076616112505961817967110093365146053056045445595939468)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [419654487050187758090169843822835636342697963570146406414321890958,631625224633337783838457141342288332076688,2416730996873926539914798479015,3723878398533872664346716026536,309520579431803472500274865,419654487050187768686056714471881793319413000763198298919832827610,37635916076618324096734,37635916048028336600833,419654487050187767589930486473704604666649376225986034177883420567,419654487050187769416807533137333252421255417121339808747799099289,143573987109859426783292477270082631580,419654487589653147699540337132928704620952288939593905668620728229,6253339164199549846890240426525329149799934236361690331063,1165259756954558396971995494122420970338235,2505885650621626493338565359556,28162535903379134307145208159675862243379134107434756293272423941678741481,8544987157869528653132024619104343177448302392476957668762839080159599341661169897868240849025017,6253312220320025690953415785195616592244734342887402780671]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 56696901675922743241916346916404377297304284483457651122183648289042087777566760447724583137123021156829882901990798443247265969727066388307226056379296258732769795622851418191374464885122578155813762387758087914401523505770839623876735667627210369888720265413477964136630195301027728466290349310687117485375140523645769557033639118157396208199180928565065751803659762339009272942795231737860730393348862472962095740960754329189157926652220041102355015104536793181659641966127240951673252466106013791347172907443993725378486764903483413336726630901442720848866441711567692726738615954864842011299649333042349881105698225043414042989267476584820943886093469176176852562390632877386055082415743992226199058168193134109575158915925327611700832552464669543339584173734441337928540718000685428582130499666629281619837108904094405560026050674144435516452184857834320925375779740812551818735805788647220967275832575329284919626674363612900621156218925866809454941048242263525130439048794802190900305838326999784288009752223152811676498398778974755270480649876775658817379777377422532783892205416901983346579161413164269185286267526707330331656308269544961128411513731556654919414214150010683469678342184277786807112417104008964706805857246108936514251801379719576034992117692009162585805592980238981072447697178046775547255331142178463135115714266107729192119131753230565266632912088905133213457280194643626446880428561348169923546528237729638403426866841371067517698714948555242877821377611636288312247364247882291843677172781482071806003262894652236009151544713460633497497524362523765508734688967261956258371904652969163149904307309081326210870675343394753071051271374229103188390891915941455522475244637553275513070002930814921568954452858352341378138661492315893379600581432843176117631853632477875766179127183505055798639655904860022780722363180561727790674344212263298055340522951403048387904292599260845181324393034790964481941936223267348611297194407991390819947448692692680385903331005993421216236150155416280927929140579995577887759286568872445641120708211892496987385094388195601647455915702062190823704290473426612761796471329346337150825404823550273911354041663523211234551573979593670042077039277071434523685644146226444795555005247431493921466808986264076087059304750681871376641652460533932333165394062191038585915425360744780123765732029136497346597580823576262606115044780389816225361909234054119841711225313160468156395106039570750748459664602242963298855008266353003625022108941037231731492410331989374297700220169712190986115911559766706656165892156114069074723554428525196990142464216925800011113339257367278925994319144105922129890885446295764855719130928920845815326716669264043037332712083275073179616838131200961020622353920828841568760778474976168143884057327496141072845457168848760)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51227354376243620717411473728725747434955381178441942560061504,3260969004756777025,37635663806857926162499,37635807867068273145924,2228553225847157128276899805253,2594172349196974150,1897368296564417099015024824455505488856993336742524390814924659642109307325429852,261158970827684766871894111,25475914766627096899847910121715808,2228553225847193157073919129698,127330230972053134337127754794342815889947698037948439802707074752310368261930943492045022,261154690570570116933531872,33751167666805282563036248387107042,252570844993723508733944868938359683301,1388501613280131897320932553352704697350380,3367452008653097039534465267949,421294367250794282669137838688920636194596345311697214410597611790,2535592584787088904004961876239,230704401976342357765178820434689993922274918844368617328986954475030213736725,83086567334034467470276515978724129048,20771713135295107641551540827732252,33751167666805282563036248387107102,49017127980445708872144521994472148749010698487538508444023073,231612340889211071655464471760313795305883431882486414916201642261510193854799,14719695173834183784169249530232242006584408453,3733781910583041524623104555400,15543241085455704875175517808666280489850921069228469966288512612635912112593395169689,231612340889211071657009227265506611275108645685853926573289331287875171826139,275160580959274943604685319674408876509,137392573279148135108542838493700581355850187946474,28162158452605452162138869432716395926741749632483879688501344751126493682,5575845142792478583695871993945777246860622328,169494825839859850747184156176257071614,1393966071275486854350081772157376430356991]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 11414497055872064691838878350090536908005129462062152987659222772496758075968861896121203897197165899416096186836645154047771199956352286660030112645937446875258815908613657295696390765876016974662071174648110898750866859958211815603243045719119619263282584616597841107228461041128748436404766552521987700636383503571664457775846048923754803867710609041314646775058460340783129451249534022621885761450149767259444148814005132140775866625486929816210403455593831039262944626755264488409780293966788998648471576527146251224677939471874802515512454056005366830044500698456026855745112738941451878964559806603056450749363434902728550701711879799121852814292983681885748490475681328998728277776617831461403279563451278880025816227597292526090965354877659641049395982569778394283546479479991933654386406022413005023863327337301806509219211774372324809608603818033087338248274427731316370071201186997876100670259645410752673807996799668721039842111154280050281726535032952492112820898408418385203710160932054977609385063965111606566173931709161631102399928074706329519861336283146998490468845774944712337301809323077226606788316235015827769756069600942312245541391995253077819985030554528504301210053636996122912327762982991498619199477304897079253023228772184495550552799366631710077864965324984334285690616105617321396610724544689595539555191131018049905743515447778960038749813573442844485045800837677925437530063114791823716327808074007607967884241456711046871150173480878112066638521157770124249903420571566491502783997749106172909148615037166140970481851886420151355585921965822802579292461132571548111527946093101929028908721702972116313254415040443664111410415093095125964177346857319646970099740441871410602737499282180769395264969250183485163863900814430969844010251419030966681398191503362603766829249277133248135197247666370876250509788379652328319572352273245633664575885904311937779734251133432532276449479764534937851138638388488354044419511558275076438965109932789979531701257993166329952179393987864861931788465056454486815751117445100470112857935051966516857973451902734013934051055482133052874186465874599733348377503026522204821577271510055638430990798952199210033706799931245170482382377948783315394605954840790940273035793967082444940322681381307935820662769091414485771863034972559924911153459923017989575729306949819675137522556666575251626501411554262429584545660174649774575235797677937484676967656359669108291551316978782952896873867777857499459621251195786958103024513341826311036255192972710786182322867168459598482211874967064482113226717143161250900120451472311070701326574855154080228274986303120485869366918658938340401079289267748431920729786829492006736422981953997694182742290418220562927662050463423408120675463904716872142340756017547741460230214836575773411096329996527238256154961462085573270135782080214572613836)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28272990831202523395654980738030226377837937151190829883324138932339653310,146889511369394916912506330647872027331,20771713103860527412232169717480136,20771713129248412454085742837119690,167492545016856603025044700272310369067,2525686645587860659281306336046,1889930460990196547090904659640067560723464877399233429343852666472041271085415229,1897368296564417107248172090196268921229349151352152365308903471586591658425629576,1393966071437825365387176421834016080837523,631625224389681442113490226633792969161624,2466273990020489103136080018335,50021979260422045760392655871869888487434435897041883771845545,3377386961038708142478320352173,38483200973347375219317397757956714740722714642607125627413350340331447772573312514173797012984544000848748264382,308311358410295443220347854,27585225991437814779633172836826063,27585225991437814761618774327344080,170161873994446093104884662605880507349,15543241089980931613227239657483873324146460337584931719830170482506547505999441738742,631625224633337783838457141342288332241911,696981374102783336584288512231770889927673,1065649542428743980107319120129442245243501504602455039]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3461318680918992320872022147091103488060330064545074429339908754370371126944115751182320834028880650297440668182033492505413402302499631886748174302636860087945666194869623652816406665774562137490446704001426953059171669392558981398079253999093244548704194523687226446034392162135968673728627518683213598767313607538155139247647094764309518675332858516319645138335721331637550576262172884181305538219232757719974594278907082085477464069887193614753746302786902872003940658504266135252510772431695309374951619844066731343703539120135780820220091847453941202292139072036766290787631424669130932995199755322417761392284365393765741477705515135727034641411260494380975841313790790601024745780178674905699198124513735167041114815028591378639323411020345397707205746265376701099468380270173681180039901574135742705713514892262963640612723339184770357142415960717739485516393507606270242205154122926363544620120492696068637015077923116425646900313008854366990876125996226079153256283747359007743196571258223019031379480617436001463525531917170597298183881088803774421298928908517694412514229990782003471768396065287770399211938501112652732367907528943730909126286241759596794026904695828037982370464321278859587592430450600621503522781976298145900555034975002410132830020069564354311049364947668451399367555200401028282377827983278556999467912046818576960365458141661256426729438698111777564416543409571329075469681651818860491377068330394556417487362705518748106071867792765724466476970629395204533957040024524441090904539402395633551771473010383909467920252810376420655614775664435408208417467668655868260754950795136670008523469359308849653022989281558011640825623664177195439066279489004276255481618685380084592756544143601588067381225704752762575089707280751363727761198543701335357918975259592703348566931632361751884239963774657902773763557747079972334792379818486727159753748400501197734995243197272640444819245478393821645630161523199265156368665949527890122173477574640034650619080705541175371847550953546457797701211280612477638956320785037770017064884618348194542354221805050080069367668687659104935731979425304549300672952971336833241503067526396660840933834794140587807895170431435139338109094501907666554535707987846406014670055329681090289252143339485006296193877595639944128448100700791046308742405127776596438355939517465516386621610851864693818077473394446411734420951848651778369492925219003362065919578423969514752668646767170582193831986187483096409884265013803750700229157186484237430844770978927773985262602179536093104825152667252262843157196823163975033545143272210656834808653758863320511681187007794830446574645006376370983115369494651700723601001273322498154606772100760534688581310374850826501867342294888737692596748738487991600168266673076840759377473003240968888613005693949)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [231612340889211072662130382100747864160990057382372809194772933879208541076595,35569538438201992592500,97341202239998418536287124675427090169367768320240150841064875768423995891214238628644621920468647085,1897368297337668824164875452443814213314908116693700528408720622782741014376791320,5709671415985387214280922161650049456648633625,3333000207026240795,170161873934985070762307389257678896437,4100212171066924124447533022526,20771713134085296324112199046675791,231612340889211071657426305509071128621257746382630108414327565375638954491228,28162158444358846765544975272839153705953508415851150758786807032269159778,4594197233455873379,1043089252487309699212479437355176654769200232038886747843959312141230758617659664040217460083,20771713134087657903736380098133365,231612340889211072862997637633121648603735318925018134510048308102057645489571,309522645683371894986718629,3763492480381300654498920676774,3451292827280318844058086386468239317234156431661282869130491104738729,3451292827280318844058086386669711071847067108773494790202425623952814,6253255348171199155426061618891072164127484717834789600694,1524614555018073516660421154983380152696254,169494825839856218655982038594332966335,8511587902074858450557247648942113522995554193844890122607016617882300534507372542908441041485302,6253255348172804961527521224231398339366636022376210349561,24297086104027780845105165734706122649028134886498160782993252873726311935]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 401642619649351870747847349412417959426675006099907536282670470017163129842126180510383212764841254704848266694774623239618475793384241062786540142665769026300020765296701368139602773114597955754849716354628038099275439179469602583668518005215832821084322300002484890526848484044761581460782666381926627109486140382422404419403694848241770496028307297504259962633287947585863560571689151308097779507680723333959817633559754129273715394232468750893848746032114800664834929239855030390229819875078523947369104752418989337623429185736119419033434637117209583339605041425805085496811057725233324773501875114257446100978866677829782046078975252519614901434689087984505559176164342928204085575563405787771780678751041259362976566238914323898851130511505102719834328371873855470183250065097917892435420791880665208466861602262712848214679081517579720996117008408921629686904541215052558457312346641075254717584508099024245700027172778714758733015899229113759195122637837553105489034771264220341649820901231056656457788465590809798437744693258055229141287500437797109624099701663281186940115518598864595250727033683340550987879886271033512160553998501967316042123889789667716219737198371554944582745744463522806240813571244589000597649253887493012658586515523064920729767452638039256411072978520865990418235801689561415820675540836027496636397191254232212691393996897088669875602892141019559372671787639872719266817647607471457174964380149198514901935295010236706463803586889023103185710030894244979422522812919242443267282161149175082964273859734809492557053639674612638994881460488911118661096555963382481808197216261949642414545021152409229701930751211852919028639432240453633554976240443278664180838249121759456798153380019619722586246628505393392142326198079153748979997608194036744775894417530635073485766328312794074174574902631537176240880693935881471090812862036351323272257475202746388197254908795204985809763010179556403203192656688284020137275903144192133338051769947027718749289876308930895427049610656830662473850387363940161376653961872590768980557337057646659419275785996516065684965610144179689662907572668618733229422850943419051067010072954233852161357644992682678659945858208218523662917495643586433870908126772275160203747145734498528277468401377724008463179644381092122504496043391655988053842430268595657874624455220139370604833575960741905882917051310084728032560266453849177847532091289164741792356074347646850419710384030170240681125747744219713201870165052124315949733673640410754415011906703125883287854726221184108097256921501398979420328564943354311660395975179792497197610084911201216308511215196626470173567876759617517520358012450077080282380210534153718696019145602065886307997490579532333423316902763586459446573054591308634402936954856752755245201750509243606980745348536070482941121287216846983410276201566054061480874548)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28272990831202523395654954430510050914931804015503408564332018639760178801,11419370059213399892184681947863272733923819135,295011108016880720856891032,295010370147117771401084685,2535609512847940792173610352400,2535609511667114938090986913554,250569863037253999955964889059222503202,3773381483992360453135567306619,28272990831202523395654979276528589046935018947505997167041119276407111660,28272990831200713358802196560073695556732748626022382613883679597174407167]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 6870210126749384657030624269008090867894443372089381459463127010905556140880240592379516023988425716368336869702237270895637115418142847900528298057587568224503890351532968131787823737541193030602412700513417001674118113556557215610645521675617006727452839932284210966747286696427570499379139739927315954556993673358672671047159515921835034724847280693281285249729713144517342484249384928905807138688956715376794225894923880924746206306791441365926965869804204558760879081180523635528252199832548394450649679629906244462176691760434253515380733675420370396210291456781438968998845880793603136333684498271194501930785797316364076306466828386676443332777256473509501746378248362309399983054900928792199679212881317583655814950613510195985576908178592339445904242564165902405220008661061074417266255094381003451831259226144350205400108077689087376214495019210807566088005424576191736401813153319105767111449394922955222892592458679829270841396561583499752364800971835344103258122253814823487111549645577205792776898099390417707042577192173436998744257107475018463129919859860047970424732221247790568872997892361023101939983263655067868202851808034689256285624581303925525244056070150640823921335429481590667282942544661270495091509266754727459748975355086076269248427457620704807085232792648128802351211373617859841264048924023575601786509126996124600281955322838295616626911721910061237756567134967039023968792028139193487959412786795219348371455031422567595779957956383912514691858251219239861534793693104537337059500099298164124556744928359302660572807978052080014791023519166858134331637864435623973512315950518046432590295342466853008960668802480977076789016471953303372034154488225032057865560544230414485580852781976940770284848576926985424048922649372218559872800011404329722419361985656037069633173378415204046782788130800627689910842252210944405072613725836375948067554761389188941675195535492288032801043106101389777711192532324558749972659316735242538790983748120140123022643943744284024684331332547232027520421317077931660015955610667057524341441470295137767548748597111747135089091735839011075184578946217725319080325054062739160704973686317570479944533006603397901122092223893865652591014617703232330807316409491911831876561016728124962816264196633686380017941908922408836288618707918586191861727353843868842397369894339991103424722242925337289818125703914919423645496548321479624698587424429137052521244952350368901978246228040302957575603123460733183165260360950320832464833224835391443863411072545061512743488733509662439426899466639853424275138717759114683901940458216265571646322089912084775546920928635405716302345182090657524635943256120825817518279106108778667087865669528374911408670781200462024443315617631531686449724532746781654854949315337305209406717751124)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1361274370817997264504687130654354963316769,170161873717110042143558576968635269308,170161873717110042143486514976281903302,3405132584229159111,3333061792829817106,3451292826074526781696161429505608157053269656081194390894195937558879,37635699906023689306465,28272990799936128412753033696925501769876578644346839277740240777387622829,138857820750152151668982881653980938026911038063023,5123008644773319038633715940986537226929339349854317614956195656516029,851195968728356029918745833635527077170424323366224293939461650952775014278135672392615822499751865532907,4090336455013078189851198177773,3387244546008696476932430709230,33751167666805282563036246239625712,231612340902691044990658313501003304896053645153076048026497247285642153869822,2535592586410618537685625913855]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2907462780330906717041389263212495076289446841744166917650205623161408503029873086234454026660200667973444407739892514819139781388329207821147226314153280269020558634568110964937576195104212938389298834855701318574658882243080756115968708784956957431455032413301116567239007029577495029849735321015356090947815331668086142141837652521378276738962443203545783492120726930812693720959307088454864942054880592927966799808458424115304766043726460892190747701690184767217860892862559159344002261243135824449689866888326848375985362145071976326429625228045784146889844581461423654620800297189338107110373892960597548548781301375040008852557757273297970737943930728397309980308012377176097797834935785408454394988671851418915991005769807050824394538549715009180348604557284334546905812160219043217579341589928071871936907037023172735170088205193325270219024769446851879499547484795083065931934663617313697475675325206279342703610539226067847108266518165774057464891650258598900900989999469153786381915648266382719295400948123051248645996563943637701053231576714613215318389106389932871410211167638158426663847224355082447585675438680383488824111251125793877608322961243989794105392835129326885972336445328890606003906358603451567293652101039767483822842164120462454587815236710016423344494375665435528462330503015942087824461985949770926343243231957873084368303778237383137456906157626024560326682419646037083936050458715283783601640484918521279284776985449110432330966544701664423152909237943015408093019656988747516409738194060395617671791642538562300142105402784537863734519107076454123231369815548384746966838057190405592213585247609992407282558799431443865228139328098211745999823788865352776458101476057019255513671016217224758552194979559583266413854965075931414708990896772784531295004517636795453361890385303913572456387247005047660291958025491135730270289319749356529779925673377908220839982194873497787792070054901521438347740275621050314770045096778835767408699957347675544432621552563286702310081075069649398433890543671912375567313425062623187324707820197288891172779341360949209741991851064086134890227053500137341425331701316567919166556372943126294752469915490382523545920893450001693830751016370501058630454137549458325215679833349184740823975123552449293908220296192229021396197208653517089782629079136966629077563995149379864608412226102532286754927239104902873834048724424203830525602938917975703913425000646781793418906535682581635288632191266769027238097990048498371565975605410002551838403280496581356412609618701507459817808402950959978018801223188471008572959046620833047556430559261862385466533916405300007990147828033820990858326787131139841171081698235736528820231210981572738078040697344852476518403072883465801143038246680942940012986547734085654314401931261)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3451292822257828175383427229506644367198521799607808421794018348155519,22717160465124173262914251029004931,28883300214535773545686455465165444,3367337157157936372267916509863,28272990832848027952940248454923228657636659046137072349504379414456484607,28272990799936128633453333438574811881393491153959353338227324229234639682,3451292827280245308233080933817240961564801625238588279678999974429536,309521760077484973330580322,3451292827280318882990665670778970085751980296956015255544657586701179,38483200973347375286083296876681855440801940865103112406025968199466731126518355119229022080510083621411076096994,1043089252244579840110870268582316369779049346529371164756505691309187420530778750088361198591]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2338251707660835968272523853344311063539595073564464301884310379207959248610702392660856040981881775872899170247891365059897499965364617377272888864821190138163584222511927948192572368950975471338501451799521499300079020450881581978483763063488122709260737369925942213715026324729359405480126214704090422048775339966140071020111544023490025130047175428878522561714927710044271890090281686443904269201516794313514780271115194243220382588956604558180792866324906637589607414939270361404157075787051023856294573449957570644502555791699441494870963568548568296502226802992478622036405594158079178542799344535371805615908614737850729164432825187259451604861248829959726926029899452254294018892784106884033567896322350559240680747137305695072318256840220045084324258222577505688036505407132557334338254370944526682523145580749896004325018595293994524064194366052479077663213976521802185917014879855793786424324885678951403443032761810926195844233183032857213674712495126290416379349188470559883764653830575254907801210012052127015660672815315000446965651898100389242277692081729053555064124154187110321919938272423581568461918834283556794320573706721826782775596207750821554495010197105764387982134089280735364046727269160594738665362653849869671345079842029702250652929630332567271970746384416116472201499300024941438476289681241147794071543030536634545200760672453121194093267424040519931198694917505622557831062225115564019418036248214387211031738906887923591217505514987710432310067322011830149053501855969193805744939239429642887412504115041295507165819062125326313582850044913115486559449309798076062525955565453857075835817721802906435780068014171112790822797662221054127834331080398031186405165171818351788119994450628190089543302706740529323474996852616253696706872691621325358781342290363162326124642883267516224747444468046846269236597062094667049912982148363595625596439380102561990796696286415612874554499413586715100679726908986259360491213849030983623341576624211800099304064383818448189594895739362768998521233568613424978337181624007933960338377703446075244168001407761641640512433767017463680782491768144563815356415783555746443471467182671661495006305029331855308465423032449449523484587322664786330910554434514255107451224005363749130209968668317439786597125175291306459688733413236418078561158130172250729993211783940114633432488071170618470391793763679296520847270364069000907331117231335092614683512381007158135352661942701242379297968902843885418687822281344630160050620374341709685770272969612602372046997280676808815783507734772216733662782605664112539983007706542315684723548235139852941849122657721646068077254933566181760728935456156993581525205993411670668579176714920470051941097424876802781645184635395213878417047999195346132858151192350406740477)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [421300393342020040937282206475865147318731199895863344137322808404,203565078921636998368712568297964230365905136944249316381729115124574301111388,2525669720331399946787579741280,45200429436972793189730066805189051892342480992592013554009186,696981374021653712680776631060793294472291,3621195402294609001,327668424524907,261151591571659518334747756,3050424501049752422387882280050,299847991454552811915330675,265987294813891301225677940,85080734133488141592878647091749602422,51226667791294145610095741183418043150818293666899120078898297,3405101791461590138,332092512814203,3437763482783197010497225288607429806045326957673717879073614527382657,272040188702045547884987522,10385792154261403776670171677901956,51226667791294145610095741183418043150818293666899120078898310,3723878398533872701730648802440,208709485307637860243042913879870850215,33208084960996975363254,230706168944738427943082436368205866362927203333855676977151983331076768974037,35569466310229545764054,20771713130459698934467073844200665,28162158450959949860678041964064282099419948087018176585082178613142799845,6277865076971010457507698964560776615887177862601449162214,315254382410355435907747141786134410203901651387288972928688765188923728679583971630458265721012750571786966217541119]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1431630049563442649906968660878533312270034337682863950099969858471831691183922860715825970332471260852107084396882385160820155577694435320931075787220871959856375285823541234945600480843326236052376290015893916326743511656069957888031481701998942824867794454269766273469964351380558160385008614951634871535859098032089783054015579488366843909539598796820742776319926034533781463899437583323167714995825469833647981842789689317070387849276282639644980853277449678301190491176050467061023069714205489927703280705845908585626092047172051483319917352652272675752544273633713593577713218176975191426460153388207382136619250826660617990077296569998822487564086995921720882820095746874894238641495800951932569438304254267165655795401860072271064233187308017773870004094620362476434985395690243974332409911402472838584767548510442845319100595597135688983459120138925084401309790789672327949209223496077400321781483621705455659220883228621258391176326261672959069730107140316113770356845068216949620908257215381612897455966556338638562403166463066999803484440116284818019649707215447992934652508478189001249157730658662661676545996687116094893013736677326890701435005752605122981573753442723348028521346843444361544421197867555472280232296516518177121437624127348168356679012560699711764976241780879221737270266887167889107420085721821421954536883059695574381463314320068179222490345262864302111797389920368677694392184350585159957934499988700065451650946407407581712717173422391940198430063754970033918787787765071393661409055807237502424884309587361764222413158761072570624716377696663630515007460450447344319164239942366015402407068941253908213976540397698739689932701777443658395699928240451989725557961476809249173809070018929440995109342051226799964979919785649143670097253120868732379126255385211632454819980843906886654356745172030395519132162223828010330988862033954381367261014812271857441463758787147311689948129310969520522645233721679043611409216658988667411447292079656027076539115682504856961466663976405961635477845716701254635161096865658146574046556078735255427083540609770076312184444463087415176801728319964762393180560129264371839033454298734104932502114185316218238364215153352268534412584134398166010812771095424718913279601184277456747578811438959223643895460473503103965652624671050497852870237522678258632430485037720327642703123142643995102796176066905341345864622714733123438751259894975230148653500566299625030383682998684124940634135773129623447455647002035586653823023354037405580967362844480436319219652522130545485298038544278855879711660867962015802011928885996550889346107566320852848125613099947679468109084911477490079700241821062829145984768879567570737710013728730731735793628970594888827696360346681059532678040465832209372687596836897463026985223965477655116356925605916537272899110954525642802632192530849789)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [419648862546344500389192135640803303989326493771008280264056424084,3119749143249679667988829718165,1388480343036021127503721462058792428127899,30923261397104508964712211331576624754822378414466868724626592813722027702,30506893262560675186602127021328055,9679220397536312097135554548405518147987621560,464029343237817,464016995141306,36011575443127452583613,295006827147071980487460543,3909313615108523714,3909335605877950149,3909313611885725384,295010368921859365391845067,3909388382436476622,3909388382434510545,3909388385120896724,481642735683285,3909335605878343384,4017487970317321946,4017421996933465821,2720464469087766240,543190959212258,3909313615106950884,3909335605876377319,3549128999011895017,3693384937729836778,327677014591212,48599925358129130683956335864918850969718678439663,538792912635633,464029343172338,309521022117658833593452275,538793987557108,4197618765567117047,3332927621004281592,3333035391398332154,3909388381899212539,3909388382436083453,3909388378676414207,295010370038993982719674112,295010370147111172987045633,261158675986180504375543554,309521317409705596817262339,253900693057180352771147524,3404994012745975559,3404994012746499850,551988125058828,309521021829217316309452559,309521021829358071515531024,393660598142737,2792522055609632531,2792522055609698070,3404848873453012760,3404848875600496411,3404994012746762013,26861179837974454257440,26861179837989486642980,26861179837989486839591,340889142708008,3296967015183107882,2720464469087962924,2720363298985625391,297428516934245598341318448,2900529274313131827,2900384138241263414,2900529274313000761,2900659049165965114,4017487970315487037,2792522048093439808,3441091004450424641,4017551756753848130,2720464454055380805,3296967015181272903,2792359320372528970,3441027207811516235,4629977527156754254,4629977527157016400,4629977526083012435,4629977526082488150,4629977527156229977,4629977523935004507,4017487967631132509,543192569825118,543192570939231,551988661929825,543220756858722,222465965343991384744150883,261155133346521670568658788,261155133526670053709989733,27747218096864454395750,295005056800169633320159079,37783111678449780803432,309521317409705588227327849,20771604159083880686265386021046124,309517479982482315373725549,309521907705524752689809262,309521907705524744099874671,309517775202462693835425648,309517775202445088764479345,309517775130387494726551410,37783219778036588038003,309521907741557939702286196,20771663611648759644268030440982390,309521907741557948292220791,20771366387544971171058219896588153,3404994008987879292,4269898481625089917,4630186451814729598,3404994011135362944,3404994011135887234,228505427822304283288061831,3404835679313479562,3404848875601020812,265987294922175630145374093,265991427100947726281361294,265991427100947728428844943,251482546378114711788472208,262354761052225871796815765,30108635455098540705687,267204780931709796950394778,30108635455098540312476,552017923557277,552013628589982,552013628655519,552017923622816,552017921394593,285334240503034159461451682,4269929250501969827,4269929247278516133,4269929250499741607,4305958048057804713,4233759698275682218,4630221644776753067,4269863279804303277,4269685155697149871,4269924866682537904,4269788517574789041,4269775323435255730,3188794838594635701,2540322667446683574,2540322671741650872,2468265085219915706,3765255598414251965,3765220414042163135,1584734938414475596268090968002,2900529273775867844,2900529274312738759,3765255604856702922,2139341748600321390945778550734,3693261764239574992,2900384138241001427,24794892297952102762453,24794892297939217598423,24795396701117885106137,223678138114639618760296412,223678138114762767283832799,223678138114762767284750306,281713661005989281802799077,280502669871779273676965862,309520136601859309996361703,251482546053851139497543656,251482546378114710714730473,20284846138062690803795623184713706,280502669871783671723476971,2540322671742044140,3693261792426215405,3693261768534935535,3981522957050464240,3981536151189997553,2540126954376939508,30107626648766975100918,2900659046481545207,26861179736819384502266,27303361114260523239422,280502669871783687829604351]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 429258434999029082292585061828668526680674203411249777933758362808150448622404211520633107380171720495684682047472519817982972686910953882418468401654950511553026236945644273314463436323190347522132815862368732177823451081746374567655912403489448245542927723327166345946814979494116141143426166335698465133472327720145533763184463392538050591492661660383842840578223318874527864794478428368558226889968032341651280389955284812290363115212712626186864537417133192537817026543228961523403539744074944993229215576966088752597844284425262059416042711294279638392383983831160867717707625189591124994730018386144373637304437600259769071804097318474109992724199370161359491048240220690242687931899264231656670139261895642843237158448235683293320956494660827071668665539869126843919480089947995168025454566432473928326792186884417453056028561580698706252654384455958085428125360663847537219170779090334900912671532791293424008081992105367946971457248631112521103071852004013078046561763228658074169690763711996728580839314473599940449960704294394302166539825725027073578418872054499368639262859391498902558096979597838421291163451276187230402113889929672317782420800333044442980749314929657074671994797345583993907419890997279699458191680325850930770076076930042000558246557404461074687065531596359279590924041157216726531096709970790528301893501665411979059248014859672949620276479901318315111703106972892027177257748025566488197681039364147720145411619077125850233553374986771579518229217287176232887012286323351898804098433765129858063394685295778334930535008646933271662677247668066569969987186245928273750358134996851315039085341172907078846729606301115414000993006682854196493123918954456053348877664039254772481836106580069366646527505057826323803252449894154033030465986707300192705737179149876571980661262475951518409406026708328594259740110637170150968467101246945770562584343338473394728393094685696912432186152621214494185805781371205866067047097668184159677351488843890977658751380334775838328271251975627848934279654038084406981829751949256824944591054532701270470141250396470776054349469067750184541262454466738917324881490352146962631063195651789659974725680393988172427157654157255088136132103660458771437977322835959072327906023171258393534218455838188138333317615440592605489628478004918307641963607593012884721825579958635870088137638735945047446504229898772149601831126305590591592468525566670366539991952841285018067552243211822058556306289086005908499246318005050860244771077694681055673466766527537499689715270309449176274869811375152791966126414577304894347094744659096291035069117085538360963446363037712350313076743881779907800819048130689732439439770147723211949635063900580959325949963009923945878147292037398541643835866446503270909011099487673966976430068801337155124441277919728354764505587034923360351902686082150029041422689152232929565178376355536543096243761545484767398608698614640608105338803635281340007072088092771203246089211053453529111167172421065094305866177768605583860250312399090021512409510552090538723905248286491690529718578752311229806567709491865550771148305288178816201119550784211904686408387583331056248080749179053296313671685330729975707382542070095872160814992190369517794485591534132658062750603641267553784130499985922262016363566634059060738855017304944407055507442329556215381726870906522292561383116938650144909467918815071214689483339102654149200939928370000198938709)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [280502669691635288582146048,280501489100014571170842625,268413411711666180753934338,297427631382417280946882563,297428516934219210062252036,297428516826132819005360133,481642737190918,3981663689977645064,3981663682459224074,3981663689977251852,3981663679237998606,3981663689975416848,3945494130235164690,3945494157615646740,3945494157615581206,481642735618071,3945494137751357465,3945494157616564251,4017692487531317277,4017692479480088607,4017692479478253601,4017692487533152291,4017692476793899045,268409573888082166668019750,302259497161586142177216551,285332469507516692287604776,227304030166014491901708329,4143764709392566314,4215875087505737771,4143764709393025068,3134881389465749550,230931693140413786476234801,230931693140550127529609268,230931693140550127528691767,3711348761387059256,288967807336567059718850617,4215751927169665082,3711403721937438780,269622632606906276981491775,269622632606972250363512898,269622632606972247679158341,309520136673969689182357574,309520136673916904034289735,3711348761386600520,2576369085911156809,3152834207538497611,3729294959841921100,1709724839472539217797954163137189877008462,2416686261009979831313793173584,2416695927988831702742238644305,32173914188796843182164,32173914026069122271319,267204780931709796948559962,228505427822304281140054111,228496573277049315358853220,30506893262559937046592414670407782,262354761052225875018041451,262351219097215336421574768,538793986377841,3981454772028721267,3981632903649839221,4629973128036501624,3981454775249946745,3981454775251781756,538793985329277,262354760872077488655485058,538792911587460,538783247911045,4414013671847118982,4413934498418935943,327677015378057,327677014460555,327661982075021,464033908148366,3981632903651674256,3981393199377565842,3981632892912421012,3981659301863245973,4630186457182521494,3981641709677201559,4630186459330005144,3981632903652067482,3981632896133646492,4017696910007617693,4017696894975232158,4630186444297619615,3909584125302163616,3981659315284625569,3909309213839214756,32025871844267962452133,3909584115639273638,4197832093639919783,3909335605341079722,3909388385120831661,3909388385120438448,3909388381897640115,464035518761140,233961733657485314798940380381366470838,3981659314748147895,4629964329795471546,4629973125888493757,4629973128035977406,3909335605339506880,3909335602118281410,3909388385118865605,3765255604858538184,3765464512067815626,4017688098882209995,3765460118317058253,32173914188804359440592,4197792511221319889,4197726519855433939,4197862859297278165,4197832090420267222,4630212839019923671,4269924875272472792,4305962474826909913,4305953663701502170,4450068853925103835,543207871760604,543207871957213,4450033669553015006,4630243625345501407,194651372802360576362465508,194651372802360576362203369,310712679785004508343486702,28188912916191249418484,4630177654647834869,3909531339078781174,3332995813542217975,249909873458461736281574923807824300281,3333017807532869882,3333035391397415164,3333066177723910398,3405128181887944959,3909531336394426624,4630190850398177537,265991427100934532141828354,265991426992848141084936451,285334240503047353600985348,285334240394947768404560133,3333017803774773510,2900529273776130311,2900379739120748810,2900529272702126349,2900384137167259920,194651372802360575288461589,4017564950893381910,3441104198589958423,3296966987800660249,2468265085220178202,2468130931916425501,3333066177722992927,3693384924576106785,3693384937729444130,393660597946659,402469310056740,402469307435301,3405128185646041382,402469307631911,309520136673969680592423208,287759176700890805498825001,309519841453954130643536170,3765460118316271916,302267467199971058545215789,37783183744840985626926,3188911412866337071,2972668238117620016,3080825021809445169,3044796200899725618,3044796222643259699,4215745300034668853,2337513710559445538330243385655,4215751927169206584,3333066159469381946,3333035373143804219,3044734620731459901,3188920182920202559,3765464516362783041,3765464516363569475,3765446946993752388,4269872090124405061,4305953672291436870,4305962468384459079,4017666091199187273,4017666091201022283,4017630921591048524,4017666099254085966,4017666099254413648,4017666088514832722,4017666099252250964,4017630919443564885,4017630924275403094,4017630922664790359,3585298547746294104,3188933395314264410,3188933395313346908,3188924613448321373,3441152570391611743,3441152570390694241,3729418120178452835,4161763684406020453,4161781306925730150,35274102256442300451175,3441126189897173352,3441134978205567338,3441134959951038828,4233768524702370157,4305949251964782959,4305958076243528048,4305958061211142513,4305826106662472050,3729365358919305587,4305896488559987060,4305896475406649718,2139414284150363155545570822520,2079920626715704056644019046778,2079920626715704008259601811835,2436561007091750084027724614015,33945288105411482241409,309521021829217316309977476,2139411874859382312565744093574,2535586537648440792181857601929,2188929472002606168336065120651,227302258882196275537267086,279293744088092273029695888,2476175084216973736292715481490,222468621639056402794039701,253896560878381844193495448,253896560878381844193560987,295012731402221048802199966,309521022027578026697705888,297429992673582371053259171,19960169120815644304629995424500135,143569605772624238988365413941470874027,166828499292906827820227497280958908844,261150115507762287208286637,2139339328387931393361793927602,24352170440183073262004,17931472532025100451799034669975994,2060181287704068120257170524604,261158970233207414619785663,1328608592659095868902732495505557891369410,2139414284445511014554293717446,2139414284445529079530338077127,227305210361248067991783882,261156904197888751336835533,1203318877138182205433531314993798633638351,2535596211121753634608466643410,6007717790501047281018608881363783305960257369131402578388,295009779653006064391702998,43390417077195313426147397109906930045187322930694666924247513,6277724370165843471061116714369653680199899152738939455988,32470161141624292919798,295010370038774063212284409,19797810808792143845019493331159548,261158969818808070590876157,11419359162200343009272380895317661354404497919]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1586581118641898777761754920516601035912540020369132987730334705554937426595738384182236118177052339567365413648910813099493190273500132074031042392374357778133757801175875655307254798741464683242359555314262556325553547967200150007959300549212930946291891382633012635020957607663827148819780447066475681762810332516281440383259205314814378801334455798100773830552001259343466655016401041734844579068592475487091758673301543671793372976136945157961885983556867968192047164117267780262203841047604621365514768599534646568957091635967833588388481508632200702465399450639266734190192107839283512582783708085942714886072497738200814049250104566895755922839325104911555842354552443708887627885976745119494286932323180219251321164477433647611417770273209481960552157992026604947390370398503600496797401067972212403118474336937898527970190638645814358662722201641864099410558438597033596461789340508134881016858011880499553107481887413511449891037016357923385423437056488626060694408867711376799051570062621527813202471761634317530818114375637849005933405662475006571055965687820389761999570148815096479821821872024986324884561947303108246258539153308295274504584911046285257950044594620915687311688204995857389450094615180836657794502207285930342122559851585446589562185138546121877503896239042868651845581883098071524526404432687285326125802825345735157487275202277121719121326062664756069122000217337179548776342809484027647313324439315816667937343385197058786133910688908860069729812627631840197602155189808418559296441492145668809534392603580653111584254477289144205374976935441596214939342323788895640991526096331597388283773791381049348573041048269893180584294487580237373483542050850565896943283046185160393216624449129797526548532159683438329140300971052329028161849481787952469582925107225642944420139741470912651478578707744926162253976700278808425944764433072192235656190259735216330601709157434541381855555296813872763906070739758616054570757437902114580960379373576674195021353143139487119660611947892194954509894023851191767531311567939093504990579524591111672035276354287014807112479396272846823125619925423642560584212757224875249469052373171775674423068926879545362525525115367497188416759897719694772862295400152504856686539129691865296125132499471744174962643687429227907627679791773573298823401258782524748480746450906309474554931712832120785036011272609381863474487349512594027937227808009756985565440194368002624239980319747585686543335498879970414435672306527576959948070031949882362651560099009394948131922545484710890430746447528251523340079936798791440468241528325960544159548277106571842566995422214845464976974393959919727648904117524496839749167948431004810823581378358534490226328026769610568358413085695236311310753738082079643133960974385978371424154677196601631186164370581261905762842489607101868881414502507261281872254122084099729825032559265029922443818714394019045721951117375879591843119157766174676706956055025502854454464336207771737127650218876474870306284420986486064977721743588449956869727274674151491764340294805463459053889553112616643635841844727737268725441866844799214872766015512353399797458495254414644651161794413510420142247545387720001984995290135494297900429795313401573799137186640465427560906239818448573186800063464873742522873355123480746965829377395960373025974557875457140911973587949242997778539660643409195529208510805988753965472629304877031756938074317988648967816112549871510969251429149406528646046004422858055358852649865935400184679479834851865450621341433621286780099190529431890868956016239053053246421314473766510956543227253387715241992984669185885594552410263048641619627683924879311017843148050411199320315736330565611595896881963629134557249817185044484977457309946935419138302759050383988223692715947177896285826712574)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1393942805972002060325963785051956774324741,28041321078955369515529,287757109908769475543452172,2535603468218824695829374126605,4610297368436143417928471366444942990471732287317788412436,295010368723722972020099607,170161468177813165923924059079623658011,1393954106114065040293544507804626042178079,295010370146974803480037921,20771544684762912596447036462615078,3723985993964836054261940636200,2139382852079269301783479732780,8519587092394474111366897683093212052056918576,309517774391616823043770931,2079954477524385385892320922166,3451284598551642012118139818834838145009441433176142220984461616925240,34536322565486465272378,34536232504485276043836,297429992673586770173774399,286533720436622982919670337,261147459050506075830667843,3050356800613450082207563696709,1524572014448781902403053922931165847308870,4522067079435602503,34684058707055683258955,2179035627816958242905461049935,309520136169463166354868816,227316080436573298571631918611824429650,265991427100947724402313811,19960030464274294592935722260122201,2535567196014765604528758213213,2178953410826303723212551113313,4449939106989623906,309521021757291681923484259,2535603467923100116571523140198,35124870803259837336170,163513948826649093879038051512514005613,309521907543375366842174062,309517479982480116350470767,4269801719767419504,35273453658931121900146,309516888839801699788671605,51427314098055422390320621944294132577828644132455275183917688,43390073729345739577264831371395398408283442515483817314536059,281707020430324315832633982,261155133094205713235593857,5296681767733572977834989376929297118148331405904454273668,32322586938345965374087,43390417041273429834527680809353059862719831010215900377172799,77099207286081737588928190102886369853009363028800,332092513110849,25732689792307539703701160388784363839126391652802298904800302696180927330,10385831768338971542009828029909861,696981374021534866810227271243581487500142,85080734133488141592428278340436249462,285332469507463889959439238,3723878399419406515654096604058,3141197484412541467736958055271528788955858356054968128027378821024675,2297877871589615669211180845988,199944919295826933116353028438876658292553257758859492396508029568243628166067,3367337155829680722555200916405,696981374021505145368362236227499430136760,355470165798049352808471879057458246594464031412543186052156148665,41180533918489627948394633494426299829815413399023681072974779,28558900489821163078004112812985276,4090301387899555467252321831870,3723878398533656513551613578175,85080409416855611595542364773040049088,2254113484646101083546334440602290145610692,28558900489821163078004112812985285,309517479045548845933939655,3723878398829110705291095985096,3783299521305050677263940307913,137750454706969265175051622372359639618893795216333,309521022117588448206277582,12488896484581893238355989401732150437700094929,20771663611646397596335467165928402,215211524946524076824808404,4364990335613596728830167833987964686400248217827969649629,267203747914057069894880223,2979409827417419911230545136828851138333724626966261492242100995967996,68702732110632637889603087065015917365471760364026801259498495]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 86737658829743237431198090665746281217001848600835846714250756780620059145432860787789289157130280685148109117181067956311640073974107969608575020598121457801622267540053012205164403726550716209284765610045331550668996951686973026011256594423734013500228402910794625435971939091489790873637073320563426309084504040258583860567718638342404478961052277434282477490528302121731822236955445137289910479646913259288752660816207855443398310225169940481078478598751870572186042812484971184396007813929796043662293657881825988547128718088582512898114585440420419196452336967721398615538037077586321080478522248523095591627070230020871310458436789847311666099343282550060370095680320780228313169265273298724055387350189790721047288809219992906910880034182252010810518559307894693001711742839874015478758110695072472530277671377327899367443106413145129541370452696036895655900529513011650702550855567736035615903940887922583860206642708670469550297496959971068483558138793668879311511175958371750456846414192349039991277440516110051309547114935184259074810978233642164989059539467204648410495336804104239673546760233290679027120698802760627011092722120963029801238476485152990221772557850827044533038028644651721801672434113369431169927003750958552330762465731609242653651828166477592919416078998221582988930849731118897143329298647073997471832666927336074577607249092635169454427397882172278646470654662354470482657490752914653557402691727797147638084308811676567002480216198503814064992466722913229459183383614246314698269471933286001925660681717253803329349251026127288072450267727230136807595553831956522642433213523679927280229957725435835923916059801749825727345890245425580811846769655297783966368042090319802140525965619714657825720917455617410356792114756078172909149642489416290177370378089073806840643109235159411449754730455708479537326041007826428524980720787465543344529296098408216981140170930657559019282795018874271609474494405257345879173568490307722318014651125450545420129442526379283321335542822943298010573524558346823270069632935078043114097564320019623181533279083418798786510694959198833214070208780568319406242207861972868159231079003991265629597891984696442830306558200836289927989114923261170274890776949481665296891356387935592591130257216112986044808642763180787178174346445580329226048582137104924092317690911517109706855480564782532919423344473134513126745187422978524054114307814168242620526036060769765552942732232804499990242049973403581447989780055559901649232334564717393307992634846481566341085890508532798380378315860288251496605339557356895447742390330616925479007367749064497582180947109191696009642150962233110048941383560406344047872652333781453160913472685362762850433370213802002099026019189634653611709110468444240549220516091287791943359058941828573963715421264010412531441941326470270822613864614520389811447867107325287878414162300050726823854651038781917805692813547092173915960126142346977732714676532492095760460072003859920452831898323918386106353964227661586052086595358901706731337)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [696981373615767788967665741560503438691416,1941288267277360361779336334692,1328609252161371889694249463030917960191392,178940502614072778361294242,227304325025605710206946724,210649694490590273485556995060210280424138732827803770727214534082,1793047103060008136607149913367857535192457991666971534375354076941786,41522631664591106735758875456029021083442305547183953458966262852291579358,1852840800558825314416283973994717028104646847721032818120094720810908172780228084,1637960541104376650563504249556522404377153137155728607542053651993576321287900662,388376843034974637248675001937772522069302915776695824386058112511]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 33614801070234923365727899452749655971903923320985526714682060293676649339711394966735654446952935572966778163294306131740117146503763274411250907962054470897355059354682575993226872099853158168892194662420659223240634959885835887792881549976861248873374478732935884223882075139272591493085697320562807151401795370378471865431121916959251495411169782986355840849140287011461701201682222393170373744155831486100053861788570896329572578353970065220165513401798711917712127572395869243148571651891026798230877540530549676916396235609280614748581697543478021667654910342121641507450127216276564255334013843745005627710619130886380920945111508094505572439242513826243160821333030713917436453673514227083556376257263820333242315968295911390086493239604212954114328087294775729560851561341284950334264648225678632745358341218794465460234002913935043450214135511157759223067331860298013135747842623378166288341128119766865524573254341680627180422293440693873186088544224542008295866421443167656367845750425311830808795026936581468979387099335432557468285813621056009766697828541300249983040634637338282126034151243894867018095016504696215945250944890390462491698779414171534715867824890429050614232455359785806255176942913835624186812706527226816132397403426443949140097930248669089269302296596204678762300888788734217871075083857245795035052918734412526573780384494415778533484301287685491224398639445606093384482666582511845154895918453250722239633967740452268284777855913660308450281781921961337503006941334114486066777838869706905773584209569935322657978429580088513314248380709107256488021305021878879316218287760429219422256117263094866626886432967323364641178618515724289991402409595578238762293428105428992843954623234065271000475549432334059581019754153679852030251983601037642706012005460726943514203968706300327747559138733473630740216845279383654044428396890382093488683631117655886640681479342734699238839209629996129516209443723607404927542564569030989782360022704064137507462086922969929881767831674069430120655611683771681919692323990630626897164194461391551843072922236175598244551182565918411620945154529910380449779319310992557299986807928413177326161851531408200233702780867711819117631820777727476108923182499182177403986338012883780975617767383776629165324456073667821065041441510941510029547941754370607865883403732178630139779046505675080449376924029617919543021964083940318368296281654792018446431710177051138676640663494455677163367443888198544861678559934896671792587071915630318453667595075436441903884299009451418377767086395901159274975180126997759077445606632528045919829421300924456130903330880625731238723413363851012582266081907273059304206202076034304783250976771495823830609787890356301286435337482716848927991184905477175003675770842571400209265141645136057449317612462613)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1793047103060008136607149913367855541025906145344552500098181689167408,1887406916395035375888484466172424248383636150823444503782044325039840,215211524946524076824612578,62868275123024976572206822,17007628640789216087663850060034553144107795757311823963338925732174155522,3763492480381300654490599149315,4305947072536497985,148375621963952164602538048256644697016689506846145454626572367057518516948820,139326493825345258190632679218794761266197440559395714413921198684727536963528,2750158121241073062176616158389250218398917257807563243656836383428560,2831084039182522455194362991921686900790663351429953772007878139754718449719758803,1141362637417336212988095909681141441964558767574583702734711291152687053689769940,994190938820764759843600997028128385474375213925347994795636438652401723929891318627792343011,16173581389002789405404770924049283105405825550532960824621871693475539420096777900807016211992945420863644788976558130860052613679042558,288965445720975662890110975]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 34818814255099527558786051877648033243841542575653775027022479707160218105048830603502790600217106293824653022990517808630366596664042047271402083155217592839074620419423879237281339986394716720927829521373143307056531990248165980259268586358218342607464972485079822316476499681015312553803856394037407913772474806122590880127529718343540434300052730208796284518377383831497735378502106946211684662446150664845559299616668035331825492652373472633994451521423423510153941258441213199615746454537787010914499371196717213254821086235143064010048532193594596999428465273259908730017580933355549724723285374623437347044907543262765140083759888264290009273712482368443419865815378370332110663695568001996454426318447071800130852490438147502877992556358258403358393985735190942568510807777169115006937568448266757002248621829193731337389569103467907367437987276711742677608102278692131898007004409904367498025317356517521382249799166390124328001044290791802557642164597434205863187768726057836836085767620588172593075898205059893624619832040065448487836520859336104138449153957934479267720386013166381717551661304196919343445341900479561574709096263623880164849796647642550071060981176780939888577372934830881788351655842375673744632346549278547002651299801296055830562949981758583634536484202325707830021776431845444758504444834550542953238662086638641942213985944915047778752012951006627114576778332747072381787051525231658073885965613842377226547280143083715729772252174475827005925709221763532177328590857307152439415910841169118518190602362036759161534190029683177653429755463838620026602975660767525910194021211384870614421132182978927005949167518674673252952657541412261667354652171136306131134086858786386076848984487640385117999840121062562636080250782657207561584473055244517545014751566020371300145231546954252708108395847768050344762344724695291163627374566084747901816156362784066241608452326803305064670009393904736868354115743782281597183061268981355680205166477975785329834490483716470981651256693578189989015922917729761971686898566341088026755341524393272184521175823748965648353950132524731135592984969128125404875654974932933921814483766572854730823800148939308562546716082427889337268573079067638229001252481637400552758553007070728981784310719110571644075200280262993691821924537673615702344850809620381524413644852254890442900813969159383746295951215491351898258768985875549288431304317203507534121594650314687015995230795484732117847962425938786415835470064293627969683141802758734735739769474222683223179567366492838904602156035941867040030828915729904891004999942705329828827278546508824628156892549422660123338134847021088307572973495378176689193792757364182670115795537728454755529611380145038453559667641553283147172554762552815145916097708624940855817730812522651558374213292596)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [295000774993570393043652778,20771663611646398244932978344480939,25111153475888397574025682760364398251054803331882282985640212,19797493790952847463940204717822313,253434219051730345505930379013423140682869585038522741182402318819,15254204377536866687000707178320373,4587543790127045153058880654277431321360881783492203549877540010687410429488059131083176154983250173232599551]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 8051288313395606587324028082282994576129737710988743369741293935265395888495827603429923468450284797372938514722998304422883211535228139388624494828032064834946705291579180647361723405362467703277145188727035512567206935285547815751574272952083433202315551912493232973356535270075719105476643334134456553422805371355458350759528569045211212805559270529745196737474240645028363851444272792936334541533212530606065444168214779500280905007793732525563611321821784575553511015833528063267788474319530760125047206343623001351030114804979296832078182038760691190344377334131463799126918909312155844813383066488484876229885429425735725144638879113599492287489186321386320443640347465243444067860559094170282309701418598339809398349393365067066399959471742664986154885290560118959428138500132423376489676880594391062252177040943069243313528529314011187807340679786064390608209830106812448643091534823720441247432810493617247026310552044789069605294154060235141213497998947952237542188986213169391854831706236689562540694060766774461140620970221068740414776388448572806385001625668681504468574091812219399974904918097399837002386895762324312560471425268877010009571832951869185460371545649984143115410409943877089141407017132178804039605649659626732194013507606716463486007514792670332993169041758901134192120555331795716075200324174641531924703476990456670834827852906000364020766494103274124874504768794634245986683713117758437863244663268717325720480753866645399579960492773768082105353838494270760159898507776675503271943169887814499681561310903623500403670885125392798495969017743145682909952885768008669791740911420802335065190688814151103382181713263569812116723669660446765870034379440686182432590646382561575398398784478037249920818086947022575298096030080819456561666427496488869175642164598122990027233139108116317525804901038269713228557575416968871894005143106453570610756696522677530723943429609946009207695793732052899888822237873228422681874238973436601389073787677701071605884554158659270848815474185446277946317211651133919313319931538803219901481701511192284380787673044650048959642277201966496884164977033629980012789315202001711549296691434160170679348163287263421754184467790411162031414446917860316398704691468484838141379094548684118175420877032589577807135751574818428835827342059185490050729320247764670213744997480320140482212323304027265862078968700153739374344274469233139887336406104284252423892692673663831076285099858214612653993842003512188818221230503052565626461710395856928948623763846861116329031153002398610321910280933389601970472787929448080038696190877292096165465783444392737051949550979139587178456644126900589254567532839212666930844211734202941093209060261650993937920737905885418703304351092896433547675933600176762463795823326052640576507028944)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [85080896402660028639841881043818795544,20771663611648758941677901268865561,1366659066207492733503746379583384257024560,114633658951,297427631382437072156185196,2079918205322091903617055216326,2746534341674518682525067533732586645381554026144934056775,143571390723706983691033610798794298189,24406246798073347937229494841745473656986098130325375106472152802877952979,20365975771641299059039754670265313,170160980676984584779034500592588051429,2535598632218290407782499505127,297427631166138928536867816,127328166693643626697851435032356375434631804327271003039268685107851235690717153092621311]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1297787859086417096588053530548202206596328816801872070061430204593593792047589147133746917529972407119828902342735974160916537736031556573844528815680055134697948333872452470088955070609595192745637993258672083465894131173072127415970212297840412250095226194715222548991284721320953322368683092311764107836312528377910798057519059499575189569742447715176137228708915928640672643205553555586469938494967092629376755233456988066102358531146899586025149123361759493061345569170692858424798881744703843277959912363029412166278091301073687725108364730387203576366909013085850404703574410361131202698997480490416898815780454920564773529289713500347539711558645838553373772291808027333479320405984869750693426032667384720161178899826350512395057138798757729384873483113508088954707036738534433187963738437356798114120615093802752322074166322130683132148614610523908902215099671371202112157808057060142016393308527415359276904757563718713109523814244234887666224243117703190781219160510779124379279334561281460675323675858185949475795648353041856154603121521238141896638045493955157495698277367440430284599059342814017091515451384804612162463933301699932390275888947463490986733665528246735956752013251481332378227757405386041070371279290847778494868502133847660132238952285033271989370151349231706815617066228754440902038614865495760801192498900403448972886280911749397817718009707144140595867072355672131760566826294672201881273981764291200336316576969207329561919444641387479769412247430874843343050932272414606625280658590977384493786432802985945760771263968081630990765211018683384543555122878874230617025620105030404333874713081630910521823633546466154479867904274639254905780525813342060180307569401868476625515097259217294176263192440902480859816180810775814239498667751221373754731106436643833167229183151441236042555237118028198969115561551468949427987886298945110076048896107952813307955102283899467550522638112066480312942506583470194239066614544785052749795915304609361328176825356994053791040369572560458996169849174408270208967382144885073021315518334332165325319737844884984236078485431842587988123483182212572707930523275099311195656757480574828750934779922803281390837084223605424790735366234264338623386173301870109153873927655775004918503192480567263793975072939279068006010990195486365038924872476912406279810851109813430174377151872050122367167276740032680059217283383104927116943394860879391534789151024461477760472117874762207457236160057585093973047263351690641822624488572096097013018927924753204366021342342990575524871857088816322329688283018572959010190880620362989234484246092663227264812397928379836704523650592215051220800421072846233491559819416735996921391171822079321359554713668884439507676979010950456116862597084359430812895535787062534212511692107766546834894676876424601578746864367481988244)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2535562346734827625166914180150,696982703249649489134168797501668012839995,6277850114117960733676976444286584720769455871323066618945,2416724941175538743136236754039,24910286220356023789582937498497224464932238529492724895634556,9813471342456739109941762838562727475481957507,263307447483625409880937426483996655141222204817227948464613708938,1465880602580131108274844882061,101555229588330609163981966,696981374021416007640461382470852866135185,1685195795247960275885187625881985495176835202878209608909644901209259,506845536587908311204714276051277686445763427730451286662949983410,22499609419793511480155162083394684387014109990194152705807580,24307684453758902436254701713869288488986412406824177582396731,25312216923787866109246757035652116283814719798170335712826684,28558900489821163023960917284541760,295009779274655323624330592,309516889110017677432477025,261155132914114527249061218,222460947289092198444586339,210647082946441371052883311612271399449189819065475466940866024943,696982703574168036743981461126198185711088,25914941313977518912223286868222688132365968918799125372655092,696981371668389068341547113952125843428857,3783299521305122719464814532090,19225496476612777847042167979082510382652708351]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 4458386178803491691403518305484373248733377468619908287849199795350676551119612147752286794766613178082347795814677913508073767803347344897747473091938478827105217810303103578420685839785044970493089434331339310772921902076730567188671521818536529094285594401123963675680769291638926722994100757612106585286980042044728515104978659204267477217410324579019530184557768614470720366300586165769431512087107819270184913441931378428492212367164064187714706992694971747919450791029469875623775984014135473755544569582596559950507269678247785600008380529989134839015538716959054429119668850492772422880315212359225909191696819911749128005396376043308628857900008044682143761626302091675840337621324359986427650858334171554645363454629483005631497954449899770749646312629329922018617084831097423544249877068249599802869496561736634783177022075585654918639023009022256629623261424129619224464900174823530405044550599598148068274341541364865043278218539510124097816772086659680413546508788803779072094945794647332748578576366125741827625480146285214264562045863164951424987484895573995648684557034483461915082188207014647214550076233193956151879769225446773674297963815603021123409828524805039081722552436625924925230057010952714056771813577588110705712430531777701869126381613809361963470096400243672917762511673127743597399802099189113202058208151885220371079946287116744624271312711818452715477288234025018751768721270236398909228785702629843591703387583814848476421807792244909713698023261362427474818353338888875124098043629947209375210562302250070687649222893042080870310723295651924826926734886291064882564087080099429227840760245208185820959542274179851191244415340442185312768882185748272833027069593815907273096386828479647468693191487398168420146245160198377868645671404999590340080236511039404411738125908858191487680525100154109170368370904113042218254656072810667226628786885498429674833666947376522003981614999987328529163464641021584706950097496533709312239918564001627825697943395669403026852949526624751503135057541875652642480124733571078822026596701910199076227802592443762961187371299710395313832317572786920884959204386824053487585477366008506401210229618316482466399753526581297400206385096604391076478984155417042176212776146240559567443307525296298547353016875920675872196292419084853601081475035036286647409947857286215559775234745028266258333736454228150682925073828376938533237399000608371001428854222948188968977018082645983926216979991073199353945526061525643205124689086375344573441605362342638890643454851016593049258248763060937741825253467151799998017827146574261469465601264831855457679685126308233026638085047841132896847060217058322661145796007165716762874599234138991528920122677810501988983645054175756506063030961617680676928456966284112640689798011909160281075102653260981679757150091116818284775482222273128043503025301070662017088)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [28558900489821163060016102583031323,696981373615767788967665741560503438693916,233955243335930953367348563517127808544,2746534341674518682525067209204125838092125859435948463689,1725642297266915505435213779266814135125549243638070359698683176867408,85080733846266708632088552369308718683,80427056746302973590760540080161871459,3387273556539072474077889091174,309519841453954113463637607,309521317247553995839919721,1393963412008169172878099115097922611336813,3060294170850303987673142154862,1938403226779879984111465297202994679830129,227305210901653616742782579,421298182894696425110024233708547084149601986038191893290145994357,421299389471537190296171267768203848780109177366686216437788759670,20771663597138697861373962836727420,34536322565486463112830,3773510849090826670666253620865,2535598632220308038011507201669,3387157494051966757516339893894,265987294922151439010518664,36454765969963087648394,2476148492572930182280358286987,2535567196015630330859840886412,25475964284228668315058910382184077,866419994678927,79291638120817755065834043360287882895715547535000,10142403245063541571758180453602970,9813504042794500927569129015747376431374980778,28558900489821162807697973338232491,23854160995411686162973806100248139684558852664182015230882704897664800439,5709671412660775642841675329738924394325792440,253901430926938898808395450,23964885522705764887638857157028342421580631971644101593014815511972239039,208698694233674632574857093867522315968,1257898213499503969488221263554,2535569614457565370476894115523,24106817198237856270761286263301447178017006590090303290922692,3783443383182509027734415431367,421298585315837330817483503357283955338972272769938619777862424268,3367337155829680722554127013581,34388009956585592346319,19960169128078940508553665413699281,696981374021416008849682349984063517513427,28558900489821163078034899139024596,1822441188097977417226865104597,19797771170528532677318195191371479,15254194472805265256936676498265816,2139382853850444941256790136541,17525824338735171113240961443452648,696981374021416008845697781199944704382700,19797771156017880778713777266513645,85080409327713050205361769213288437486,295005647204031174551426799,20771366353693719840076122569889531,309521021180690184077530877,2139382853850444818098602661632,309521022045592426819376901,3763491271455481050865130690310,78926753485793679753387105771556256681808869775130,5174322840856977451371709639765039052998989597,288967807336604443114198814,16876708012936655694028344369108769,15254035992299359008612283017778978,19481311094466365249315,287123064924724095604334960205500667685,658865095573719212306296994030896693794599,20771534832029731627527569276622633,170161468306633891232992272972762732330,309521021829408666232444715,2783042754880701183365567272748,20771534851374907582130056791611187,11419310148911515955226479741719239709822768953,170160413363811540364402269794306053946,17525824338742845138919611322619708,25475964284228668315065503156459325,646566867849470996719045650124027994053331060001429311,309521022099644417903712065,20771604159091850724716283287852866,170160981271278016495393566037111691079,2060182498991701489093278455624,3367319021942404517527900804937,34536322565478410049354,9679204061322215352506456779446945222878877531,20771524945436446331783037396211548,454574999820965605759801181,213351479155282400882130539420792575845,309521022117447692461954919,85080896155065975563353873184518592361,3783299521305050712448312399722,680645159194544260190525862652537146759024,170160981429739171913475427244425795443,658853796243170527782358170260432634271604,696978713618273499355357021874203723978613,696982703006042657753380574843540115314556,14317775380219136732754224898269296107404810120,2535603468218554270909085996937,2535603468216824822681478059914,79292039664917705094519818824079170661832438110108,3733781910583005487027845093279,5709671393385995880870516908853320494477006752,298632719702742254653101985,309521021829217316310243234,1685195795247960272884358407772293765016393858375332300319949618337713,14136407779317237617265532357859927747390488859505904218373143680776591310,838177044918550883725201525393435269756381395627431891,13363290850615137534143691520839473769136735293176885337980371799856568286,357115469022278294633307348585334848240090451517976456921982228463,194651224868117817472767984,8544966783032034713550306837770688207562136414352751015086436715568405998893796180243503026460671]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 31265932705586109021386836929886532422666325559452079341744832669155830570001264760321455522398954585701146653673284072261548094238386082763223038300102199197644160097850715651373886322564643420646258934890626401218701632401092061577233303134289002477335969526329130540846631708296130513369540026875197927860577315500637223891712237755777981776800731830593837420470180721372280956996649397332614188924820648492177122626989237280518895160590716271606124125011263502119186435789790327415119097181660570589571167458649533234865811794284698409695568802759362654538359597594444860188780048754187151946969476712654725402856136809796353745657520869758666854957618836670726504384509374563272094090898286690158411084027774990545163898945782704699398120950503811948476411238695552361985065758589389470355402336363470341559555784630372897541983481851780499861864364682546360210033833289018050978492922032863641142632741409327704418439989024149715441064589416457207113560830565161403239046391506811045749147254563285175611826833286893814118681748935690668892349216951084519213666872134442850907999116432521725705206475364303657205654984563159615481375560967534304956388947502054756209402435789218737238488688602488850167481357184844587998827729332010126486354808234595691162399674509151941359998871282863014482324531665611243052073191659576659714606818350920975231518907874955074176598226961581674352924179627865540506079070245547936475972895724437686120049454638134145797759407189705120118260550533836181950909243826209375734034516365750196053144165254016560687290599537156578010440222702481029388634988981314664409902691548688602495051333146405618889314857947295312062860778277553330984921935874282757310694899554485558962549236407635071506243743865909269021827724123700968240516141867303641296664680668569343103524733199451551242332798747123647330533105302584443551586346440944206119291688300755340275265814081292217375779890357274739459566992519766638820560959374199376681933228345316263296277441357059399113638181668836973805324885958255875297326148420553274752361637289075420531780013239048972568114501094701246281564050176421982636006233397559132641727901162930572850969592803110039604210575116950513500540277643611921899791725025411647056952260503491371996399382060904432541681344640251500301056055497299377833824286890058666055987495385137309752716698456067068427648692028523258731526309079452366034340231613080082560246788231737395986126811201412312568314628486598405029425681575559922552410023618171855851635170871337197111211593662023139061739644669147636093781561298822316754973658944657182142882433956695689748964012610802483983514221769350361548913251915681653436519566923025310342297788623028242798824362342633620783703151834988346054995586720752641265141278679209780279638911525691529226699977568169604736281671671493599068022316566294675133653458411806713329939733589570132330453104651889520706957764306247185430010829326617926340335806485475439003537818787168131628059444577864825933582993626362478076447122091512143287084528399777408993165517510859215501254750076479705535076925807562304228541523429880431486650752798335785532812012983707986321644553925914802953864908810989479443644182213304188)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [85080409565402373894641550811883788335,35049202243182610560976807781357702,24307684453758902436254701713869288490195338244455404289841337,84416119937478124540912013225721747658,27586226269960476249261733025831256,22499609419786569213562477408502969420926804857087508796070330,3387157494051966750932156602812,25111153475888397574025682760039869791456439741346800707492291,1897360154933250463050193869370230509714210493081800113683367231466777160257952219,3451278016533829697815001559535692300691081440013147930002504678005234,8544966784027774048799360811175727287353084671292416856441683815881153766465457360973279330753023]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 34157727507203783727615573252324420869116581869321882332923109848237247141246573711494143815736589638279252886110718872346756746890269285673688487219226141716039935512317483013911460852396088902926962814216279772478711705037616975441361055459899903181418977261529728318265590764098061835312143872449659566224817384315648515131703073042026659553293727870376250462093108164065906701255825504164391051337022267207534488789541604401380590683767962665826212013600823613921141477494819195380665822032194442078109089326594094351583196994748930501720637690062027623243787857164890528674401592859043990703097128247163210768627887304796448297330773919952135750208175593430316541275673182697824511423473752694698149588393691919018951090706641308533435421523369063121264313070861742069383834770703442465052621772333886583661103772886348120591876230301861638369640410359158774886500427345838527531406087769424692372172561281346014761632182791771964754250555556390980304876414345690424989557462755264767354473855846702307183920067176823130858769366441818468086208890854099700067446583296815543039147163533152227822668710281869103819849573478123312259630777767808724702901645210655643570297035586136918461712249252156514728179200155584009130154940133644520740817820395054222712194903178667778894265441160003629871411052821109848089669139965829635303098026521175143662735433037249113786116199191734717493676859752907420922318302396327668893304940556420174851289216392447210877381598989913554849101756481614689796197529751550609720883164314809448284623620786866654618734656022099058210543382411191251092172162064568877455954054721079007210524749145890750116001947048867821504768893707284935241859013958260419978984698185334768680270152013354486384823749580769343982505086626019938530443775069033150457540353243008689843115179495614635266661441061728170355101669569835154208048019884894922727353849761502359097540362821423442361128293372770309831428636998739405287829480624995852171028817194270412681428645957096246390205917299870528803521373644432292151389913600235800779777416952927113952029104791303499763197367878700402477663327344787149861974976541166060459744930284076314903967760988058819460174776178772349068787693694111663665882934076650615470452633394814989943213349847460008555665796300855331153781910430496211758332613789831245746926057828638705481793872554795834290031950812166213280753584907805632308712673440107407878908177447852946233285701683203445715383034065824953688604174078986486835249043638281944319511583767538235960866376394328978802472132316925866370849396847231132541095659048985859371366075519013481400915261331644449635106285077122739717429801423139369521431249266949115788803326721338627815728467231474341022608308404505659332100774804526348168896449410922309611589622387196763634504640920)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3163444981692902264528945836911473497935364632159894035160,2972677039846906585,31879288692395890236123,37783165745836175874780,362053187480861480770963828522419250622658282229657707863289027293,28927161102461859158750,27156814112127991044831,31879504871771583699680,261147016094469927641078499,34241048387993196059364,362038524171207617484699508118326637513910267127339439878666902245,36012007788691680156390,37783183533699854129895,37782895303323702418152,295006827147074182463675113,295010368921936332549577451,261158970233192013135502060,3723874771755891354516119673581,454574852319145377717312238,2416686253778207556911960054512,265981981647278481251654390,302267466641313578116733687,297431761831604795537119992,411049685295701477432810233,261150114426746624975330042,261158970269229623964293883,253896560373899528607062780,413471373767621662277950205,309521315283707463119887102,222465965307826231103478527,3723985993964926137249604328192,28558900489820425064035816133417729,3387146615047755792576671963906,2436527156283483226676721900291,3763488853161210035821708499716,24296304120752956949911346450179532702455384206607165733741876336403077898,3723985993964836065257055869707,3525783811222792113375952395020,4278467070700948196155867683597,51428049965301943303722951224943513336852496928545689456696078,3367459261469784698387616652047,28559781940611000341638938524408592,17930848520775196220440383373335313,26043812374326155910078478030625554,28558890586300848794992708804434707,27748544975167638985794910595898132,10385831803404314159293547470019349,17525824365341722594201208133278489,19960198763676741543545741379394330,20771386279225018552927245278468893,236621487644023482079281198804541823774,26043852017422370636793523790076703,85080409565396324542186070927821396768,146889511369403379688679748809947765537,5665020908972615375894433034490618513646574370,85080734133484514815455886989712055075,236627572248052661368698637317915695908,249922448552422044208484159472370604837,696981373615817339213923635121848692038438,9679046146374939158731400520604048405415123751,1511898227712927081130034078328220544463968665002415342927828761818708172612229928,22499609419793511792381929745988206982708361184325612960406313,25312020731432099066620738626679811696051531926012047848299306,49016220482647383987887813284351007429476404923073117657946957,855424878402383,1214211236355329507125888161575528121031519,111947930464,873017064446817,881813157469027,32765308862096431930213,40979666662957254163951888232883654504500138024809628061588327,355471169668448370253628558510230180354128910030641021858171247467,303472260372298475667938157,222456519457936985014426479,222464193483615634893593457,286547592640418585009412979,2979411472317904168339797776815114960901252269564578018312610617154422,2535582907033158461037272193912,1267796893830773849479407360890,1181543464516921507665406432931204608482172,20771366446786321243175550312143742,680645160574104676238666171266141550730111,680641836936118580722468741052016205257600,19229903342308632714966078421949313,10385792160306032874743317551569795,357104622165917705214862741243361419705193827212593430557478181765,549954797872882535423000510619183611534214,1203382021391119100291639982768276772772748,2535598632218290407786259176333,25312020731420771358468428021582515116771715115569649811905440,22499609392848171034279274820172650584300276238789360163937209,84413848218498642003787157114675289018,295005056259649692946291644,27666464563740175296339029747850173,10973219020360998240373470658198802275475708872,205710569274537617129698919716136023480351477585187761579044035540,14936075513673164235878510793969652086568428638834870210469343573630775352250935467007]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 18466266395092271372501234081497378666681162879706471014989759281385425015098823413889835510824088048069457656890966169113913077513059642043305028333660941113128548911679172253760357558608485088764985114134381472617147894482501261156785416652663319955709857991151847511010755233701140706638324056117623585833087569084863092652344816973439047833794955016320173749309335821781388398380774503462285129468045808493958866199860558407016042346172306432081546584614214944982641830974193755993202456420339356248663455601133444396580618063914024549084620813600231745133642921980249605128328496675799614838216876059088380445568625738320029396803284039713047692150204345798640960528807106914318320644766533797056455452279437692598574768161855721232754082939560307251778703773063188622680865410226994285693130933492973578551338563295607694739012219715167085926958789371976373621734822688613946914852698480912748391246334766750036532117557346608265184284734677603043737963701000476097222200591317482502368766856020659812252397321866162696198679345965009189619679269334035396711577399389739552683349281658304319582570304744672182128194183790782147051499455095128423414281677494229326703218907624328433142110759764428439423094943028380193802423213683972172590388607511480236247916249772248860199204474542211913923041041351751238474281304913095487505121186391095141295905968456420014159773709230843571354595391926923872033386055824764262416996994291182352757244052417694400730756662144287472722749581450529811267246084735310290740602400111646786759428370344956295872928012495162076338351042614504872292620941498757778509264897344283629619006540716293920863265784538773747836814044046865826933276645227417580508289307257375947299995029271481095021087638528935392170343353070142344406616138701578219088814476101516427125379519142413999129625821466331175008823450837813763085017644568709946566382358943303145512853931316190281534675082096269538140243457066568057702596756663870818337801381099292038668226371900220929285705210749736967571451779314717849668589750378267551681968685177510904413669906093476692846591816441216602218709246952082804490497723521701073749839689988753329391108433586544145644806528050977569027742196024052161715999705032835157769325182250851918966668576950706593434528707263001905111123872260102093628906190894710445988353709214044603347881631050834325979951817846484651871838465156231605978878573714503994660266796535852887581753013569963162032511188923702900008801498594435609335686626705839650542252613103580662980810251213787275441499526145968236612436936057188245943098745791849346408280185380506316922361864710540569604024417989894031791016841946536046455638328753655799643950271763345123054373758506711554610434503849232328167051588741495863497080564740477976588247143164436500838664891769030992295461168393364751910632196437986188309221090864070089834065136271828892557785747337099568414954794204925645783303795869292272092086895430787775329044682039081813462882168870831541876654153412089502451653269960838037250705227147000229264830249387035219635327409755832238851402036549896647835736716145408627424223067932664384)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2746534341674518682525067209204127047017963490662655908887,1339513579948089040129841248959328083926045,297428516934245581159390238,155538499742175933069696183466681719843,295005647204031172940553254,4288379048182891887777912216680,2139407028233919880201621888160,162183340676215143111669282402397379828,22499609419793511480155162083394684387014110008210750238547254,84416120086069619604328332739973504405,33832327020620519832999479015529880,25111153475895339840618367434931584757543744892470042149969375,4697647408744057283871815381456495522721912391957082253396269633901282991014433807622780184766710282644676095]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 14518045075640612653462862651549466551236775617207335348292482977474793393443947165285593899900000667726557520603618094510206424601139273740359105461344988203322739931090792502309259049351996937977770822684150713204322484228263665920391287563900240397941482692592342121988670648080626548630411308539092890238228545051408630689580151424724636891509483541669799796274485170276821647314668010944106334463872486144306117549762929866333239825637479662033527535479961335278696631610483128822202173050317874955390816555839431191119238514741746480277056850931381224357393901125654570005933778308210249586980328859574563503608271470046695555921539525991961394902151825769070793683635219915389547400624950331290741122640882542906377695554340072599197637462155873793905974827096046254250017001918077236066267712998249095337601245224266834296258725771381233187708008320430607672987037624572409093487364197988653745740501911171623419975038177881025273709398059871771092142275828213406733301470632129780362751336832655729752670341637568940296133243275520331907752101996569793143550741168137979414214374153097558553355013264461058636076220696708985962104825864546424768766568351948249465338410445945146276556567586087349688689901763694871823585800793481730653615143797448844940870002555538231170212539513908033742932071507032455840085061178284132122068366729904210109133892728397024842898799101323539129230490105610840626613189192004367862645988214046821258769946329711944355933630177292570198569433590084320885579653825368447065523092891274973564839469682438449669925400098808966446049572423782606304020254051551840340947981247127973428135382192291365685683749762801512583695580698182819155695082763282389894775430536910709524821451827037939193307955438925860259992215439128289565393716543612749344198253146836245469086099017742599208711078808778901376226671082614564828443229453465491340541511827980123852229973968483996685486286201533462152462194503135080154107692303590632282432850054303768884114758327661744354848348896658648215302031801450781254155856475743974740097051550024525986245930346273862625762560536595558048546206210701207548948182105210791676468265333082495917492866438103539827224765449618539873211253431756747987290407186744349213088070334984828394775852542019620984563706440330220217778442903211471319856061492992244056166177744552343427656082850517917210305498410672371105581852931005237649854894067944622640008854206002924982004190445559907021316824292617727288624002175297224138749054089064565091476691672105433020354533629420115149147964711606764235191689629781370538884360205928913927118558449352071579599755322870802000334244275512527324446426399427983760946637556908845186548529638693813234708332253683035122926429568304094357285561467170293911315632468592126824110746364280991670757899829792564782229106247907438190103053697713785792360451722764467289608201641152027588)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [4129922732009881355041239883374,84416120086069619604310258960319700591,1624356272192570948028753010290,696975387951878086046796524675807601909365,696982703330491886769607320324698272685687,525619979148921,20771663611648759716404789316116090,34536322565475725696636,10304702164987346168193954175966845,3763491271455138766296455208576,28640030157249989430477396732698244,23123214749892438353622262155468429,295010369642523277441130151,335270305380190268862923243311048746403749337124757442,696981372074324498775601407787229225443268,421298182894702415805726465478613825496161274439346794176077815749,25312020731432098977417757832557319129908658835418601824378822,3451182553162344500820654473877100817592519719706040477568475265949641,28558900518836120690606541751967690,10142403245063246333712832389963723,2198811229291168968606778941388,295005056475738919154769870,10304702164988674459927425531797456,227305210361142496621649873,36012007784290412421075,295010368435477202705604577,24307684453770230055204031524844092503332281964315351418593263,19797771156016109693227671639187441,75730094260761243983399147233996662006444917511993155270565887]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 242639982024974554842765257925049298277641671721609783929819440460601909574781439903647185321621527279566523579745796670765229069577053319414293942090482892769021442536790232053016107303270922497890376853968464555279268029327145210277173826068593932600988573676280716893671335627768764151854807878514691553748934732749691640053303622320885397272563193287195575757070175140786322304365166396206441512893043577745227088429258486197079354875521792642708105617002695578581344285771118609272609634971239040955546065725017068433603919308963277695249953353188901371699855604545569733614106840785213193274585379530833661423125605760841246074094349946135120883258931139858585435325555859299386659419219862235667722198020031787381593682915388300943824719852927848654374224764560866281196695788845240042376398989784443694899182767726447289304384278716246123251281762016007925540726829131079291221889763986681314170391406941992028476657843528221037646373946929068163160528684147986683498339839791307056753262014368400217457067511047031441316816831130327425973006016457744429595555813671157958099427349860902633274611000450920778833010856614940789507812928597051270817338525313873836493278262472571553564796404717208024945146331231960132109719524356362804434758273277584695371643755005154810977517097646505955887419264796317784737371813252738170106444973264426436777567780151171422796204319847543666219220554745524151969849042958903990724662632137408601989712941796884295208765926606890199285762575990608269785635675426710379897629035498319251770029249815189414204278649266770055362604574098295269173988759248852300609742457876417087027679977139400009614253771790810763455185761111480755777140851315955123687377132916670851284616350672602110105746840746379112662284667142592819440251907263197879094861969127087639806955131779022709299921361372360344184940081386197302381248825449028375499633213173792349336725958533646804406291870669521958536196068375520470280920512803431145631478784364840045684211110612325274893550766859947661842997743955965376563587273562076277711737902250913744387716831181386832293178720750204222807887297783232971176528937704237211831643089976486889487000132232437174636227942553321345793191982525727407782651291593620897193797185649578872323774774347585400219117014082854849784801065723376780644577059748779944300527709958730328162022814434930552926150385190141689461174645720711631620398327371669764356559871082440192121148038727901059509822070108257434241966030093610479785639539784487639859267662801565957272947124782752150083241695251147085439421791667029657014218923748683100812085887344426205186050266146509535899152722767600516869130281636699491324224381141497441352262327106542750476614266348374912503009050550744404307319146234760181364618298129112298247279797476889686916671934299081492045221827759118028276241635526005136392936575532841235665165030099462337016153796863675605768801850592410830995527020120148422107456)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [45677323475105487156698777694794961845349824159748,680645160006068428930598648413901045030918,101557443125555262396719111,2297877871588480788506247716873,261158969836807070031831052,162180744805114668380779995450946641942,2436534405707068896059181260824,3179184777706134166669339156505,295012731402225464567685147,12667324224241945682103595378206967505166458916,19797771156017879625717491373465647,2416724952244666249195367850040,2198845085706867772596064837709,18600150104160302142755070527573319864303673455,253896265442083553451729008,295010368489570968790261873,1214212566070271444894649358318239615049895,36962542264594198925929831173943024160190390859371857679147245,2198847497065253061516075753710,27156273680172707111244,1267796895159029499184875364688,2925353341936889703446348743777214176625017907920393754495333022753108,25475914766627096899830317935681935,5709682307679584487682053929564520142815027609,36962542264594199461147715938677979557047629402932533822677453,36962640371251232409827965429549327562109062125322171079647698,20284291494975577000989612781298135,4129922732009502999883097235928,36962542264594199059734302365126763009404700495262026715029984,20320426425934916826887376405948099254712505428809946273963491237747417580,22728766788543378645485,20320736486717165919331380988179782243944814793324183482275303401928155647]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 208019210939679011591882443784017774292786302504016895942565665126816977756146187833589851729174926527047282692527920236991266692758319636793484805929856956659324093509661596078563784944494585816796058063582598604560092901961018210991968042092788984948645477859415850001006636322738799305559140577517235794903781476255805127719649718739551115221164672408598859475035783765272459143150993807345443855649623794659986385776982208799367779732913944835930883116034093415802652663433854275984042994458957846479028769274304459030130920085053989832358872717266354325896207312661693776457749775480644438172921735261704778750220992100486176001391471921313695127695430004639385222522953089656989785750804932543035361133877610268827996687440665435543042212856926629174065139792864929268974387409754415112366988239839045945217938596022204650565601740600218320842924358868025995101859219394303320034485421614606005187885021204565702934692936799730937497281804060598318143003254152079392253968616061617327932031915758488609190035494531645099492744861839351914195043327168656969870203226642076500972899811078221713044671817182348829132652133102555474969584734729793316607369650452947304943832640562899773218654986500011550008870177708145422921120231402563794389805093399653543584316331012601808616411811855739904513428647744645234916112640385263286042163633935339527982699652683708536586356451321329102949593514137814143642202641627385110150463148022441510622476076772500357620386516261831123427342382556524358937529146154366477500029831883727510239156389038804847233426639582209818226170146683443101773484307713428435134495304347608998335382422790269547094051398934811576891509168849981508790749621331241844731898636404286348243035909837222064872314183057417064817551444036783151354573505389161372152454074941322697540686238718745193039836564973117389479555098766732795644019433623235671647368096061577313277079215200364137266668221111196837565843914841727617203388241306697649567910131880352618569118802555737473345236144269059381337468999455648712851949045464754982134954241235604676768105127699279442652396558027253635936753339338486116958046830683690774096316268191327217411885554380036003921735308422581685241575106658338305816988701260002832415235251167482083998091312400256806254704310690775273945481240611355064522298652394189190479371138915392457730041423656375907904250415595203280444368943292528291800339059330989378235528253966329238092360281091481578741235645437924223026652159988211106459550094159339602943535394943796556624145285531915945678643924327594978051181155507671314136597136881536260711623128974310023761111855716660805595925634170978475180983786668362228778864947872251458069727483293767081070860970279088603329615292490023514264209314037360286821111818788044666725703360261526799324553184206613456834397709781627662255605404106946892492974397619683853604111278082452222773552654637672189161095425352829405412136239459572974312269)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5174273840196140638146848444553437971133129339,4512029085033471445127585296217595967729358049277188170427,148226447592084869775325148184008680167,294996200885657632695411432,17039175239502735727575826860630785,401525611595797064241336800157447558527598536135038864044740502290,1214212563636124828734014157372626532590412,36561960238075804327073702581220056841986564381603934126498638,696982703574168036743981461126198185714514,199041507537652372040543468580966719428575907233273777953755987610813474464600,230931693194456982004687788,2967246637421741020050622767845924920628897814147292914668,2476175084216883637907594044398,25312241443716519963468490769204550688761657698007285766743026,7771602015994513212346844984861776429553633742338575845329069184356021468885953209341,15254433921086332351298014195318704454924592127]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 3049138455082866688761052124947233316344484646946685274180431050546132954263335326405534956590620949856410981404958007275386319418075674220407819882759696004546937025729458389906205085934725528339780190691341919365709533563680795789322246583512894156985498564313301643921759001261579433852503699513701900714572367486177458060785311951805790501113759287284290466181311610285393699271225530678176097037021000776539089116661689634282745369587787019738081231609025697656229211207781086287077445503274770195843785904252937763580614405209721821737458874222143030543041357532262762151722961753236261698275511773941247191249874193531706209340243353781271200656976988526926384165835621299517979094999102500067603957022187955087862658646669115363538537574985733370953323270411460915683952600764825743737386476271664929340669815236152239816364864930486505298081974736426117858297056209967676233792493878504561313246900702136657033135414494705591765973681799880089845015458971183133737743240384668382650030879974207880386441666058163361526338871703671443455750265381075636852316329103886844012657626776743713364766571520597904141156409145556359533549780105073492076947763831599268547003635266376975252632824941891791074167273481874827520241908691001523913867769897275424366736102717798310365827113501734119232836441279220359760386135673240477479202829482521041368201402227198428344110187963241173528051801652327220828552161965720274222537987827344740522470457147942153372019483449420842351755071429656473238926909380596306690013451455004210158384673259695491158231295051040526324995498107851203623613732212932972771164090128449591886482809706976703788580499310554444445412568194173806393776292723465525512781403562841954594993933235291869944776768524520143962322187074105823706747605404028533543377510359193078132084190561576538753260373419572465435929740610948837389099228901387827534848981302834147792869065915635583778332585103694888727413890510859328604594662162777320531822928955368507591089056377973677898344892120982086119131690134382816381624193153480723867556890164318867829156308770505201841449154914035367048617564968286862797148981769953169386208591635989477769960721261671260187326423641014060681521172314467321294441678627318748096829940516485915067827122088972975491775766953953893169584530528916507635623543072265005439559782318586491715421718876669770525290316502196097203251508126507853887717563722931304245206894834310785180547799683182248044893728313337899232833528440267592539167739022802547985028314455561313858380531523977657418352040282351589516650525050377073731527251052100820730910788916177701077220699516997884555497055167622857048666689850563340964946198212951016209831314902714707269888926511293982433761494583473350207389313950959962390270517529959725475137715286717482957224238145728125692455136105793218268295878187992619226313756027800310014279129705549647495198714065083233974354596)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2198842661361938574202359801075,170160494612280095907264490448736150772,362212724294646120611648287085731155790073568663364956,2911937543281049874659487398985536579887348267060909233838444469740896,205710569274570549877334359237989051228871387539139372195521160607,204065064717249342738696333799194857302246261448590137000068572601,166173296333059580974348073718520407496,11414661521389073704736097250281529702862978813853263946279178740241310117254417539384811360544211,184316800366957428434627938879390564592880311843974995322601924077,28272464914759266259652981447766552285284454958510681919261443032655259129,17670142348794007002457676816122021914750194124723988910481193216571270650,2535603467923658562910819870203,4288302885413498270775617021436,691530869837734347137565324221160859788798,286533720436464643580814847]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 3036551800896179416008948852852979456562071224109617846684923318229326116834973082057247287232167437394135376437306696414694354550468515401044861450643864775684934535594181964711112951474351001641124659370555541404216916889449184502040028256929133745276098393266100206016874124609425561992054177839736248546582616657581885586661883625257819067858655978208546497669524794667529341145428339771075475015247063702722552454824121736504455886434863510825475860472867961388623491892821589361067250977445865603577143169528152323759240570247249662664967339978615235510892173637299150647583682520259765474628334400836638392196376951105706927120614573206790675022514162349825730689478745104539554871715739520746287369316257794080918557494421419370069110248464843712085115589296556863862786031612068502827383078286011734066775130135038751778159572864480922499879890148721437324332696098530807931196485589043567104160922563657237006645939657502660962349282351047026758133612465776502819082189883202998265736527675164581351285183148249124358356831282950376247426517832422991427417827246381402374199538087550404094605650388433722355703258518931881817040814685381142052777705271926316884358487820611787612502550618865841424649859236185159704543431872151925255728025401553936170036659914418896320568446685037934847011149190002165664336176929981000372777482009532911964527563563264695105365613784339982036273368264914179620270487193557047554547884313883301710712508898458153421299657246242117012675584864008311790349313950504822553647941741852937412658742727612629554419089714523834174905004268974697576700263062281301483561086219145427126438484474430284944851257449923235985112604346367272755005127345890641252183449902703298461027665664405810226575447106556693977613792199502260764921262060907601719545475069032203869462310575533255935114355409591342931996505930270641707273771004491838957226647421724256311963453156273528637136863959026799406844070174965884874900360698515529977978245690164368825921417810795431765194856288450476879907966831687393798537438168154435758352490707499000088465580898880203184950611372957993654779027977820424445101578816517740105071524194455547153237220357433676094402893579725923721722716957394816564155832832666293161049021597302718981562193496253044746990671724175608915814659962395876186898169086220788373409831919802595101263084545468850110367271549449617613321410183700206850620378357273940258214985616298242918700358538318222566530382158584813316022496520385345085853658490711900949506743422103460516620313560210278894204122304781616790495510681448377477299632291076943305629709736554752507563165511996115368043026037056485372788106783566459059756402553762923881645493214405235419537767134414441576168597414971998024285149716056572491441024103206587410478410745303406132)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [20771604043019327310904456863999601,766336932425644071433388163539757647185888242936997505,335270306762852806054986676700457474666987751156934496,2156256384372692548474198232056319850112905,28272842334264341797656800471607494856441075325253033839792189539751487458,304443454257899014600903600614272082934524134529652738878475790313,28272842355658110925931315751269829767362778509888534095615508522102876159]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 45868885086776354202842612286183500135130615964768057026116375812709051196751549122610823675968116939961739308190772492920925840249199985366082271623578497774337679761796501213787046634426095359428323445101080070946266444745547611956493926118294240853754717363777108181771192506855155110198960744849337904831790063525665914678984587304044477521234034435838472293165110319472768364788193647374321157511333758013459065073911484599509092838358344380420283656730557852711688771576279369482996538444514266043137872078819611861360549148292082897448613816921363353694363284062832992022240303655659090987832623250606650173988069496273824647227412853116442173387593169212715604367354741988633758119270590877322008320806082981247710123954109862037094013250081539965794140907146483799842517062417554369393289268159508124252394998174370138170872478720597578007407270439322170730668759371043520071411102598204924661752849888063701401389426216811092755119324215965509228053616676444575936884213354564183585806336421581303607795331733566939367505831708754833899847512464455432234696116428550328355391380718229798745061699825639724630406479740953106705486249772679695366177418065139906164051400155894180457631031543641596391875267875593170221462135835924421083076852938956550898979554568432989468744612340486299794825001736721780897545846383323714995606715800828616588361701586335668318778817301062000916601267538699743780655973575670569061060514917541875323322519201301344662331242343233419563160734909314673633572417171265801576474359638135137075642944614377088006234733448203493928591186861563736985043932551123485057473697624005330302341595057559331558268767834548821631386814477305737423892502285262692737258607051510751453385375137470398218472659225707800956146609101200578303395614148212148487458343896407679773136938506977244419761155707980133489419600679920251393866037571498985721095244663413953429456813966608529426318960600964498401381591147381502112186288492471781971378869044547853349630194236739755773433039377030464913119169893633253186646731765761547462218527122440335604273906159547748989818922546437187341194469803263350794053673771529881412937113252297178559498062556104151454322215714172246423302849252391333939539545358257479343101524273054254888337211600349318121772261429786034740220452009614196169331289912420601634603901801318532857812885520721946389294641980636461918081629026001934455376792624472139761076650324103947202911372770706680148716342140299455877584450822045041252227801382326614864787711897940461900568867900248230587486879613798047021529264649480518520315271854866417785597114341358089404989594652415414219862880958917696374563768447740856416882863452866849858583054844135125630003882461842825133726669132694545313638530987665547856061952084339330961987399597553687993)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [261155133310233358740514941,2746534349712911503207919289571856758860344901840650299626,3451175968733438388484248103168320833437605738637738967602504619452663,22499609419794243078418479962182264221981957869396117070211338,401525611595764136243760098814312106434800535848377164904398252466,220752524256149435878843460741145316543881660497136519259857910752052628613561,26946911750166173636109362412417187679033573835817088967627647195520887295]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 41817442135912881474522968755306727423851736562635369762149147361579661147333469685837167878716629999855599568120544111190656173038105239883988919136097924916781743600518714728669880251463316614897606290653747179816855639681860717690435186672068163624277765569204720856341287198758944223277907706481835174284420039927534155219797214029359690989419225406797777172247064575909076846550594405640140117916380762553866489040849210850749237586260955354456875573576002608814465980830809882404501473346088598716889278767820197128233141961395136329671381595878180813584263292760243721334676482201946702911099506854783703920984084908819872700382484914033623198923327105593341141734757468924110346208341097229968696290411189216161371105173955674188592432044765373345284967005510203336341013453583890493469496528654236116603858863942212219164715434110021006315381340579100292138155864819735527257094455965213489021747646591693614362667042405546602396411773221991321385149274972108909443750517620202405181258371148174002432981348913579940651672493317055660912391411199141079193363841186430769889154192869765414328359000616778274697369736633446072619210529670403178610206890223353154535022010795150759926161609771891571138052678884805036436507937828504777052175881878401069141744539993470976695312358808077771485269425357851549164829243258207020472821649604897608337622680508720720796377514106305993503637110347545314840601471388601351425605037557577497964370107807548323396028702688356531121402788838183982688472497549014209381648715948032142978624586412040411308071878581327921447610268684390065500776946617930629107741177976102296096623196483639739303990035458217543940444529452136098277092805405846146325386476739049204623780539182676590241614668756587667263181740935161242095950917747118842328981125155232746255145636737026831622815051209548493728659550818595053025881870300562425475791424877919686545370246812069562744975653025742188301401068785666381009732522539344000144941882145931988893529147781507270776526232886276069514947061948377590575772205155716876642205326612935901624944452416519641554314538650244413073944356883880202740426341586157644030134384652796473955637924409280970665573701193794165634687514640368440060122267313779124821624559226630394087856733056212149970727256436391246017252162424455737780638872244928380452960699448537481657219439517508205570814011976693233333678389781480834151433924928566825344488268870597443458921098942647499255391038208124665183373034329326567452862320400045520080073544771817067714234144906807468015969810324426080566225131404120924754145470703126655343514987970088209628941892501992163534914766476053177872445423869368832290750667563466882650473121228577339910912649721992009079336622492324917240890596059333540280106106048295800896601709429064473108137617827468750431764268475013445206)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5296681770657066896126380150089541468577949736184276675203,4288379048182891887777912744695,2746534348616785275209742100919093134323132634899677637542,295005055755220153918581676,85080733846266708632088552369308887981,294996496465969952686631855,25111153475900089720939692869415746733250072830304919509986230,115806115203673990678616932432563071329201520393405803377225807469239920421854,1808408297319754577348853228731526127900577492829435741323981728137153168856771554,7771616835571690140788571628096247339555396189081999181059568451147128527156408380415]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 52481399516198149850916518643336802329234658205103667284992519368022007656620818272755851347509567964234276302793017619729136305928569815587365561749251051273109722375006326012615470267705524696804513072507110888828182662102081904980232419733046965922982813069973857474476855165956155708664893690169441241105167062058314610670557891229702320808971306176967783076685422950585249726374789787778019431713191006191724541820444776051702435372261465027058353303910998085011022131510200287054554113586051494308468476575828164315668239432532567624499366752715961956083282736012038894949339711501248086245970588165261470559330536455707249290612164189990470685281525118389989859111250614416921891602157914669358710702518185056943242934296050945383528463975766181778595288264312584389846499663419096828591615667226233096936161033416323226784664900198151455760463994835025857706230328599866891559196258185579365448538516606587956396035692170994724969718354792890703228356566029743678129818782769868428727203000409515544952924666954406405742319685954225832955762316459941016475444912882325135244329686397677807989770437588665665433539795521696496771215154637378103597805839861976674021989264494085484028407390232951298448588495008096595897743155595702763163861688992750563571225117699925216653973609059951353222047727467663009132504771403568313485468088391233299608274534638766742656120363213763544649570064180373063426976612404438675419498045187774293339918964193505119942177772179046777835457475895200382096537825343912723002492979672248057750400105648596622271463532490947830942340688822903648165373942722301392615562023165145975255345461219528642587170586369160207028601730246030240891010801056147529137469296511865921989658799516431255996046814169429836754159339308687061116426767575221932111266792732945287114237069734348231792176894086562378860691866361313027299738997999860109203606163141584795190069820676325013848714821499717663394851984568881114459077571037327117854790118954911061600841141507171210794749049413763993169362610043499954667442625452464654919092510217026098404632975457356303879823932539239971235709948174399225461879274636227905522235652388912897532487526512559922634956237201159472134762816415870812032959879374556735452928758850040443422025242448319364642558969157420277475330974754709605949619639052400923783289200592662484874158939368571465998261744257516470558581088148608716537655078210971194745811320162313828261863821590545221751494550030403279259102694165956878922544818731249826487552461654262634070694675522443391676436721919970754474133906399032913383306486884398065795100151067460118826784744391829878859116515703431768576762487730115055460708744815538384984723436051442919958739830421054649469816136982207779813181370268138878190111209586891415108630504047129375474978728728880717589853298050668049580898982844)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2416724943979443842336330509332,696954784917943419850766515666373256735775,170161468306621801532326334147916164181,113996642980430940740329549875833605430038610146464041380771408655459841141994,2178967915869959563756218248560,2746534341674518682525067209204111330687142580905522425226,1881862310573575060661037985197,25111153475900089720939692869415746733250072830304919509986749,205712176482348991663292827122601867888342616004802899022648372692,205712176482348981798022959777451016808805034159365381299204713982,3119763651097492908273139478015]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 16480358956094289103474831192299313233240149695642522406931593806657090516804127995734752689608588583925794996651379567974439922446511303757766092674457421431792724464134671315225461547273883890804337706536180633843368392336030535054970004494051779674599584274736420263360329370829755298215521894114008271897635453497001772696004410123250901160091026303686826751415368098784173863919071772727033666893013011781865478437177742856084694773377376249315960108980601318780209586141795873610999914781187627778362946657565588208739150140933406590244753993343212368107209069926637445462934855590939613221500907666484198283694096517280214942765129151540666050127972773282581499270870771420166981425396784942448733111939517085432963034405245586442538961219354399922246825204773761736332683715917021589325003099100550161047830110880999303529635430334870615687777394034493275876718434981975091886341577808924175740212867054951460744871074199865853144412881306452907933847031862560867789062869288379922721095166497647853303527830367087500413946249140449164554370499350241707120108939089323712663230385742868902497704699615175626182997602770291920984983005702917986955848171321043631554427652171971284969530725157118198885222327143721537848495991165011045208058884858530593153304937394023285219804496625637003908843196299872587055167261064555451157457261999765315771850887225736396479001872684084796984113161861525007401863703388111671127096059930889548851287633246670796961781282734555782861556709425632092413040264179036215388244732811347080547421755045860573211039120619260639062470633927435028204922266451195424646203908740253299402940155817238145297595007454400509771020795400066346727362319255814613069685655920793077083552264081916131992170195253059595430217920376636396495865677012334412310738129530913498980359610782939108255008672918813015036888268518221997876124086896914849456334409116692111098969747700418061475807772971134626306786712264943178960844340799788556990595995784454589355864922687449801401786612265795351214552879476586387102068229441555020464653379045797253286940159242986972410747369596320209101322967528079145962683495376839834067729293566053593012166799017666721751026883955495990259270641242143863991516511223163698188963686619257125108479841911032412047886015339760572964972600761255685088897296906116072392886865373304779649207691651498543148881378034848619329666179473447631329647762698537703644767842898555180052592110882560643951350423097168386039688799738405381260521859177706336444413185215832832227700255701757181412045683987470165792175192093698966822096465126894032160088540766300246583974967575381402414660844965647964344132649816041687377789699803375250752887071608588042921644896225426694805504207761173914453090595519444616475531121856530968923799679750104805156083639313622674647555971512907240812858971996827552768)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [696962762638974782829834663941942230937239,3783298307951453974819004870475,1862084283279506311371218120658,335270305380190268862923243311048746421770332704010224,210650096543893336904599440124732270354876412556862083757112750069,85080409278191818905044700130189012984,5709671400032298317148376991934625235581530109,3089870229954573434329696322133442491083406686189357985790,1725643942771472838614608990115561674249466494023239955292370952974335]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2312203327226120483429241218002788117109402437602221190955240218882468299383108756982144477991546358480833112321130968612254824587108001056751473519681660845792259235863653384606447886404788232382154455426327792950482076998557334070732249669664395362874478193309289661914618558567683479570414778465903536949302160297824990195982473751485009179455071061613280819770228993980457925565446523876827943613974915921267924571380208333840379121726900481533963310884305865989150699457279899742090968763756282512627277795758391800501703686870739604251275015528452848015953371608800595197389419850893328073173473456128275937508123600987512598496097638860342165990163337383828856566293895796424967929197160886642711244974167661331319140737484738901734591894776307311883718896747349050672079505560166319218993124405744391650077434413226492333056957242899676900605870748984469682503726280943499214434897543990994231937116182699070572796094640243969938149443156127096788500155257139872745165288189354945523485969509335350201278833234887163732654349164422091266320565739611398628517762217271272480363736586341957098426774385806999204665659270553980149233327340826342379813455599662952554400385064512030407412184690614833249038614748765333541466685818044245984910862787613949716951768073312176519233354224762283933666308242577708504625891775642487752330748415772387749617154641790520502673510225809399911974253142819722056280507875453254147557952389413717772446877816730916231666477916841191481097701559321087324260972136067490334629310941493319541374825279171192908523102029018006671506954700637706566895674961475623348406219104285695792915811036271076140181494706194530931233364703170779665112054714561396928758355361900747649123564426775248361886633058023783353108103726466535614185410075394163939510822232079924520767275894675252898310698169512546779038614795371641309169800050549169565344235122194107902678843779762151838707698297235772334178155184806867022637864230225695380870104752792383109600726110019961756636777559071221460593746682107629401747379962009108525616221070386538213962531239588826565696858963989097693909200292636422510670599534578838929780938171225809799940718406540509645086276195740547357765217871459944841683245843243815641899543252411660591638218957076852972068223459001255861692327926206747520667723635243672323641541481456453812623257376984078291619918759084066060677997478109348599391840165463623191756280047497786198714385402612899039293913258594555044667842896417163816003571945513735973722994395089321417230978169367523462271117548968135635390992758348063455109163551326097414046918402731694308598524494953958632279593638314662003651833520490848991683266089805257932704504937983522702362464342204647449649523575867899913073402445533545480391597273684857607062360162539289373399256960302881119212633632850541826861726563321229)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [696982703573880802013427365412065288122378,295005056259504555800031243,426765720950691656703996093,2746534349712911503207919289571856758860308862048515059997,213351479155282403686107757792408138050,25714074034495881566578379034436145569771231764501792161198439,210647082946534167272691619862149988873098413090159171575310905749,210648690154312607232129869341193812546842366348172316621700264445,696978715322273208258412699375977609851391]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 134966332137808584096432829064214737229832694193986237422931530795926868828011915144746306951921858052547078992196649210730915693156664560252485592243496931272106456012996687113339932402299148069412142928459819578213675359248245026432438391006332568344914634365884398436941244598215097957436660733129327610328651094001526579807984017395140415591912080775094541928224251977666084293288420209676679339708499657381321413402286941179534064025836795827171173749474657954585434175163094531512177169608309037296580337521885872883180346653369363071154665852602187918565226414877779514501599993187190875358258364341690098325389518055627148603137232504763015011204652749486790183637494297939552768044880183883662295782784982197322645789042202541304406748807871336337703288556827725689063133539076021716070406151614063302372253530787986922523865489906708833375661603944790567432715976048285357239893887500634077837538535438886003140287443043028266479931149714511859779985579538340764558789972613654915422167703573341922564982029452202917941660655099075544598313957060252260636373750028032485287237901497187208191282545732045393645172947204856373360429608471798239316313724128034832582323304838062958608589915376162481900139699077329238761204948814788679395227467351313822101324847380101776402651472584204175752000064993885234677059479295348534172698207982051853629536363905703748106750108152606989714180492509951752780548040998459381487768966145295178839613015389702161395974230067715485113677736012893866349331128461306914433122061225249004592669110140110604446467401897835535468008066144679842116677367629214447308669376556856632436505474846348400843655708557142954969550002369104466334680482422704584408299758277779010635055066665395572312402193285701983553341988553230490779942176668811236894281084974846946528805810613107123082259589980109427538282610584292728724568478114895662427665119201259027346751631687898748279604348418934954047093832364530459083390935939047923493104925750187942862738927602657123046682901828070593148214780022758526376577375495668620401886297079984335166522510481152385409590239499338090194531776281252225578355049918908127162450137115793999321577909340569612510354957970546883185130487953003195257944106613578670100824615958464884594170789300674222220927834134781717073223286850549847896703606269245721683606048335390272754064855307646473450771131891913205037337343961857455040927779054783629291779156311768746995056205846126612404295934320601506910395974589024060091853367531422734690885310017672698540304302692604320707469070834331001329608917706617374900035383977289609444127406419915051092934684447591336698244244241441788853189253437601613914205650634905644650323700839388388305277122604951604129041752792788708973049199603843767873520415650375626017094318242008944024175119750636853758689576963616585872076321673832974340977)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2159119771468162565584593777197,335270305380190268862923243311048746385732739592024686,17606716251562299090001936396481188,36011359208764097852069,421286932808151038562627779543231305928077270257069575064468779836,166171350073457306536847184107223806829,3138886137999612618329582024571419879723846443831019369370,25714074058445145127780541606680042807050693544585072361272316,696978715159726711206197833541185382151167]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 18258258474406818311300251333470908697631294754487445635665881354696116074493379936956664269453282200422598875769626740062250341389105494868249052984301567822657544414338499946261026537586423653248502115323325734697907543313170812918063228641190521698345085402627716060986887409475600525883577857685431717785189177193588211697627012446389724303608974153702551394436276205356392986715282432008843207892316335269210629422469204598145229012331152474221226082814950434164451819472255700084049776461019576196115698132417093445849128006594460489509349209923809134327028796711457154693084119273935349120996025070853206195044627479924127205018639695962458558599728657040685141710079564932617881470705601097868477360315469618507904041336421588344929252355194068289903963781745963720080489914783293089968052606475215930309867773192814423291768297641199891365124242774272817717920456488201828947299783064318172908651698385459240429064553058302300456995935478710973609354704734519125397813073284446617344353787797026620153763003929025496293836107598670227764951151717230021417542693502448499549770193277525732615896841823473894591137178404256485823859535527156602640553844428196933964110605028606806246202570300590147010892187835540802842589693560837285125001602172425635921075199348442428380883943561723297456104234191555435804783126980029120877541313889693155026093399211028842816348913276597475660005589008133673431779747925346353319880144803756706312860285989347829692091687100098520760142259039006103473275593351602571875653027224690620167094354616205349410196443115214603309125684950228403893075535654743693167707712710682275507604476396996236444862228323865530761186980493461586671079668458703321518326700259058377303495627724822338610345293809242615520191617966003730181930880507565153434431889285442956341771541561743251635904762417109759932720318971936328109365883529045600644624613700160893407958149440711634431609064631685029124642159266941463783814564882356852338961199049155711661092725008334585299098556494278057845742119967137255638721531386201613739180021644980464254617219041553659735288138310037376018513142702636579842784497802846172335486616089026326027392057482903110264016408971467524275500096493294686634777009361133473740956555174102457670976204660776905792054391673954658031003413483098562485106466557815554942351969506705777093635025582988261430404634489004301715424875300619306853131921750036699293956365670710506904345152823412294832920752135241736947895659233371062465437697995590144197250644536378608230658001341638416072218128527025435302290984639091432634021732022094698401555981789000051487624142460753521505277194917721055467400309859097096396942922848420057546737956966944077382706059703460106549114387479242274548684776665098187064655147755873691430640705600212377579168456387992571696171467420)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [383164811767421944847016312847551789159858818576217209,374185345707660877317572873235342946287092769032172771,359219568941392431435167140548328208165816019792098752,25914916797042020411255242311151400264821978643237316376065535]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 52794021612728941380923458654699644606062021783304320738192369504187428500566093728990301748893525558505818443078745500651638801752552663451676005049027779338322875961673175779341595454986320556083210536284309704004230543216753992919250584175946240920631179700630280544774454170771142399878096184496908092765048272933869615205592373735541043341552286590576330808098777686566451281957659600563208808283796813264380751366357873025791630211158387587178608059790014670017739197896553395640923240545079630072120617814596996577651932216810376244721159325381204904101761749944073635829242858538793390952088537535070370977501071492489594758811267264939171540271237768486634188209570690957013310639645690937715573128486482053658909931005006911200115918485826063361295627411320749339929777849247267261771638543715034817523414415968662991342541448143943643773254383550103431403269194246219571431945038488433070380843435418813774451498919597693145308333701090258388538406835897106770433384442716142776995202429470153092713796963928976921978193641180735492206266904824634074032238010299041316223564434026973046609750513117360905924145373714102978743508837812574443252635746774430130481594831155075043278842926560275064640749533908602416348344403282098035296764966595759436688509138837625492721084380140907859513428437906804941146254541314680106432851740466216113494001168659115361727857999723372534447665932203839761255411201681774525676986221809962389034299044590467756524092537547838488424260323117841601240396220455805859950581210721811728963257169404501205687186612985064623698958640486937867661871291826022602329231882784510720144493816065693195563253917402679780330697801502318866134128477358176427225966491665045319604048860851852742740364229376088365953268190458285726820298690623172844459173895360940104317230169313614586765809725996051875769602344880289591452704624985499815427054475165654422460500154356583331801934398573883806163714086986739804564717526395201690220644294260685446932732369623381092142035360821816979951551458095361327977764796938252634038581373830140141426824825816380211572679058224102510976210750609223337609764922207224255332036302086455012243894126547355710290089187689806416016277745760156865989354698478615772898511311498055479780485701645683214054788827961282587729696915171531277322868949290390705510839552921482714859855807393514425191309324476453379852900891817344469163550902409418023962180304974507177206315146680258960881974033479927770622173846609593329419461590995277624298061368316215047937565659955367545351371947962679038179008020738803648714488775529702008090238548769640078808562814308449749177063544241346683295004303795045844079318152141000524683365212080843860878853670110544361636028195920214506739328910449024079993761988386533288420997082096681)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [4995916863980744315131354977355133685552576291]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 292 s51 30208 (Replay.Compact.unpack 292 30208 190812610252883474530442544472304951174174864772358078159877653320857600975470255925493056730312310591074428998059729055232489041597869656344585655134650847797236848447974231116939418299345349057676447922307234333799959656018454270462194804533834997516905800371932308282607221669191003489769752782289828651081435870044888482359140943609081835004606884472291633374302857437655526141704448763637508862510083704957676463491044058255098630959577542939803086140735719841761480284471325504031113306990156360079424950500132844489426835461728530705048820479652370416712397960997148057838463074235154787885078411775612130925123196288936276614829100730115083946743824283854446839187450414666785269157320392217446598209300850546021561648799320774827693683214826712518729898461692151591639517571735889722280252251964285782737983801529838745260505265484889635338754402982512066648792337406147315172270176163608586753034923126206153525330596462003565070911865380776726137257110841258034168528574272906552707470800509315300138306283981794075941681145523741520082259348897100288161664704272515122462292144661971335415172394370195365101895668186367105030169827790033980380388118707907278011659085874185452125631237547060142453280502314921811561580722097319543062640990164905801881876462650482982145975273114183330255294425362244646898992618699807156004507492781890923352171856454495537609049828495501759986019187051339033137907224631947156485535331614877308397429669935336980212333270498992031147852823386527826581819743242683700036306379722190747521899611499753849955069279649760973887616095177344385802003270816103788627275095969583245767070181)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 5194832159735326817908970987200512 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30499
  rw [show get s52 30499 = 5194832159735326817908970987200512 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 24 = false := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (5194832159735326817908970987200512 : Nat).testBit i → i=13 ∨ i=18 ∨ i=32 ∨ i=47 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=65 ∨ i=101 ∨ i=112 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (5194832159735326817908970987200512 : Nat) < 2^k := lt_of_lt_of_le (show (5194832159735326817908970987200512 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (5194832159735326817908970987200512 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=32 ∨ i.val=47 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=65 ∨ i.val=101 ∨ i.val=112 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
