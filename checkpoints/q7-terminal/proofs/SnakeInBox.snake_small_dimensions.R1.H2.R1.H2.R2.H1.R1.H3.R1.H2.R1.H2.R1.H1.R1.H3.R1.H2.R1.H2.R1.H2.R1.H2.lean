import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
def a0 : List Nat := [39464374272,28589718409218,81366276542467,151735020720132,151736094461957,310099059052550,327691245096967,362875617185800,433244361363465,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,332092513292304,340888606314513,393665164447762,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,46981746713,49129230362,62014132251,49129426972,62014328861,62014591006,230912744001568,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,389272486318118,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,420063108370485,406868430917686,543208410681399,420062570451000,543207872761913,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,204529834561602,486040249208899,521224621297732,459650894303301,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,459651433074764,490438295785549,525622667874382,459651431239759,490437758652496,525622130741329,455251237245010,525626425970771,490437756817492,525622128906325,490441517404246,486042933760087,552014168559704,486042931925081,552014705430618,490440978436187,512434434576476,525629111111773,543221297156190,512434433658975,525628574109792,508035313406049,525628573192290,543220759236707,525630184984676,521231601340517,521231599505510,525629647851623,525629646016616,516831405510761,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,26577834097,26576785522,22281818227,66311590004,67385331829,65774129270,65773604983,65772556408,67385397369,66311000186,66310475899,66309427324,67384742013,67384217726,67383169151,60941766784,60940718209,56645750914,302267762492004626020765827,556419732115588,547622564827269,547622564302982,547622563254407,556418657849480,556418657325193,556418656276618,538822175264908,538817880297613,279308438048910,266113760596111,279307900129424,560817778692241,547623101763730,547623101239443,547623100190868,560817241297045,560817240772758,560817239724183,543220759761048,543216463745177,279309511921818,274910926442651,279308974526620,279308974002333,279308972953758,560818852565151,556420268658848,556420268134561,556420267085986,560818315169955,560818314645668,560818313597093,552017925607590,552013630640295,30506011840789780536712618436202664,295011697808224143180173489,398064284766391,398065358508221,19797929666750622442888318721102017,305892473645230301950415044,30506011840789485172599462931763398,27585315141255268490995351576252615,28883389355891336869634975299932360,345287726633166,22581499166492687241424,111413072081,102286266578,36750057930947762262230,102285611224,468434102685919,111950074080,102285480161,111412809955,3773395998924552176819246731492,101212262630,3733781917667420008022474756327,32470161148251430588649,295005647095979992025796842,3525793483219698919142050631915,297431763849446150641553644,236971304111765484544889069,3723878398533872666546276143342,3723878398533872686337485443311,3724023470665244109966185074928,30506576413988409151515739703447794,101210689779,16771336546733791791863159814881778714424381692,2828570663971066109,101211738367,3733781915305948501027127824640,28558900489821163078034899139006733,28558900489821163059899554081837326,3763492480381300689685441286415,2069153403848387370242970064074012760346896,110875087121,94768959762,696976719776319439693567222224401157886230,27747505070471363116819264557584664,111412285721,3773395996563080669823899799834,11151728447728343269381986394721140575955849499,193451303023440110634832156,4179440331810156906986159477021,309521907741522755330183454,309521907741311623594217760,85080571636512317136627024050283909410,2466237714718169757560147808547,2972668251002507557,2468265072334999847,3855294611787321640,28558900489820572764194748761084201,114097164586,2828570663970148651,295012731510465797989470508,2179001770368223919152820293934,4149729770867307780388580495664,4107722697297137970,295005647204097169408266547,30992789678531565498054730271527222,39195906362,24795162540335207420219,29517817253581004345660,29517817271173190390077,29517817271175069602110,30107896891158669955391,30108185121534821667136,30108185147923100733761,3134852824983638339,3711313577287061829,3711348765417247047,26861305980577678692680,31583672463447323906377,31584104822205959606602,31584104822205691007307,32173968282603196322124,32174472690159777059149,32174472690159508328782,33650104160455031427407,33649960036470056161616,33650104151658132017489,4143711926126645587,4215751927441756501,4215778315720823127,4215778316257694041,129756600832346,402469848453467,411265941475676,398071264022877,411266478346590,402469310533983,411265403556192,33650680691584670011745,33650536567599693697378,33650680691583862575459,4143764709665116517,4143782301851160935,4143782303461773673,48701314078768254816619,4215848693592887661,191337842970990,468448598135152,481643813507441,472846644646258,481642737668467,32174977212080062009716,226526510551413,235322603573622,508035851194743,516831944216952,516832481087865,4215875087778287995,2047375332365407694500056957029581749096829,30992789678531565876379095108882814,2436561010782828160068721873284,295012731618618168333963653,2535609505025602480425011155335,101211410824,19798018802064361204413032713818507,37635699906033354150285,92082573711,2416692306082340262381890441616,2466271564641497293737410826642,2466271564641623431916009689491,2466271564641497324523736404372,301058541002038669656854935,2466271562427293443953771581852,85080896432399607344496919866110644640,393640733708706,3224852227480261028,547623098323365,295005647258146966304592294,295005647150023187554439591,251482546378110312668205480,113023685046,3496097431305398786334775841207,26615735857470217368373908220725567459778474271611784911420824641648693689,2416686261453242209024809800122,36750256177291491479995,9087618921352024811394728581337535,3350821075651563968,2178983636923723615076922331590,23762234893601007636938,27894593875670116110798,308312834257907733994901970,39191744983,20284846161028591721209543445680604,3405101791461773789,4233764126655844830,4630230433353634271,297428516934245611226206688,3733781915305984529824146788833,309521907705489559727772130,110339330531,2337513710559841927693408276966,301054999245190919690523111,114634297832,309522350427347328759075305,112487010794,115168023019,101209379308,309517775202462680950510061,37783526058004213338607,114095854064,696978715159865378626698897816232640385524,112486945269,115169595894,169494257635361510844028435956245074423,26612432974071876165585884099514878,101211869695]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7898369511893438022342013029800874930951525392433419050275473133326810954989524529685280644805606153816790598393148650344857321131518415499122672237546285100435547876927848938083451120966155846903775070841680495610446329107331581798214363722308118598032592842522856898126927217940648134439465525288722064305533809858720669148583282790149404852676691833352869388185202670696214010342128848936989208338550899030881676633287701733254140338825235498494526203787793571348746598577082398278566755420718298529883788304093223755768556849965971307268748774648560150455544440610169751129016393831094563502513683012996633277128638291182498550715484178820414611044605797738863480051519587840184941212193060430356852704288595770786307541412781758164659458600241346895231776239904498198391826359410847206444393549797037253054010859100439251288730009651893780018748889621847027281495302565334644916552672276700628183172634816649832433505347603362521935856135068198034778662001276127437736476451546714071820138744213651185081107098063534838606584790437412293823794367376881247592188107701374793548391728062713557148072674941745698184979098954787794159955107113719761394567074098761696575907756285765673832322080578073987645562020385446676878340484345589150036160498294458330164412506870597091430466417572537873530104428047918631722639286254596707119562829838517134603673899716322487750847254650070608525938866462330433910000749415525637273809968873906363804328642565292355516854917181081504279131419198234789567696428914293864620893168069865285991538866218557121498090734189112179625909367912529316086125465617825666927079004941687533482543907007742704921553087571421753987808281104849882459682558388661016580620543383710840176204577858385281965709104632811203866465798133239778193278386579605444441379359216253448111271779221698708326972403856386031451101747450871272364466547936917698790300901570315147593941228849375580797979420418866125725795644988486130487635297168477557952815320579634601620313403381817605634020846028421709905953377303701909422800033691078156420491406129096071969183387328977682061298762680211585891654824984342278072748326392741955372597079428572894374417793194945328266962959961760233694840392526544211975658827171484158728666318700164848783447385528177891792886794629631363104394295748087574496108524621180784816895217037658283475114693374985745839731098586638849252611525226556784178458540222029434540925944010445700012818679077249296559241870449925803528885017227791006617226523922673030054117304273365265448764462498980810674522086407545497123144120204979411135981786332523637731221591975215555936644736955726164924963978091999239785300787138116969755333363409970530477494034336888331932998820666815538541119093865371158725934288349215992536285499829105407891351019242832121255350553649653572210444912004431453859468443216325549389729922142364406426882242381395891559849594581146007707857089160272079035408652138426725382132088786295584805654258876601747926741526005330834266995172663329582545841858675753753241718266907068350243078152499333522914382373436458403635260912746047192714928139570339119111740743682267989968382548511146545950087925697137648730079033415192183129676407045306225129024837216419303451552083636740013678709234697849508671308670560245271116478606077864539173800484761507834860642049616016382101798580106528908254754256408031716102971540103402634397177448044282720603908585371188623144615631089588733377240508731229080534800400583303928454245393073881374123682372353604537004072177141895530418690108929398817488097133198195449550657486013847430111213210199506144618889949148467615430219520789384510628154826625970877675776007689802519520104208990340159487557304248635800858105180983780339300635765207357610208360038901779641927438456027802706559080846564541118365022561891180451356440183262739255092735815117486473112400559235456778156028950766709054360693672251869751104089550479766076154045126804769755125318245447289365041444690959080781981035147953282610854695215457448248647937182102876564553806713614728355592658845810701775309317099258639029209057384622921484141831655426)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3535711512562530955135843832320,2416692303573204730794384953858,20771693319789193640304440762831365,2535592584787088904005767172614,261155133526665655663464967,309522350427347328489656840,3783299521305122741461758972425,111949287946,5709649634589617181709917370910577794564526603,167502200840368185860295686196086313486,2900663432448315920,167502200840368185860079440819627004436,3477194569871135264,2466273990020326953752115188258,298635670749404501880967716,152006028387949089627547222977891017529899092185703,20771653708129330552812377542398568,25962752079892577412441265538634361,25962910554358576839116590825869946,302259202013680962824376958,83566197843315535598845338986457405620811247683821078965293811,308312096280054001072411382,4575870552166601463,2139414292858685480646556488446,1911588588438081488895001105152,1911588588438081488895001268993,2828579462211572483,2060145019929785945975986459396,684580519813557718308131685446057950983524703691313314145602016199,2139403405146746744934171710409,1328613910382622989183957230883761251587029,96247443333599390884090232696484881354559460006294205031491789353260468918877843606647572466154378224,138253991933020225807059735283964220403,6899408319292321916151072969954592176814397682136843821114415651883059595953001732265091705526995879870632959]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20103962457051222677596395667382687699116279810603977247618265205300677632914817575181835129882142522831771798295195169170146747270509310139941012115349030039896208449141172880212725562128010911879949682492651291676618821100367486067649718384782826918467553821802541905393472825319983720174912225614041173590164925625568074026628274319626698449860098224954432883708922451136573513650754970998765445476927367310844594960075703355049694260887705408170762326583123295510095904153204975919642513229859841402545842540806874720874687103503500066236706429350128986249721131268430318816997727597073869942389477347152150103353263257664387471877941417871531855611681985760123385973600324231726793564661604625225763285298561421204422478012291436967620029483414505476693200170258344619189696353945308604352918938276674527164399683982868498261321556105757282766821920068646885859956237357361409603315464295615544026495962523230249385041820336173369136664831790906387543856398165860353717795845781814467603649441557585435031644954574294476568867449932050514990278667760383849799475137410481132889169288549349800958097085438594563172940436032990417449169828081355528864524148023942134894907351628939073722212323195771696663744909291359028819947712087908777635197873756979561654105528169571553147539166731061500524711154866935596920015874840113172331047062655028383480850593269271657194228853491697740809877380163787337690251963113014565862418880678044001987891671469508422591014878443275574660419192334266616455055276219200141164066088743799119163760827892267343693843911067300884233781844342115757081997528587897349255728431290795388313500268329412649218706586261943198755585968867898212103897698315160647959683004858774723718220063625356059279094013428235092081023760235009704158616379861334259265892879174142933434745514502784063472668967050488359050143814384986770677116025661957015821261246125442503816197625019111298136046026876260536733724413133943180968405961970332497457960995584812900315008132397967249004469843156146848578958983223210270255311458617596074400638287566203523953043842700643963407344026903121375764349666656902917283985052607759647982701515240426270777001687285208011735672199311212646045135197107563449608500538791446102602856559945182487083769000541470168216060307672443489238347223616708895390529856524674440462744771377683647889914631963066687699230234956646895244515404051516466638138900524687294204416300368917180084778016743331861685624869036975000333600780061672125206146584945136651306586675724128494049709135866250734938028595433817469789289126350269496031045389746141750912337979336824920693618428323839352448201476014492515988741248442990967213373877098153268017667192674663507574527966144449729691919813590501835188843966543781335040348712011241684973334080720221813961847485959749478403927722656148096540582777955333085734553867966093485330474955441116472723406036902541815237769431629)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [83566957985053432410660590846456459065548215911546641512043577,1911605516498392870322781066308,301051014243997462827766853,3783375683779422487672324592713,2139420336602033732033748538445,3496097432190896545068362273875,36750112053307322602581,295011697808224134318658646,1056677749787535419146003630500098787502599768512271459,2179001774795568617424694121572,308312834257920928134239334,30506001942105612290022095569294439,30830500685095895032009041818555497,301051014243997454774670442,110876398699,92084540525,1911591006289756746950906418286,113022506095,91545834608,110338544753,3397062224620361095051585000562,3909566521305732211,3909566521306518644,3458898668467164277,94768895094,309522350517476503427224697,3477185772704633978,3333000191993844859,4323721752278635644,4558164037853516925,2535607095586705378292838962302,20528274693979708235415442967008384,115169989762,631622565933907760608991022519300987163781,9679617865949661739008600530173440915199890569,111948764298,101211346059,144237546432354804449701577744599094424,265987294976232021961905306,309521021829358088429114523,144237546115363564178475690488012346535,301056917958749768822232232,20528264756611389824956225522439341,1176144145753431295097907438469287382357171,2812787166335804414872466625716,279293744178296237845058742,50825546374245720396605056028437184550679178059075689178600648,742384746709031173222485226223951921884561593959617752,2505882025614262411804075496665,1377629194592925852690858708091605994214622,642530211597544970089256236531448069887199,4536719640717425106124317622872523604183155939904853021941,116243076342,543216461878519,268413411801764561581708536,268413411711560621195203833,413470488450011326327756028,38570976231056930891015632706138179750609702919598574402442517,1007356113633579989808010642676971106964763,3783299521305050677269577536796,2912005025240183189678278336920686158497078368933644446556700399048001,1377628527707426860614413902442561497011525,261159414072083252744459590,309522645665377284733539655,1489724049029583571785014360549237841989592590100878691027302018217303411975132491,538809288496460,1822466579672259847426824639823,301056917436268435808064849,1377628528437742168822289988157660675052885,114634429782,3367343204000553657863777162584,2179007815440115920856705537370,8609094984134260087795833567573781200723645793,4053725690921358690,2228519372382433058706796975459,18255753396360871402773919924131173,101210297702,3923658566281550996045151534908001023758199089658621203819,4053699314453058924,45200552045611607179786912216961036395281518470562702969935230,10036538682142428356375488694888146128987624839,2139419128709628192471013135754,3733769825604958437173826885003,1355828522015276652745439192563917984011673,3367337156567550485514051786139,642530211840993306454961979872010243282334,80427705743798627038721155850341848480,658863766751302283940482779332308317640099,278081423563224318673982884,152878096391655033524834200723002758565,1667601505483027992067125610528714593000414674460609105800539400984622300595361234,309522350517476507723240915,309521760167592162865583572,263309858258502699333897080457483945765919267152036749818357749223,2828601454055200232,2079929089491877701312470160875,2047364698541441415170121905175157940033005,16772011605798784251467474087245308204904224238,19136298982871335117360769541951024819369285107,137392439284097545608304326843234714421531145672191]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 109034272320780530240273905196238909036923715460120044726073824331978829027441281302166479699571428730771172962251363905836405671110285920597920876563173003756318457627154233111353038917711229532472883131061231374819372887485966897928312238301126888516144413652049600522513702592796161641796645406889929013369975029243798506841432877849756495248731022922152827652994065551463556677581719072704748285497729792706613350483192663708238157895519863957717274556862051750029595222283548555173220828791028267745322990413145219435671476350758558702281586003680671654146755443689887926507878256852090068934071298888693341981688372576240626236862253754390841389079866881152991695840071243978597974782838916947597446262652040624798515552152821414294941298769062214385197622742413604174262045414241364830903779743071017679272341080362205900570039618146359196606798989629640212332880010226352172231421166149866107790599558868340150596359614600899018098954043889241988752827194111509061405780683412791757196734835971100735876302616086645656244688331841113263244924237015235549890458628265526304827764793244002998907503515218265638072630348362283861634201811384959206055319972873522246248984099228333108790590847312834183954044392469201048367393344913698286183752300518272991052285729603632544450475427711398058486559056447285237643314636956969020957968266395791244731430915478114404887390468831815191352022400939169932316037495724013799040998376400024934110405116995899083105883890127502405763181091129393058223516195290782591543722689254783990227633336115416239568271855203230924312716060352450451913831878388404885768818311087167698894822211951898670429250719564916910807907089367947908410090929598595717038043316409901144324828033215063595681997294757742626740423939394166067570738691385108231077772135389105033252359552835421382199229311885296373486325254668588898822411424867020401497598702487901514451124990951708204228138104751616217840204272340572763915878764502590871621482468565028563155433708507234647482524849344408637003191171499958276188970088946670359425934892829221404720903792836952808346817259810182454870568081328141928750436550485425736716323893377606392713953515403534917851762621082245481363566040025545009109776575143429928832277318908431099845255692406986016565850353540976132280860191011209310973697157912644970248802639881158852566221307817165705431525468790388436735683156465868380256156895915674118278803306881967380308474649701280907743376415231805634000581105230502806188925138755750184032282419966765313967143942807432569385754315253091751252950549415526515658203988003754986090380880371179393670388266453026100355417640415142664930462755461889600613326507343028109822972228678208729307046015351003209326699605887144666713763396587393353790651557261181400325353661561572177984225643277203032037676808132178935349540812670159112672071766019564465674950999530584301324409955252230375665597944929242375479173670161338459627515551440064672163690022554522827753057727935630067909956)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [13738402495404286789200062148796603257789748751,213351479115662273667680698567716640277,957868180109897314406789882322305499852675007879583258,393664624465435,22581499034551291123229,4438565093929575109268932617270023118388069130352764261927,16772076944665936893269504980603792530277176874,370277297314254869353901166445502004183117146428621971273753957947,3477168178373072444,3477168178370844221,20771099036025932394994484458198592,4630195248981481027,18256080245173125262425025298732613,1916638458125018507984374061391177277511285,2525703573944166763373861181046,696962762638974782824964164994150900831865,30736368480890161121466604038819915794925607102255355010520893,27585225974511820179247453560248127,9817835170175732827109433073604417,24849198840305625832787766709631827609502743369055148706324892789475252061,18255753396360871402765121683363679,1319248237711018426422506386191560284243577068732669796910292961002160894769403823,272039746142106232361490359,115170383800,21315032886994591824551919504879570736463718638988626729773430107850282955,4053699299419363276,43391765781041312338456198234880034908471843218094379294660575,305885389230775280165591009,28558900523671824005096068720105446,297872083170281622079989796120250982918863837796909742675546380286,3733781915305984538622387296255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 376854347140284523551741568845445428070427067953719529260931554797440106108552626358290586148110051228548442766563813341705942826260223027704173750203603507386048028948945992541944828605169935784958441661386690897712008030835187404423379407932025715696413974024451789838386445099028545440821987339946713257610614821268569352618059534346980705796745554071277423696148772960532846265640860807313224720507703032618780140907802795712587117128511507200045671275003885141117855664553063215713708402337742340223655612053211023192076041539421943913229330826678217691076711409940467744689170740819204522042273759355069437605900444238254754550770102905431476310099454680577552795610633354965751360260870819907493158065448538968337920525479226759086780597723612188448808696339206136062890021631686295410680419539483854329289589968226529258433683478576633259375457698829410397542442457105531332271536072790325925084762483655132424708234072606241852747999872513430888712215536906711040639540384220963776309237257320129258835777518715498693605932851146009759289491797414578627876154182985760564690124077183621126806813362938082209230449595434342357994134866142243053779306729078637136162236707903750753578080282237505581510175295628337662387166024729774657092942810382699641645693650863405540246487303502403875498246519392820980907683998637593034603905952428068450928125746339950287191563331010390995772855977428623401929913997705063633344295253283666092601056117922555744290183884234915631302367516016923928953922948707957058330889703960854701219517119655621396251580511846640616116171426807301045372727616900893897184668022533369056931179525397744072439880593290861230910932949681464987963474517770220326421423320744865362943399124380311309638378649723512328186819591455435344981563917137692405484606961829496682085010726158341932143399805326458107768207801711566112867421169083213115524670124694365283941906353342160273966215596559158923819205857392718471942411293728472012975344580931869921244356697019248332626438721773980533111516372250895371918273358021253932103757128714947120245369467262941981927279389338177850971316109831481442333896612821230546417804008248655801380284616428919845175327094106138406578721523408978366433114583640121218573222048188592395644083670371471190916436595223795507065376821533097305446490507674481797761159367010670161430611861125616800967103248100466568638289457813293212327115941828616907816317210914057175971433571602214593627600158100727843108973040024154415869440616085911954573104112277917290994930438071994637572145134748338968092490923007020601817482651758860715803970536986019544851211842662333428103618919384264462161777231541473932208913582215851415197364440327284827729296641281878584333018542025715288896579584631693189414453159605128218649575526521467530046346104306687775402571011888838608747124966866274452774909)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309521760131528172884662272,2466271568035752169513573980162,85078462236196931347891602451451222023,16876836768374066806367159872395272,6824659651320515077983356507682284712285608028,673538885160910845210970912489533541127965465553016940,2386991418316611182935186610286,77833928138350653030599411169147357321901862983809,11106990824445363494671626174796391288413034636,275159607037146236453777428983885469840,79098477658871145200465887592534644882,30505942512520507894589773817059475,547622561388692,658863766751302275475492798376749216438426,2466273985887391398776219408541,305894982708713084797327518,696975390548343466654173791035206272686239,696981373615817341631923298742824560367776,355472175991082728997459232179001932080377970645890750214079912105,30505942512520507606339600282032306,2466273985887697643546584586424,4053730104537192633,18256308063624138000538945099700412,82219102192493999659364072259911539739536486701261,16771336546734197440055232848290257659450104017,1377619223435895677189892305288946981673183,631625224633317956241957517086888827427041,631628547703307418531639776604539528288482,631628547459750099920704637769972361599203,355471774256595599627580498465466684954376294386967522667685091556,6106150742760051676470359891590722543124451744311033338086,2525703575124884535462131931367,36601799413621196593385,17670587242223901917989840667767059669272555313381920332023617524366711021,309522645737434879845341423,309521021829358072054552817,1881896164038803480619021932787,116241766644,3377206820907361338047855204598,78930678896126017466034456942906328387632629848331,36159455585507887454477,4269795122701572367,308309292032646041167403281,188182134867747813243499958326533373109330857766218385085260589893582267750698,393664624662830,2079920626715974224237244029233,305885979526585640750291250,82219102192493997063116605371060371813672059640146,9635092638687257991459280162681668856546629994,109424347931700874622794829645999381356066288126224329143590835333551150846630630653565305,696975390548343461818027484394980240923002,4228957934562307853889759353211,5709649634590590866137211279969364507026790782,4110115690790947402684741458304,327668424644994,696978715159736629234064565714914112051588,308313424607732700926581125,4610297393650481374152092328428912726078397611467480897934,45200380361210776541299313262430305455712102617836939603384787,3377255187534002279944459917780,85080409565396328822479302336514234840,15255065550300759433314986623613685945437198814,2416681425749963759310915148256,2139419128709610178057739704802,91545704932,658863764641812813899765644146821007284711,2783029456696685422454577437163,370281916550030236284084869199603496420081328519809516318134770175]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9386066970400645593797147697392709473249875179779540415014629202350332636672122350564243549856568832410672266297012434709468151074776381237477167138766674344385669763017654880206925494736068625562182916340657384858833444766824915086844353341446320689425496347013656078559507067886863786445878494588111370823687520923775169751963846415502857239732007778809094942437269123066588490813387841570315072109877365773280886258047508261722728171624022865105349756103813037295696928826309574939416919856089211332259778840536042105741039657869814037308317140030528605656799949765285815669424075532545913636647403561011815212946349535703449306573420772788502999216516102303971708827439512063029674468555628265558264696570718405701333227311105585030083222298968349448013943968134643602299089042380469458085799608934150521407140104600798633357400012723320118811709933643001551730671947037205189702654780734516676741468845953087407519845235892022191488338468111532240154339017874260035847895115872873997140036100185293349277081864129563661072451564871181804492419866484864382824398575704841966783972634378948109456158537882508293731230971047647083692224922451865452252128343521982822217340786132270312236700915187855658329560699551951807584216188298712766931524541144904246184292610915530966183655275455817488965878685531737185887603258843729831130667650292014359412863646922819667363688799649751937945279395668074683290408974857783025868388768759411344154299684566420156054953017180739633836481059449372900339273557998920470818589011245695042011354188431967981203345778754638296924172229653173265545768135945141174428643021669090777646079920025334093232042562858332266998211935997385724501128898196647808509860912146770486006526318158278679449468896918381631852283674111646020607780404033454893408277029019400381541364518285117367364906409869783904455330413746185485233977239728853974040921220739239252592137979250556206824396817602845471633013620514499847217859527510650445901178221197480574538346728655415881636162236128396434165583830577145427377205723802440855303904686422584456586497698005771247879780117936816200073627660707854561393021519218082712859094620496469076287355410762921398161260591179555855481601101838177038421772019303802378526507440106023475194549986206904075117904300198692395973859886045015708344316531753380656509937270872465681784424029616951108906338142029533016630320794239652470615035512929555007719272544346388498409389963081286780578072840969552760431424245309591964786693303978893809364564009834960760769539922946757058125720430570445804795324562255315684232815285010342494631982338054268833216629310942073233495558285678500439461540397570587095399484799481788428024790037954897962474860670087941430440396044469393841661299354175400733575196130676001782769287095097784238036534198973967499632503221711934757609807178666130935129433191403745964038865744092630098330240298900635994690253381037157257387246410886741243978501113625103187790)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [45200429266361112827647078759717223684091959047828310097271296,309522350427347328490183169,1225160094902656701037130306925262658476551,305885979526554850129713672,11285532917590380122261943217014055613738293771,2535602258555117275268959967756,18256308055154573659469040882063890,276871759909884336913652243,2535602259293131199588933605930,24849198853464037762976280355316317930960828216730514457864265870443420244,2228519375481486008107172141659,301054408372735064688073319,309522350427347330101254760,3050424504443899282153278151273,658863765453128986948294088357766152985205,2466271568036058535243105213049,8656301153570334080092175206473079388156520672286842067592,21431874622051952949448068851468762347521920627411334778887390151234973386539973352077,116242684558,301054408678979835053251216,77833928138338689491790191796451151588230958062227,113020541588,631620570144396673426716251886091455601302,19797543371422103634332423969348263,233350430457794278639737514,20528274693979708235415436524559020,6106108803504606200664446710429316839853570490314733001397,15659604967093457588579049094683327,301058836167914263832042176,301051014117890070554483400,301051014117843888650164937,1845458154551168182907852350821319798513261165754862222656333095876927793543125728,2178993308330280545306609064674,31539788508064064737315558584947041678155963414939817512409847,5174301062120880374758633207494797378387057406,20284875799048671740443613452081933,1225159429233894267728608712877960985713433,308313424553731295431007003,2228553230422868340097043962663,696978715159706898119611463301403809291055,165506411576917374084186690055894604595,2505891698054791874441326795572,745377902017743274991817805282428137184050405324004212,2535602259293131225977212672885,2466273990020489103136084237174,4539771377276590967,4238861454876626951274250378104,308313423688925805147921275,233350282721659318303595389,2466273985887697764501454625664,90989450219102952157533328665497510053812548574083,15659852580489790002216584803687301,4486009690011605894,3733733552221550857218802981767,696978715159736631650144885105955707689864,408130330277129522549246171200316501002573943684131743469625023428,5296942204769813923716389674213213649960035224065244011480,17282524576943847496705151156919261,1489724048366678883665059983214915093240505134818664361909270600852436171230944224,696978715159825763332973432485748444634085,93547211785441432194737451414709401635160091401202,1355834504271156998068271116059508832377853,9318638543856072464343882585075923421106115760349525449727]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11836126543882695904634239505356879611739895572263033617969573347810683704483222321088697282158003223104698944699640344207320187702948694401165757453389566056079009899751373275060831422438821608972493054836264473506662935510761520938441046643597712065362488195630906258922558388003182650628115813996143256805194020159635103032842129106279875793342830748383458146591273762837486853612708297780470468120004360441858922548607800826421581068114680166916554487537039634446777842968625805685239008324239761027676392705554963791585698924708587482385026310094353466103633915346490150550691718617273196658825711516614913660236919276597646311227860584828488146950040813312452896136103888855987881201962815171467909056979557692169666262824690967682769942941343534301172744770046986511798446216962962720211695047502785476393342164337816114237805106909521006596660768641344205745905933554243086288828397000032701955381406834086919213599228385396436380773933314444253337160758923804424090353807073294165466280069205955062449680466585287809456620378958457880892509408801483835138889574766797618532868185936142567009929860871053703300364229224087841288326426829912460720888085920949912721867772310751933126198258442174870867165485092360744416205123121896169793764604212406128855384029740038353772722166379333092345541714417072368520411263385919341081584982051921992397481487749852773911153645366842559415477539910627215029666125613141328019095671075148778439266452326126648902028066649074675082925600631479351777030558732564207400275169380784728319167689386523667828271169663464981571428177085894705365983724746519084990365009868061704159963531500221937180233991137997726647894426311511364194686799523036734460264414008343362233329418063990332428749820942574084174080910542156266762575290398916730042074130058601210710078840389354923994252939370934442817128465902255031767893519898635574277134568077087191962515204788276163073172274896644854936867684629885280046432190363378373293395681824435322005604536747477714397784954352535781728168975461462645140051793237059961373939888329517538333343485540541957548919394182004585306607174301767412774945871594275105093742537467538436824079567417012013445817447895945648079304688769426120863535295964610720489826765849648178319195685746602822927043905975078948579509920755084385075189374082132418825904160593747658484165491298055902464750423815131069837685700928554095205926045313558591833368655923312847696529756333593911612178657297934676645014020162872513622107628104441359603342392649995257605418438298755147924190966202401313232292180255245779312585596624711251182534133849144750682164730272693396624501491393511684041783875587144557959324590422636356631008621652972947016223600051045570610213865100515769073942865935800842970795083674657905720080905858344625057176867288877956334046556923837485938852712982394293284629237995582142416803044903093832095403633311913623028186344879852494694059212521388951465186037501)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [27499469473675909305564201554160644901132600744170755068135309664875846673,1845458155435077005856187681095482506181913180254701444146735578303130966336085028,1355848462382493110697730643467762588064809,11107110603837383503385668898249786633925467180,2505891698350282099383929150509,3356868829422804477766378301170041983363082944869848930623719555603558,414711545331751089474603174408212667078157961720583060616267340910,35569466286038946716784,2188929472002876404135522212978,5397411964598190984354390587927331351781055610,49820597002570819460429267782352668648838844378388949780536520,28558900526089675608296515823443145,28558890615315806407566541582212298,8631592621414501888886654854569925165800992216552053841107,1355828522745532495096746837511088737524960,84415795379336984914649524455013489890,2525631025554398333770639776999,15254194488525728526929091183090921,2535573241236033216411201969386,22198618139570271324082028204729995500444213270728036274013156649309183222,37783417958417406106872,301054408679120595897031931,35758123476881800559723795649354312465000837617963246318918931,38570878076504296811418448907908494002747060280630386788801813,696978715159825771800767841024046118477078,5296906283982973154320956891761191696905921164194844646700,1148890979368570627246405889747279896255795,3224900607066152247,23855145107523188956629018233055864467139799453593504117661810767801130336,2079925462714418857428167597409,1845458155434591715297044245854842336182294200108555104883682739804753800343461242,409774027029150937958314949123189754249979975160412465979854560644,20203508518458926348616619165392267,301054408534926234663263629,27499469435827095609436618720316620007629615056227198489265308866630524307,15117993209324040741076105408586438466161276067300696652499048794933449542177011670427,649588160722268966804687043122463388521559901048806841,144237546115405881157261058930033434042,2912005017807334521398783782222978134403772681028484771005901329178087,16897497294856814207460410422799429476399775307983271713766322977886313983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 416141265953811007751060841175567747529372206961933378129283037635526337540330981747431486155432437444425158252463424597184575849960533930648177903474254608008566874478090269482199107227430118364561947339846372084525753954696323881507823231412776091677194924097993697142234850808793725845501488173646248621536072812199926415154592771919372565284922063575323858861668301569472021617554951816464651566680897285310485113194548075433438662078604827079925579901136484337964377170912806876245525431422759512350881184594116646269263970693156159993734273668945967801304617548705259981946705521172995389489794611013511133150022067245413920826487145100926485027063564605515423357608003459369250007501805868353647636707456310797446364024729293358255047520380119160200445284039655953192295494385421019339644723097543026952944886315891896087688205836252998326091521642614023988821231221090694370531879046814604697746920461431317586771781661569665077691345191417623571122277883956604834227287182408498482132662696478221462927391943598222052894850915028646096684285600854523095038933605297892863211546958461648270912107108986678925848860096481269980028705517574283897182370918928764589545139700686724952154495209734383735820082191893415919588937661126139188940268883568412103229477002667144935693752768273569161101307561368082143811158788096540860007460199072069453204462638474323086869101286960371892570165032966592337589960148848039261269399754285867403912671436414609703178113713244441038821456192358712310648720746843647778213803841754536045359323727928932837455793882969548563554422459183050059235679003480678519836328983605797906733062190023825258623040847160874538456913677848851029330180643012924099240001005009770744803187287815972577312608296804390588952359299208667104247446753545106031050418349179500071093022042772391933622602395009808133944828345257430448145623118889950825639927948039714145159174140978417331706934540133008740839177480273555960100581315092990554581213103328339796884188512347506821962193505906318918097624712356370698486337436435554977227966580635225540748182275967282603823087128182947268200950031717436950824756418163877950868207828110525429413294320463555461796312439386237280511085075961516881059207638032811409827935151410140986135168399161123964446009303834543016115873437475948493363175527943876639320729636732684282507134657463271076868391662829634470523342501909047389725836096355094141552019705898658046143678376684341380755770298674744445573378180878059389868288499276388679326657907086183471019758613113688627481599347188174342354722858134912101064775894791717388782862516747566379193325552134239657819634684083412484659988067814514957754439802798036168399706407769062099658370651790219392003547236158265261326883510717693324753557041029640745020694814247208114252353519418629078000027160793431758332781176)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [95713827576443013136130872382163426936,229722176664692030702526073,2505862676308218940559023152763,5517630547238181643953651639193733461260079492198322577033,24849198853471269131309985338637161708388751283826475761600427536910261921,1911565616928488776386426609314,4630248034129551011,3855518929074495142,45200429439982028674172516069639456457431305219308024916221612,18824215531317459691448955432083117,1176158104351267937225403544191090550906544,203564637182889458515782318685073971291540466603221631094456642265228698590911,3477185772706864832,195421349206110650048600119233654622204244030821191716798018502415073743085251,80427705743790164262529622128244432580,301049833021617679476104902,4035434196688150215,355467755611788053734290149233723090165594129227375078278647029458,5296846408818519572557476895239071964442351275917821222611,409775835202420286524904670726090240152731905670543562418060959454,5517510795444204304588956293435287322617356682707595828975,43392059999230147845441241060325112070126432353735469274111750,3367337155091774904431989628679,5296762596449052908140438819713115806523217597026286575371,4125695326173929228,165506410992539550021413004705033789197,2466237713389445674113899208463,3242734684593889040,222468621638926662837903121,2466248598445702087253022088979,370281917996879651430370842960261751085172984164497973308906151725,30992789678530974949919636929093505,15659842680596105442085650321678216,18256308055159443653868521228509067,1911606725867474842851360612237,75534474569311046210652626969423501388938736960494991859031963,18256308063624432968159386298982301,3723878398533872664338930376606,22717170371062338806881139238248351,3033349469416972283296337700701596162105451528982478654289655789559783,2139420337929748923379275767787,70710006835451928619838965426431317882847865938163621249654769,4745411393466381499225613218339084194679558038452523517958977770627059,2139420337929586677237475680245,3260977809439727606,78433863750121253229365445259921334263,80427705743790164262529622129049739258,3733767407458171298334319976443,5397422868256251734134556537559827855622938621,43392599608270752301629999716750831798721831302220479355035647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 71961776203602000567697931021885601163913381121820237697105429249764805933763323689497909171613198691776950517578040157890115952208253822161790855445991007108692312662110108865346132726818863749679223421745598460037160879264015875026177558706896394567418454678295013378416315697896984131322512730919508298752215213954432355370901271708359908607414838980803436564648406130205419483732713247275289218775129778987379564632019243404614829312379043561667412424691329645509703832308074745456879904493958882857271048138817696617340903566785487173357916067991081081937932019865454969650488541389778629349960477265160854733890860429667775240239828663549214137554851286164233261435199782066278417528170362471734630535110023270434594377873342875289239268618439789499070525473494520980400235134876621935052773595612342433968601827097764101889225661596926998305049907061377840960661507639826329184347566851867154901924512171265830540040488060124609133925882234323482573027920023664625770558139913286472684424489706334548800355054820541898721158097717408534484158865884130959899060878659376608924163693522132994475507387633274549788310417086657302743419486130082591012053437960068969023425757851761259935387644258843560005470252427767353229474840775585253459825262369086275070019430315223269633319725682342022604138374700881577491903896314938350113135407248539476069312908910110932158198696901979962508786694224353237337137971538457919952733810828708651290029797067692570599384651219998336741981445032939391614795412661159444131232576899557285111068045854139111658836088003883528908971664922347624201856748095122481125618278050512977110073776049087258203805188387725100065397763971398395430423204239076077602832830522857763565250881893019868549261840470395972278647484025147426206397956742384892296204472592941528763659296352189257265488145627826735796260852768566249702374460969790324456832080302433732188097856680996353925078637325812481798627236299429733093425098185497449467692845477425932643805701880476873479406475890934214254035890971587859656550600884008699907820815093707473037581032782829480999253006365423192216221002948562975922304927362186843278489520542617289725137318050968601369479396737011366350614974978143083969591358822404515308492829517043048797306974124731163984749932571476413429814883200519779772920225144049369862916356040738203654751231621884303535844203695175244906322979749769298080823461568361028787685898697733135722233146307499281734972889921601439447424965682931220400371009375806849282202504892637791143588789334106072926579982604115265942110838598923325646194907956209261762647637979439701436671614824893261622665009643886906763241595812121448099511877934776049470245245089863318038974370992600581589021710200116723073011632107212678323998667109315725850164988520527731951159865230533335740962094486869231774843932505415717881079663803195740951478569969291879794104)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [23855145099294862578356317927573333566991572211146282649280639210925367477,165508845783009060923389862553092301005,309521760131561166825890008,1911591006289756746950906519769,2505891698054629703074910249182,261158970269176840963727583,20203696696234233050613224978686294,2060181287704392399250813886811,409775835202381359427188507004138542966982394376316818952148361599,4610621550635090858853032816558599999403549938616612248579646935212425,23855145105877483507526368871685226087217091869792487978430554633222267308,1845465394097356628001088909149960862962539089903640015097352695027646816598827453,68086389946184550827442841267184858753903351135380854322877704873435944189605756970220165165098869243,409774027372588593884016037979026587728641247540249128555999011327]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11418194936669193497554719448296361337772714612842383643708367248854457765213324715798975997309649911908049830959455637646673152821953417956266090797991515953843252045819325581246548482216202333769767342537299026990062661100369087075482131832507818412326656513104595903078999213374711135480075200342242750264291424201712682725389648677546871747613456812877550719665525730268165245931968059720440177704808337943369490516853826371301058084013047601877186621370449298395227745943346260239473575080905904461235233688168801749834074630449493541142894949185924745925111284226429951801836484758089741036886713033487913217694248559548760957332573255287346790085263125446575358362690632368980739279472073904839503601488946570255584895959269711159285425727758698770702860739688949414832073449448263648087477092081585513515337127664931038881266348563323747401596254448651027184378679126737218790425593552252846350371771823017283543726163255177655451457736954159366809554575646654070386458710012626573921191135988451631289424882801392520063772986092452359090017249062682425088518103088036056315701767508182929854561175854739618263437571113445510145751969114615628271712027853877159476435920870330763626698419473718259556509220220548615152140674276006815799187049437597104130689054492522140467585645502694769683759298951694575997979855981395397285811013579268598415268888168374318048607413064981916222502417000473834562842903923046024552297470766748843761204856466710593906432716422760267445309263620315759449978468387459918864572744927340910054375878163210596037961444747713551531512600246488557515988322377456553262255409314294775145073457945655620896880545488065140748905363133660228730107480707761837937822217841755224081355155284243970680908935603717305283318012612719812987675770832396752034305014476820306551345310652768453810199394952427369915296172895925063220543341042722821525830961813962793754247684736052577149538150209929607465221479701088508559068688478091760886398425495559081634129755906288009458281036519067311013979951136799021644354287422816396787061947876846029515081994509273520073204377039545522638884083473868233621698141041976868190343588299146219986406069177762485981287528102999737677618073318274378551874093577777889682463381758458093690963540941936243344296994897061629532973590177301430692520952656814871160720177045659753603603342785085404300717189625693059379439452505968995325093863223508766588629639110369838123413560768984663051784953584259402673892940434248070287783798236695993914939999391906928843297348768323409354607224642259344577591253206549062211390199790074488725854418094272333895449671992774711109198050919144882080774254716947921414366558127255004722559075192732485250817250697131060809073741345735090683877924076371031750442314053703984157583177353893458350700)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2912005017003767404584511242591985856884264777915051593573043536175645,2535573240645719407059767665192,305894982168248144163709488,229723652836803212342010464,1355848462382493078051862744572649542558335,3033349469416874182623422135381031571420130824143775709833430940558310,1053661210185349227376045365359784155813661285697823721,5296933206669608390130338323956056114736908967441739424747,1350402613336522243860871153350863326159853,90988112011034891508663014865944732387935523578879]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 61890296611176993128842996313866518241979184267766718305261162481876585665243644228181375897636387104910953602370253437980254080598432217035327878794190902035341632306294647588170939970986443160802915653010278939599991026420488769590757170463882200404157351949326167901893420386763456355722951865313478756749638188460620791341719883562224092327918944515892794412894511951888535347500867812083453521263602116972819537089519215974418788788475458064177733468225653445011997519282508714107256120548419999722745339872775077738664876494458542893004698146473067404165001150745093820879997498461003315732381316053897631694640375138003402202740477578177256115157004925807156614839144192987830314763957531995039487715372871563627770602418921769861439271478833197222697393604368683277848360510584275219212094446272806831369546354415725297372550104424736121956640791209471930835704918211006612752697408236422295284786237459344845631713886641298557565691267851571080943144848057692498555426959451737682529778770874626705039020684690908755455608322940366399266285815745685107640426135538269392773281950177301059296170491456257086220569220259475247831708181430355407948100765178946925840168866546696343443512955665697585747677956154712503381225865021215095128042905206836032075002129140852178583780116174842316282957734961915709836148709164344878827441601294750793180659038503599395792828125359070757455376120355326894170211738353247591069362363795366145106656849791755435922804976128838786407508492299889621785101637316715142801599740175730881824459444170198883756880061033652207367947639859969866842827841367649132741005410766202990823056029783077269136586909170406111321644766029605108605180433769368317686731879605016376668220027422428457920477211320212797232989447641952894038170637892045357584332966340466684003705774857051700132191288158860430311261674134514345903717988910062958377529887572968160206802871317159277135471755281737685606882753268007437787570645980534602646954426599835270802300235838352896116034141651701988873392164960445939614167733369342113644163073843920859537766000302423679172365065389479293928835547400835024418364249447195796981547323991303495420223316845945776831954097375198799765211704967392828387378639800881011411396420051240320961735077566163393275564259250292453866097327052675274687047803626345945861274185826360712478016763319425688497617669885433481026989523865669320858234878907385666184888147178362776430496387853626903974015734122735962429340680471287257258116424470917412855716938893607229939035697594976725254790085564248866826649390101270891855300717122696920211162916054577737462460212884819909754961537285546983918096444520217452535821654762517177682578230077600612677282210523899279575042249337990264049207273577170676888313848986011382646034693560617019277029806368990679842159409808225686101906943543277)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [696978715159736629234064511634332235473921,757352350530844814419894590827556395105180134502704143,1660190814201470114645626394241588319361978880570565524111068677590145692833621299,12982297185222831286818415899747643,4630261234711536956,3405119383649789245,14686049306118177408229581032957247,2912005017807309986499967943028168103712149294016966789942304766731661,111413519556885032812683438210516467283133730757527301527706095858423048671956000607217148,92451085660899729915667612388682251447134730167807]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 21928820953024562038121800383478400657388331751244711375625503539856542795075712997439618529291418140164908990475844514889125576037941684029854656215213840615933777778370767936771003048040044060995213526561133816798579885324839406293882815003117704153452706609104270210434181141192102407148916087534723468641431584288231064658422477834201503539196937312913830165528667365023227654259319630867645513074861442362459254325995535191780688821336802178168296405232275666744727456205727654808819573006485175636585520648045543161187393065209764097946561576252495793878420478697528602412855833767618333600354838864064366575964306186290203618990668918809769308305788146734693973901278254987378196871507028087728614692412418045100658028228751039273733375740790052349104973366982753496703793916950541886039804123603510800066787255852947083417874062975727561791210006601674550225063191714423726299642550539762982795268785267886586763882455783112912904318813288527240110020038105228152877190286551266808433256934290532754159863198684953356067968831117299959998918079649180757728336851421925994854515590749356693059857996433911309823009369596291944920705016140479311618050353270173006183604824497893091279818278643665362353565050286881359434743542795909415948141937718801718111256095063121313773928767182210672200439286195995415154577542468029323857507250834998840792210982427960832747454696170552002762265466630579417608344758462692296640549494574472369455880244821777758146518659433530954078805431557123150789510521048202723675347349428178127923304441726012718606105723624380781816917736126322392903999191783098459995163867944149779767941783528486917841492730976168865824680400423426161325007178621255618661462975078157199783601061793721698764818013704067948723057406047629650744665557452296342493878937224986811140001385413026970557691471363299826890288339638025618672214443351652938418439158854101541369950712692475070570457431545629886089782489033433133733267390305146125004515092297077093676814606614476981013454794541101554891172196551299147924901349981753800820039530268265847096819860008461041725760144765757508863596964880404474444005244009204014182505342672590253638313643343639897953597646330872105302024192552571847506783463432040480856160776334945723506804443280530082116933593837473192667520197299843522236905965417030686766824209659949529384327027877115515042068688976246300228557302022102080630745011804930000300132706157902043041621305749937594938302648899589784572862868336501880679341146129044388096882494102161679549108877557983982552583717931113578998510106024944159108618165838663781437323086358883393772604485204695580827147533291581036291850488771371394913559939730867008052714867840346481961951463701411254097307680357059004813097046597669244729930774822920030580862657397652893994749)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1176092962199142284401471802982905891956589,73447415919690078054051573556828511842550845450163,696978715159736631649702163248186678454202,9679617865949661739008601857960670070267586500,696978715159825763332973432498943389476805,649588160722268966804443545244313019871870334699972550,154208947168406564887460705820456658887,373635262074711614731220282691394198776029249002463750092417214387785629837311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1141450854452342780310837148894850139572729039434732148046526586649619014435553328233152450961351380387957122248731831160087145683344895214607637664781319076374737533789963138848437581448373422750660740134031904758354217162037325805502496863687494446070400215707959267592661209280446594839316479688206225621253635556642195771232867954820297291745758100498165537647999327338392004583862813765556163758675023202315800102160667879522918363922766038267727350138605509885916108893913573944910635420593362180666962403146161363206522586082171916897097378539435821180920531359753123238981198959710892874758406747867098416210685392111531227750445972167926881961117847809514003314400476081963095542576806576549480661209358045501896669611393171199783928488472364947212384366830994664876286984190576923134750642106923141886139225495356361024369552088014281950714518225870660465747995912468875755594271919755231815420329365869094001990916619785133567905503769131830704642874959752251567872191322583529948600525936894945164877633515750936116363217816050007066757795330747960912293299904812229162452371618416895216508737632802493216239400337010590048039501151230194911188133501254379001353170148704417390433114815153622403859562841472435683219392739175343885204006149051314612981240422220855797533590049425645160930762746856849225210660426793229453368007034884047033470372989535040171320746690773059920115855048529426666777412459079594097746376378094886823114583212253205085013912485065178677257949466087954127370785846603383594319467110152190873601477972273416780929975155600774066819459506717677703610725179947269635908223219928998656551901090366357977078791813055542116787117379040382336168638706926793448444645720687954105916905771915719293494792921337732334128624541538360507353772271871249856174600680917148753935967032845609531140804626916067112594998815148278728012087349195035136939271318575893201134444259984036120823394142796921553752892308415862316266319539337575379506581555400226527176885188563046740434259577329440967327831182295798879204203654237083154382893902113198117575708118950845376881905045171468503127714383013073734675169430717562895985782262999910777474941702621593272364267560651726140538845822284591820997987691724856949923945530300413047509861573525938519208488584237604324387652789606266814148837991405393866306633137665659761536320084356251793701862705023084240859219310764702435791024682758903074386778817737666924120389005285309145654652079912313373303913661802919197770309939289878042867612695150459174290464595631901330714145476524912373774964935199869553239554182973102712843046385380247657097628110225911509872480157176522090589282742836925662036625711787260963730378860479041818196501975259567716222421969128966139717956217807251164903835011000567073)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [5517633535277922159051535612160533605960089481856321628171,1393966071031929546616231770352971366574095,562820013505260114606083107486075711323154999097602787002357852176,3387150241382492785279350122533,4486062470865823800,551988664084538,8965748991699265544256835377784489733813086369,43593123530927734154552623057651162182485634122980237712337219,357114867989888897178910110281200775060972517657268630793851709775,23965573108310805460767681740506686484990744226056836521839536227278432767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 61579005943653862608679187866251198349792991342315281220572982826560633149132544137340156722757611610324121894006072854653305893464811238347304396801611408260222678251688940040004442051608444747711561072998551526907736734442331219462207812248225700487018209888784743029183907294741553472686593179891393470869915946708885987694641271357107302346529304921744169169412601595927781344646675433517860376698419636505798499216274886407124272831430128714752430237224272269774959457545436368248863391772791346837731344891076756933629975535255980446651190352426896579740736136364404368369673909051042217638982389241444952768101894740123172554043175935920199591820499056824763972970815760025475440561559372748297087811843470812676162489044595394231371398594937871508076302298836790166687375787040133179845002936065841546287817328448601260560425738085958885169454165423206513905903654347476446256201073687844468829693591930304328970861936993586059248659538751733711940660462837969493214879800107345396639778248713121257272736989988941900678744012102380758786752864066677537996110417512133997011321229104578258879991610278236362989349895228372624330442223287714277736976685047409187879298266553496855867868857256637507415956497372755690180211490940583568698100862592387434109113917454508083442104189371565485308627878785449657246361741665037373955542689567982636032567420144951854180856644655714225015505700030274232881479998008808501122260045591861108687870292336670214766478766852959961999668589855067931869006772668313126676338736802072479555156630410982743599155617582331933998046961039097846373378143044075508803018388355116089669587747364598014257981830112212018605287448005639379707161317588196262022558995803317436093248861050905075306619653326297484865543948482805586220040584903156236514489661285861160642254450228312191034513198863329992636211868952656967366857264166569433975849289345137487827601340442691068193088445586027993687116568483043807016840157176820679598415758047997858515045500127402122937144192654479148679414497093321277462105752351754392877765865129102919902903521780592125150861462024485652539749374256457141392255938060566234996005779085811675730880053994586768269771088243400515497339571796318570899856958765900936493821061409898908464869649111539656285650894844941545333104047760803668945277855188704986292227491355673448976466713779708505522998945086980522674136902253342950956309978910294332656127003249771664776956055484530171175306854677883977538271354847042368536159673996592324428946546573127817265676133477993216944202932894213950106639347700801136606527334238613444633400408992970670260223376488438566898031370676172053187880611220477359351283565886479634127768831241205493937078726062183940470157568296900888487591357318717)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [305886717450398385488669247,149551131822981004829032311655056976448,137391190251800326725427286264177606050861457386068,3405132584231774805,77102120378954672049159698714953165399,272040189260608449105832581,4630248025539619487,20203191567123685623123961422195361,301054408372735060392061602,3367340786149004507199608335011,2047364698541441415170712255066095569480356,205376111140952779020607747143664020138,309522350157060982103780013,18580598800043134302099011254790838,2466237714718043650172706368184,78927913255229049134771923264818674202238330776279,35274390528624593087192,2535609512109908829257280137948,4323721752277723869,85080409565408419409273415886410099518,3723878398533872664343494798143,3723869935315049426208776006465,2525669720331436369244125244226,85080409565408419114035370538346457923,111411505988,16815404409903687393688016553646282997443996492,5296882324124595359375883168430997454907450751030984354736,19960169131705718057456368527977404,45200429374126763111780963544030235088406275620207822681811954,3033349469417855099503464745568341531452355614609772112977541385038846,2525689064472841890603593149439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1594739658242446215742876816980617683977425177379098805106370641496049189632553623874130902098683066387788736966524958873334289608436274237751340238143459601122947748471052846711639454698014993582373240897628997563587085963005878118885378914122439108124266345586743422584443581946382906335403410875748213027085880185499403207255601931701969770770286712807556550309836244884858806189968570206295263235853242493291461056193869195338055736806222201057532619439352926049781020108000767828233594200789270787401988863041042887726995473152513969096725865908569110593379615001304199559323489701464299468020432512977259520274031262289974678232468698678937246764359437127989508408540271126405011347798224374849088093172342318483254261586665497973647352610122989499080770755221800440159148208547074370907072172290491107965909487601220953846260768072250079257114733629880344401371343666281233266950918629489828692875164220258451924432056628974094029270255915558957663355139751843208811942710392978679250712895254346924439188138961940464762867208191153138138928264158861312991890123602373932838920276163320407859206607890286605008537096263116796514025002548451570961819165916524601589002405057513729719904073792288311670327022487061451298253800995722036054080714266980826902043160768857257415490440587830379937353627966196635012494918224507208492811865980661552683106193729411824927724930997474163772829378272413015518470067321303859561059584361262753565164923232297541746026299333799213253417807559605270692315269144469099562130143935749999569758435747191793269903392453325139671916194287973099812656747583138501500484141050260212531611322774012495951287666981000621387788130349136782689389406876808824073201890219897431935520928092524914675789757044809004174783380297603560541673749282344915739778970392294671388617748820136040099311833803743372504797540209909644076402552923725640618961939501603698000667776127022697267000008648755004577265630808187794343094880042037199321435649297324172927338989993809055540936931625630446426398207673153514565118473569763953280170806875368914322543272312333430702975405701999176140515753029310767493057221229360046077468695079920357540576297351568335656043461613567874282651016337592173995526604379252327078174154895158030848525345911538494923149671487090682440066578711751869761283886064517995821291342926767180152576989940301186504381644688423527364685256971794816038048043687443876934774920430424728572827158929286619799790440432182960060271836569168860367442940798574586268254759307172712029528940286097145808309234344121599075457709849575299970767159488430398537703081099381037708791398915284457731926109229044896410794360066236424205610671500340617278171092339540357317300448616009612019304704990140653961360913501548557766377620509347951034357979480314151932668653658456764474662922516068069754734628370454455613)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [696978715159825771800767786939062705335391,85080409565396328822569380934452915297,3405119387944758451,3367343204000643734258934492346,646577465208299740494908969889184116446217810959576330,3367337155829680722565669727507,2466237714718043645774659857699,301058541290275644221697321,33945288105427861024043,5296906269367421361646101250789700357074878361440878767436,461828554846755164491033935,104447594154130946354173975742054124786001957217996453700939930969728527596845563012885859,305894982708768070848752998,16897470331618132845689956947218478666430910638329637588449307421831245178,253902021222753659859348859,464033369763196,261150115777978264850509182,5296762596814338956567452967103141391051701839906224647641,227301668694507496554769882,43392059999229417005261669897283849332086423625713607262776831]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 881750766863555528509537172383639920963084350203477056128879065008271301771012447077903025071918848419635252690697462398011416671215159171678402302982710399539726912882459453696818673018811419020793960065395459759596484775369357525279319744068074364464486440716918582376122284312102639568311664238642809508383074885484396245877730913644349050437517325421214884728714690570489404487923194329666874482990663353184227934530707610428971592286260813519519015203500002884443927761848967449288355530170866497963233730124649789288981501504866465712044262291877665491152920121478198074994017211963421971893193482451511087198162229229511967442325734584452050020759213802480287824699278858716471281870407946928623673582736478822368516529238329017997057299285328538069738137599021483577410469465193971384179436267012597453635957409768133178777474595442082380787776902122688965354936305938865205918108658230355171120919473448641016502425662606807448344067691516529481852449914068100387286730980204907785809659210019211853542473948493468860494717207234613854771014882653246513219039802861962844620567181644060737167516265434961620236378744081211050924136778272113458505004111198632062230269374320908911723384574259354541114991201281382752668875269431967382182758041596231083125881820420022615524610120693009699646978294966256002817608512349202638841218730412927792800830676450395083746052420343513284748172246424718925784609805779293315217953089889577601225120587904612600460972297058975714833004491805643831522371243130934185513864399523571183551794496758082794294724344579037305881309403679400445768043991252047745577060160706817369430245310720336042549914911812489664226119714787378681415544406011668826875718463108334720828992548474626038509780682789997274640754590961259398103269354065250149852462209231427288852717177600892825911799656081399776501959316807220578910571252034209400080761343925615103697163758961136332139742701641313071842290583664956723815915671813231688411615655910965271582465427839920749991494179508988387775567919888547905294105149905391432398937737170718776272395352085830334485163196301830166780339089705063016974853870999065020234467967329101003180976067907707926668688452316618137633381208683542795914147775502108715765764111640290262069983303641688921269961104381196154633099675979757890507296273626019288107808585744453775522818030865152858694718081438746337411947146811068315617926078426894099190138253875733174769255579867379947969005513075413132593470278078266451786397183261237880453305413483363549497154526394665602098223213548911998287525288990245981677075412700549350724180121326971031402516330872682006628358344141354291617649783019652228097081177980437780519228997556010328384903785885606528240955193045922963659929666467022447060499237520503092308241590396818312959858981417542959989945157589226210596861)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [78927913233431701330636480804139276249407814807107,6081588883621233668424810390873851989048217809138651147958,4596934219018193028867612778702668116247572810725892813493902717923011,11641860220849195981655619964415341975393283803,15659604967093457588403105756786398,6081588898236428447695427817895832601957229192590024421220,2844602092073182847194585150544457925245329941172442017645,253902021276796855387795313,17007965677970968462213601360923599546060097605246023828263869757222203270,13600283119178629578942636362452088337650171476369761663614738384101397900878982328244,111910842548698504179113504832290211739648427737313692971023825277514166317813943029116918,75531605722682536516940241486861942481434011945646355296038911]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 16295968291441075450181688398508700505795239560070162227852610592253816103417256032116374513707263352258309081129355798087598352922557690817172078120072782046809934103520301714067645549570840097499374010711700110946417075901816940798702031996006710859299890136656084418255814197120152709477324554262343229062096061451877424492085424103489094652098918704552625848417144628489393859041318302979967204040634672159448971301531957440357354490949446010971084444358265154895165412401186614012913867410388475501025218250258889423532798858196983804914652847288878206436429460718584822294787435272978882020960354151536967722760243552712115512244549760401285482275750630411092560301682784786791236634033824175736486840665865956727077279223421994252367157259233129519809301564494647503877155525554609399185012534411899693725838652573846329721121554427408770845918547920604391555022606587366603214118079269207757352965093335887343576339259309658203624488392247235204641508392025066018201739351580235918876429927519512393616894443127552212414516045517154479890861913749188718619095204450228075485736101475364947851737174569047222433977235245547470658022363729546814248882392993178207130289563708825336199105741088200908781708062303635078763324596044763958070866650294686104927558809310656765325249358274486566454489262051679343756584805049450925769065043701769719969367060153059466910322036422591448703753066334447336714154908451196450513838305664447301299732341381115094775235163869022309503555776902699220035191750281090069817301773783625442453422707701698139299187456974288303716058579194498791737836268104112660922258984657336682490571836783275420179542189143690501726682132802014764516385095908036396736689778858207693158962856265964305904429443557323563517121484697646481918231881781345362112172145476774976656613156392124319568525208001212374874969506578896732963842993410909732327669732658117627705310111295775221505056086399566880179045842865333476223688082661894073017576127466919129595461006584483359347196485782418729857843473265590679460830894833748545011108340429912832077286926453480416155759240898381990175484472652600437462849407605263221387603346629760283255107427249230197290339837226684086988027918063089057021314736728124803380304226454996649936891913266046804198418053607821973963234701005400879470842125752832041352580180664623636237706856591728911436770122152420186529140495482341642231586244330693321252895833844737648447204100472440982964747157428964313794963792161210401226239257845637675646508910394419729330255702846971591370389222501775284097274605676491995245295374522984214867026301588865533830464965585648759770789065783557785057208472877586659601496549453707605779674066238617472086636180942758738712187726793804076503182430244354532590825)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [742381455519990435845990523790443800675889982239584351,276877220307995825177276519,2228553227175755047148752351381,308309292032635029942907030,2047288275071379202564536148503400390865127,276872497293144161027928352,213350911158652800849216742856032137529,4540037459091304763,742381455520175570058008652833812220060170711579406746,15057284806440882374234999285631810204647222651090931060546987561595851002615821414911]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 323245764449665499337018846375368856542271227576680089252112954013370822840788922124204136368257078582929027529643266496811464526566279564625831984255628564763190148350545360291648731940163478699963642791397990849995636817190609809812583710093938220690841962600363002025636271777887296301053268267510525898787198705867560181301080078730913067053676780948859396452889933478018465499978116076233738869939643628821076054006155818170866396904548098682732371779795040267763581231839411374687456873789300240740235672810380601525652797365045872447827338443386598708952585724061327896365735218930603898153580567902012133242016049434006034726955555871573927826492231138280821907120632234053358649993618245565045199841016195465625471628463104425499105317003054114430940066147594160700827313649865709221506931367152051993005854147765939389263041202184813051191706542279196811967189500517752297200715042231370687922561071806197795893897246416788633041403981228904542550302627812478521908684279604794587079955117415802997217198129812789279136351373114166301624483601863816431533700220176183780582358436602884382819547919501904691820848163856870932686613149718725411936282109318956731819751489537846346786469240493017629153573791944556893049163685443659182410755058718250579830265432663280391668665233827757906970849248855482136553025789253172212089756277892567952559441617664666973254898791627315557465796315491826641371581232886059776490812675893445116386839482876536880370716854308239758854734002259069037169623031585372746245730207667071496037301215117203183635954785388209246106066692088224286293179141813941059498671357860132676361741896860942391420346531053369458153189757716402406812827040041114835725896380848994980343153732443534582985774031700644948955975361075160953090438129932080857012460596508248476120403136620595047315353189373512304500739611743231850103236448868326577489532269115487087030713363081357911446455563082639605494374242488173049986526241684610833037235541343146295265124609749511457435359074312543426535880662012726099049680988759522816208440016636283245342568518333547134844485135247712009678937414482830134071961059527467256936452022802665600861354529140200117681895588269273176521080884063707736585848217864883210055792529547697793906247723927059028765744875743025917735048479705604304960410000920439148897150882384838399856120864359893352451778848220881819177734938707425449102154846392322642777932546644393271839151165760254929356592265447494604738720163768533922582599816872044458380598674219921815408386496076401436247372916590854431111649897064899587987123370260187719976612495154828863595334608791368879714596414302268416366369807160656862584472009087082062908244087627047753184253754905939029404749455278582452849524900786008967368149501)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4630248007016657420,4485992089236025908,2466271568036058467073384297014,165507141783267514213567019254441718331,36749247195020614611557,301050276302176912354685543,9634755014101572033456661274296632803542086568,80427705743796209186721612236208452521,2525669720921750189614031713194,1377625204962054981138424988636404317828017,3981527350535795634,146892432085930503468685570847589282749,102823146430,168167706273830821572112055185643942852,541818489569212424795082836101162848939934513656247252,295012731600610368238531542,305894244658814945802499032,2900654636356613082,5709649634590590935470316698503629279748207581,102310288865223333142791580057097887850060895663070,308313424697861878548542431,309521317409670403855234016,3369037809536087009,2179001774795568617424693638114,9817835178638213564422841539638246,20528235079903912113953252200723434,309518217924320462598321132,37783490024808610935790,4053593749522494447,14273702050593753562630510110038016508325540851,2535607091159018465829089358839,4486128434318423033,10884026937243248534600095947478644943449502719]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 545010881053247949756539094739452767247677865372731888275983795194848641736015446700463270810260592067128058586827249382682405766274664765639417086561525535861323267958528612907336805132261860359652101815522879421106168130246996190503086285077478077324243336451835395661453514700869792344446519955839506261249541707164042268830188634438159001667726603340336267822743892924164826615559559738828493448199118422415471169133918189359502204287860750886949814690938819827776251374304763695451521862178044817265377593079490645817684730556357401930460241083480393169804079077295531787639499078939876082818850891203751698803756433813333070942737405326299539362234907600984919104386044713082338430378604473352764792601746315365641945327235178280539746152115929795855657261525028456466639329331141727271802789184984175643454470624206841749288623990683934623568741999072435885050827979094751177235742015185350704580817382907888738522075928455220697952911838500225261991708700611570945269091594390198437541920690827733179905482460661404375077977723073055606847067472256885932930984634735411293072499802421792320600776665442273189808236676942882469412070160172753198261464283833725927092863442263265649312569048111699225366952568727107868789051890930629535757856363192104569993631595964542070969868109465536031693824369343691722944086888814066537432543228697961220411864129751188519193544414668650252559522131494241492476129191991571752564255192946654856765302162957580642633429009290872209919412690936413644626601234912370066206384195923754215336183719593899717783704957548923915905235875684136016631517894293544895138708724497884976707136065628985621056265806685578470317067108213622516870607525462872538971079349455033450290741829483070573991144445910413203724386638332021894344138606164633049776730774426754931878124058986543120155164138156928943829403198610839729985142629478510413184126434164656313947980165611181812319689984612080746984863564431517938503656978452836302644435125851250396640381684887343600976453302541906032603331396877086514559723584265700830273495502489136775039324299658826358092048888003758284569089788742590086321968719294334585355461820473780923123521062285421620672184225985126888117102480666033800353206378216475246028088149987968097954967186323509946683004807176861089441660046166473571151418730466834036663178688722682370629314406804987976525860076777779471479557927873815063746889026714796728029225426000228120009845544060169887942869855353509591374511206996325763146612762218116624322301808871099071097783055804028015073678004227709979498369451560232945850728734150691262476694411071768940258176500442233852887380391041123807270250786919150712355987953223000933864727145680986031609447199009138645887080206900593672917621140350547383126313129443792219292369769134386448795687081128506652535308368)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [30992789678531565876357098164433920,1393964077190173596047091837218573157544963,291385068013400438760289284,2535573241531163122596215534597,2535609509748473419240485958662,3367337155829698741366789125127,2535609509748473419229479875593,37635573774458804384779,251480184870609704674931731,37635663831053085717524,20771713134087215055784415351223319,27747505066844585657975377033475096,27748544965491805048157392490771481,302259497341747723753042970,2476109802223597352983478252571,3098698659208016963,37340551996411657499718,51428270743479997838819843187676236007865879743506146632545380,35274444571820121535589,30506011840789485334737851785163976,30505942510102213317329964324631753,93182014847413144921381361960551468475397110904162,233350872963221952719140196,2738401902590604645,102822360422,696982703330798934589699265315005591991656,15165884363526664913933218418854405305583416686,50825227534324406220150391120935689003788200188909501614274002,92815211945321932412216651545254228928077947876820,416362674981504597160967707773376828392235200683316639073873573375]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 44726568765679630544473182694957368699517734833377701413342985913553160126154391832585563172529347311446289407135334745455419024293962549790179801536608036699342493024929228777694354186873968829026406093362809105515067862227834247856021394186665897604715837410213744606398554565375287652203273583416876933961702632281610301213243387772862053416201787824089274817330484784167900580304653308079454660243806361518180669701469870703387851724403592923970695449152158966702717059976882465022193584982179099230299959982717353196509556208883546201158170880112896000514231618998625248853446549903458371070431885173682630494635903518311759669501254620405543184055837391987144057726992728911073893640162077861012367846120024669765542431378069403345789277496753447841787305092910971645017440587643589415197710783143997200600536173554464676145269699718027871548454514906657381765992053721880615695955626037856304963712789706901981284241702708864119453230129860365603068942935362242290757828672504672487063036592468065069399418870689828806688550495293385354553821959883588698238313686074352770952806935278052347153859741596084149244930102902126659131999876313043235212462879150791065384510999010070513384916770074235079059474704734699232892307374354968532548537609232453450073147005532858302350195883665269073281470347526829328820910197546276898210539080283239686012735078368514833003341653377646201809300670407439292087022731602032045593132955709650684776546661957510738509499742069535418381674417447282889042729858221975565665817266585538879614588365499979636460723173250972115497847444362712383451192683248757072986871769331911787346430736801259348241551923034474303616389029573282038328264518387598668576164626019778509474454260431724687783126127786144505786135580914768487971213505615919264597062121592735696089678813017755457342973762308726576873827052561544444337805062657269927145443640944276779862425254740497739115334362239184888128917477803362278314488337305349103208254330047984497236272578544354171173180429488815784449464325157533429458989397718773721566798645542169856059594534707567061449596722808514993695092900766310093584414289508200445102026448272953725963922453364685046161643187425184728918638657908912301329424038134778139931491223135217925257900284694992968553304767951536597606341961447944361305532854037855688793712680122207379622673730535930465723298599739575287504561849579961110844640157798867192838408447565518322790718511768848821519494272213122069069306515950950094684745635390331298326982990248875044413683806658541386556222749907959051092830056758804141601875057146783240525525122322583476737346021628677351693636277030505078435200713908590490732508954444063973923908802939622285786917522100344457344304134055096823992611755946981968745693955726498906081622303459703446564611717965320865511635210522146012973625258794749892347545280603313267166619504430)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28558890615315806407443396011275781,4269801720039978572,28558900526089675608296515823449677,4558164054496523857,20771653705711036570010122649646677,6204251407998584743670701797503230607522990334853284804457,20771653708129330787032541903140716,302259497341730100159821683,3098610698277533556,3410823282572517779086989105881762406823430384668066346465530875623309,11419337388782780924555013006094598384135026581,8544979005248924822616757522509817045500007856587675698635198997544337102764719401885194366105523,229802868544628508832418645508115562499399086813868439625248468565846382524415]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8744010242693625224859777616387123406693305185445896547842588017256972795190521215958738597894817785394222897817941209089650254392262805021697521418595114705000433938304728553202432634938539801916767679556549875864774625465200827980839137975247758750763064838859845486595178524893151914381107510955688137516243834052426826689882437914307024827761997185990067626206385825205000287897682564025830049141723678605766606573080088342337042603725015100353299089967626339067910555745377590621745554580812349611722443911986016511763578469076361366974265522540953715747571639571299015708678008576107609847170469797403063621823217189788804231997213009252339781828630418204691926117449986211840607865150736382886238833752276809083455341267469574506003165529895128868621107121485929338512709497825270670610336636929301359891295024314388625312954100112501299837634471023894248409066003242499191198228672059093902819846623238676374963457551666963500470907196850017764251358916886744787017278033957053407989589589930912526620015264736510234967838279795479429869230231906969163957882366051781747056753016487126865322912968496495561307976957287497708112501988908168697705559204041269511794776755176136886359205009937952636667091569622497369347032363881946565810968176595733373056628690081646124465622794075707516095424096558747848734142987934530658862451630280194676813404365056383492418521467393408918628840641135585266450066107611790242198883096825644191362618073754030607839078403575941959422872511250330007848059311354944214044631169254418555523123702306808381949405919937025404301786342438929940259002716880921903205384468930302242297940365321373623466182485436191838817376670463801346904147857840793417748802353702108549712087586261171069342963182196320889947203184704658237155832474691962233460298501472874214262760928327909928846978290846674412866296110176796293753381061867665499382259506002460785253340657474589135902112338791243726351504347978812201483185948358025619054810682525381194456409686715547740516627869078386416719959432649667865400789155431282567107924618976909314444297971187936432659669464497657700562782028187232307893444645878610105148777107192024117809455440897857339963634844670336715685888434719250521052335899875909681600471615050934949234460815437564217795413503705911898158009551971542201145008358645307589348464954541688716252192945346849201388012048872705568052564367707377456166175214832852306683912291075488243659651394881095197482016349083997538740449440262355336251758919212391565875242064067294444163227067064068178530020597331815918659258716200612111040983690609846790735463439386700373867271142932072955491998201076885181896874480277399745113860844525781893783998926994420046001424911928283647408513656972950639718442563907781210998175952954912428186478635452803613506990527134220782352144717649)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [22717170354137377332263135310559257,22717170371062338806881139238254690,301058983327531287866423401,1393964741804221002479084519859043618011246,3387157494051966750919270119535,3152895787706759281,302259497341747719458076909,512428528089334,163513948826715592325604758328233834747,2535609513438380744113234327807,28558900526089675608296530587433218,30992789678531565876357098969741571,696978715159895100070040429053114183596292,4594223630059452678,4269832506096924935,4288379048182891878979671701768,3496097423040248503044232198409,421299992220591011485236829249153744055364961026526200077651982602,28559821553482445796155185553193229,27747218134252147849487,3387150244924393752633693911313,265991427100954327112661267,9634553546335373593821692861086567546180778260,3723877190198438995841274099989,261155133526670056931211542,2139353838155034741221621414168,696978715159865368954259233132682360174873,2535609513438380717723344648474,3477168185889274139,2179007819424666690570567661852,85080409565396324099464226353736988958,696978715159895089184099233395771970304287,2525689064472805861821340203297,11374605215990840502853075196988386215732066595,11374757677120599552782202140306135726736456033,2535609513880561791650951248263,2535609513438380735317409577355,308313424697795897379830166,295012731618618159744039319,763347065942240670118248600610500101903948392312256945,20690563677750319049715484291545526,7847143499223153727892851269116327633774158568056746424759,3525801946881099906468214356408,169497097608502023959865783904670235072,1897368297558605621662792551466928143128266072430539178897678846966970758202014204,1393966072005653600081541457000117219277311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 9379939199978230660704991290157794784209155857585731051605875118722652487111704860484309300622267243939012867965234811319420986800513733420434521597226209813410038772683686275094351433695782186742760865292930834504102368545950570830863201992217305495582866040009863329377601378695123980961535540310213168449635687485293921546361958994280062403334697422624342246635405219031596810399788979226248528935596876505012033089648659574222833079958108486720502096416108183530832217414681925945186933488782306647826172909405742733047526479730265695539650743597750854463382034088862965846567257821970720276763382630358392935213691963562721639499073127113537492328248924598518625094126790811763807018029495492883746475824893877383086857399230946653630952623851958523758238447179675165198611662846222132514469161054311815642176546854398029479466564616472355018542347309449464091883960502811527738964036735980838564886924059425541599503338939817428051686630093649636252819017983221252945557475642890684668047288073683851243495491458197314869791663562706188994800560309983952884236737404858516678007045800246653036175610614836553548872792586720785728927145786520674843023668930389456008476026325017493340850320403728728814953814062379930915235254307055845280785741229459373268359169644757380849819953052146769414135151341790251856006696910501843512145618493476445725459089924733741129171674691133263651982786586597107291036914124315752436953616517140547196016280507171512541382640615329335714866444652556278294144206083796768439549402545104343786060910237829881167682678900715924766179876717342114778886585373305578330194974071980385287324137260232066088236454686478674558994011401346922890419290158234954903206577626605793823804770179498148032403472893128979558439560639634331002788266897545819047109526898916893647962591909852039144074990299729372522110431635282924517126543978531358710714988064251961719970569193376112495121470700449226506497294228093875382375130989608470994026659940200927803820523836470849266740853012809706662220678380746064752054076043479228618735821998463966065313148600133277002383912831593633623996953961923470173889721963237596188602113168480496833741736298963850215108327314055942985446415241921904925198698359991594280344697211444867008018808787673717955188756080311290787475872974837196414365532606762801259713271251812548992880901072671465795859663907232019991177682637836669772501850843157261070862518866629711349162487954305880078010828509989480618772175995591308135261816841252758565917268495809029275478259736240049920678152280723151018750853495303354442600805706315889158049701671032194249457062887645295688369776514641648327731282201670754556537321909765695870787747456836078651920600005043489724945810673984057893742370057961042384623852395557100999288210588824826107064644070286241696475686219851561773780726858951770075518004209743710197508796272915777107488211280049002093928942141681793777291776068957698582458975848793449289993606536)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3377255186353266526451082476131,2535609513881156660471224089191,35274444560822589340265,3723878398533872664346716027498,309520579431803472500275820,37635916076618324097648,37635916048028336601715,3260969004756777588,295005056854177621121874556,37635663806857926163096,37635807867068273146521,6277865081356184566142751337950961747344009166211897375417,1393966071762452872272037522319671197088516,20771713134083672740419935598295814,1393966071762383533127007692584784856627978,93182014782075604481597693613146440866803348585282,36011359356102146702155,2228553225847157128276899806028,1388501613280131897320932553352704697350995,2535592584787088904004961876820,93180765929396965399372434329674339281044310211415,169494825839859850747184156176257071969,6253312218858122509519901217297904150378662527566323301220,20771713103860527412232169717480297,20771713129248412454085742837119851,167500658317455234326323104178776980342,28162468529840539347885588809065448796788869973866982277778283316339981192,2525686645587860659281306336139,2525686645587860679074663119756,27585225991437814779633172836826017,27585225991437814761618774327344034,170161873994446093104884662605880507303,26611551472499923318391359467469741,11374605215989866659952534544913617235686865842,51428270728506547162990432587250356109851484654542592227326972,35569538438201992592381,37635880019229707385855]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 6694755618069945608139150212953273098722997188377611899753610055328673999935981174291201334381149437206181273409283286949349699921558908489869070419362953094894575219376119552184333082294737374672487078614369493754185667646732117787308380982642765407138234986120404357921278309864958975061167277390496160537742410714696741859017483487228634240758158034001238122749610829767083701575560896847315386443703717324680915156189147172716191343452971780111258847439990909939262166621672578583666351349731988659335818476303634516817509168807731158908440466440310988867547826611145770507382675811105707256194026205243418227316507940607536394005713921409282898406830088403797040929080090874172547408649358186880516067903329864469160179492251558745306115290854355763121786790147834514929700066379435785668865313955037056519186205939057920688855282750364387544454195900435700986252936837676258375328021661349882610577274394657293492085400187282452368290365589899228745899649930881928257178052572544471804957641325407142668609594956749242216381246414534150799495610869032546332536012578404126917433444702314972660223957278006372678323582007321832036752415251346022366005235801715174414796963971825848416380880445343626112839298060175130385386233138700017730420679201001873252575701860978531311251444393379640855645115117918624093435105395817689604447612720898946771370113813347564332034438389115626040678101408673208054574100756024449992639572226796222808038441106057438062328088336802654214434655424145726440937747774506725217367777668237565100219294954485478259912481172576773344740644388784438510923346498426322395301525897039005872395321353683410465637792486664749919158037092550061871451601861525664170674886526168489861342640647836398186272150347434743130828400410005462735115519372675151835327946048714337056751692705440913891015001341911496497379275791652604186754238877281226615554629802658626990463648975315413525690031149799283764994394057264056484239101723934876814601942915341809547218192582134290183736191302313808779572978839895289911695985714386547791405566556660692637472351223382129720404859570408858336010151780632156042591570125901054224758386909788690766317613114759697928901867258180418641782736663426853079022262531110596894256103146782246565627538512483793886434904960134792851287469484184034395966795625105865025475470726058086471362560032294911399634881942874066932380445339056653696565120029905977169354985530816947326173699075065167454708374325557849157820030947182211573934047526395732129287903635487457239272126507722922690609966068871513557038009949773792261460161017244340041578137534534551088253898138002342443375798311758811058255481030988733267709822831632532870713271831934559229756087628552081768953964817154197233934830272995322561823873277525982279286503077757435128263644607943325182019159996320394238121856600299257798689946901812305574900197086)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3333000207026240517,295011697790203145453452297,763336834181344149627539634761394137677248684500368597,4594197233455873238,6253255345615578711077784915270684091834895671011789946074,162181069709958823165982806009686146427,2416724947079145512409830964613,6277865079163396843243684284651780761499145658282490904013,2535609512847940792173610352080,170161873717110042143558576968635268565,170161873717110042143486514976281902559,3333061792829816288,10705659087943738859474778786023672109449788901,50624433859556758559681953604928347949332655822490193699552759,37635699906023689305593,28162495481559081208217510098706171803704851771371562555580892279762468351]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 250205189949175246056836406977010114703681199555835003806342417022859051600694511603863591165609943116834243830563494547605943587683867340551602552486176259242517956957204702530588554357622511591304693297964942256704008785044543074196579259844357003282840825361105963585653837831312545583550078417885560230292196773106847581710958091382039158123073809512937241668688075772115419885341647557624641756956579916500302229960682688627417301171162068170868157685369110662248393750562527498786521576266117808623857571882621570682824663177935025885054227917089242599967365708409287839603611466926142245026134160070230220650706494006657302625662216587006597793003318745232644178070923604663112467820532741570661879783116345171747214206092770006113396613194179263923108423229411891431603725310539474944045928858273750221114934118047335170826064517161658923648983420891346218392349372172450296529644147475771077337497975142010788363634831766153727731404276259361458797431557408243248703725026460395473770989801694028872412799302068506821670813168789409220043942258356717315909992723294520475684877780309623344379718499171965317299902801378352573309292987421652787222282934610701028181739503858352577423538707653841524335002172196353261304750016887452240477326719700113750334983525193324363513289911132803674484791257273780008438992338917372228147227720534177459844876927911794645698063670019427698472345653654567764538226500548797897847231559685495393872651097315933114142191896502904923860278475499085423935193260677923912466985389716841194140007990103196789946086517686182713317469913189062310033398646603924713000148827822128113971557212132788713420075077726813798008589082294256259802041574843604477267689278717226030076738475986572316139753965442139271829108327725576860784128846127625714313612290261870286528538402534672465412632083571101375629217104954855556931514180796649141711420960550454317707925779312913093176850987197889239691783672124108660195195681814630452992756715351952679323552242269742142621654921106536240883918787904744969040152984823863079059110067580541335567266779436768692265303295703473576581470156960121077842464438970062006767556659681921959566270440170904414622577527336297236087056161484729026839370549019103821195485459647776288861381915463172316727601244958179256231954042111143938904315985881387979067054194490848578686117756277214552595611588757660313890044320644674974317087410902866897026016743530379628727164950886020666891587097330551126625752168334902871702674671591301454225693628493248295840448168284325314351893430262965144277778913812387076515303933630536069729789197683866099071934918584160910228935548939015419396146024849107747020952156170552743842850529750165036330664960493350401070094553048555140310079903044548882424703388500422073215559448104971311080391071499774)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2738454672705371775,6277865072220862521832582220350543155931073451779168583302,22717160465124172884609681695850119,28883300214535773545686455465164424,3367337157157936372267916508809,309521760077484973330579083,766340951198835757054367650785038314192773222118899344,294999742732520198994542260,295012141214655439283830453,2416677796463207175065404620471,26713858069393739005626,2179001774795802811204803116809,2254113484646190218856530814700524784467725,6253294259926002987339646063424359496435658479568228106070,2047282292328552606456527005912323101605728,308309292032646025866493795,33797804233626825146233,21842746550680366235517,3621195402294607753,151275633902030752675455999084204353666122770956173,5608088558241546098524855614567181129397234748361561436493105735057401,205912462635410557174176806957906709789349265437416126298379484538432462328841962357178367]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 79410540575457967808375192078670076281244677492236215257739127333669071584443026651800515280233639852248848371986147232959602393750018673384127100203563892837443747625886009638386852863961960172084086483363110180450760031212484315147976536165829814889339684362368563730972702863285171556636070829461937596979490034462580460211072494626912315208040307249017141003940153730532278850821718556543659070354722373956159026963699555777324069362218293468447832711124662584648861557677082033227064949893578934753095848771988716483816511502308263278605995721096322074723838041130558560738609674090574532219898253820784440039909057761349498655890316312478725682173782840903121658617602498807873651658042291828323377766946859777506529139624952228608461572219819498206819202218237485477573406974267566440379324693478701541467326693028014652501161528547452925729467563449514854641480639043518873325466718059295504765462827905300441933465368270392584859606851366599442942052055630020140648417173654532942589881339442186536071038263461555745020826342298263231026482557031845916799861227486604497414352091975598968723206895205715502052764046261247315476916263193836932479496919521507793303819675738917595297037259057942263525435141428343082296033588444264423928372573508821641074059797110104050981162288709246080915808938879401200720284892691745150549032391113605256294432099724227954684891447396024971906762019681092093711778651032277355053388396653959959015566186745668912355603128119279438007898976175458391990114208682450966495762277299908076456055645000450560226481986312675373762218610780352535584275898439023990552405676332193143187880342082724986533874194980254603523932121023912902562164197155382984604156246624911694625882771654320827587227201633076440203860287871580010246089911189113797747743580698005342592393207087966597592311312094690990356405278880264818612764265725257021587638564286107918123555511026944090168438537918797886840235418874733352960720313521380137913854420037330508754509886683932956857500920406749835210186438934691160218787672680092455588241281025689489235633982357707239985292186797420741342612015423632491100179350484778837353100483389885551977449059756172914024731057744909726278255341385834681694755074581034925701411681126977783726208550056504409433778408428025842904165359889553680143535032348490605116891192022755377014371633100833899750062198876545830515597705876625983673279242379052694245197425067870718934452927848377924571584962901799526269801456254393673476257457592206632355978151271080247179272462125811142122459489720489264549494034517764027858041525933723331022233733488460227461391560637937481003479772084363901872171271468643428898770479644704384389652220320716038728588322176335156788508524333894859143213618664884647080445531112082909475504414768395613874025599125045771976370583434068)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [327668424523790,2684411477176926224,261151591571659518334746641,265991279761195515935080466,29856974738309073029393002677157954,538787542876244,6253294262484032396801241798115185466302784432412339388650,6253294259926002987369556208467153200154523214274011250968,2525685437252084528058115997984,36602664210315654480219,265987294813891301225677235,51226986577313816472487848316797038910477757699412770200666565,151273627123537619163955136656000814951566764065263,164843744898311119392418980608939573745,8511543087282954021867390950352140925328438486864208678985622975465526927055916389168947524715007]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 83543004143472930993840670261622736910822596546089703437451579335716645235869828784051489689603527120847949061513832258852548529888130169553593244588199414463683572576426309988483891507754620215388587601660970859887925655195384460326511758206389023942141589799539712819991532535706602679458902058853013542294786726337525908288599395071324863574673977983062230009177250588826990515375109430626011309237660030545183255200081193939316261463544104636914883767437859939990297500092006369779070353091204355905890167755074727145324090486759049425554857009672630597886258516353977512582237410292274898783936215436358389714605943564929164193813179294131044384816484260177466558507799524376091918539607629645189529414219326211569425157453235755659527332040137483865521006977705086360521139384625800178126880750629330452489838359676688976867947234557980792901229833698281083223676560573991063485736998213800878678387416873425553695979001975030861601568956358012130016646932180840577537217459353957465557798828903814713017115900588025980625383551259724199036512078050525461577423433832358710599256160070352616207134185280764833463426015726777515614116586769110835096272835129067750948336254191702230521565517140579692025439109931127605902304067680426961196054487819417281686566893157054958993118230353868772662400608215300322063920380252985622534570283253447705286398049456362509009636778532338848532669653946712196713463549604263002335491557007458639340336990130585681306989414450454619851073406542332774121018636099284537092191032993967791930244023069750252650615300461191401074880288226098720982234917268925501838197061342790196176150115890601212223281836619839806956679845712755431866457490389776386663233725763014794958343210507614387182637298488996904810553714857246267825853545441709503894995762612659655985645640500912913326281871005065683290897379129888374554219687987548185372310334408506452148015675216261748743743273140295410756741103404911841970238712036430857651270013455862100527576014732390420664000947990478014158637846938016380378264453452827752924149022030471153221226725549934152356116907844724527101992702151043348290275047720314790661743902137306606491988322578069077168345424960490272293510734548984751090171068480219858061541738045529154689368678765731056020053117663635041135613912773006378862548940124420590488480277735813465994877343307357059337047971552635572022696153410917250256456027627142561894125589180599326833496169502499441296618342297445929365678364098716238105084428666797795708819848022951391838967912812375603397320012155975485751223615910132726328526662246926456958477387276848994006019904073453063944092787222951644820399687867527801428406152676459298611631782848281614938765328251612254630236234232607098262296938248007359649641661383608733415939834809013542039580834142885436)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [15254164748946138554231537517642275,332092512813693,272040188702045547884987006,93180765891327875194137209883722383403661027099272,3723878398533872701730648801930,419652076643139349367378179513252977283458491938192605159144735383,35569466310229545763480,464029343236761,3801475731665142426,3909335605877949085,3909313611885724320,3909388382434509475,3909388385120895654,481642735682215,4017487970317320873,2720464469087765164,543190959211182,3909335605876376241,4017688096197526194,3549129003306861236,30108635386924524421815,309521022117658833593451192,538793987556025,4197618765568033468,4197618765567115967,3332927621004280512,3333035391398331074,3909388382436082372,3909388378676413126,261158675986180504375542471,2436561007091605847881825436360,309521317409705596817261257,538793986900683,4269685152475923150,538792913158864,4269863279803908818,4269929250501575380,4269685155698983639,4197601170159846106,19797929617176841428231210399318749,4197618762345890528,253900693057180352771146465,3404994012745974500,3404994012746498791,551988125057769,309521021829217316309451500,309521021829358071515529965,20284846005062992234076530401067760,393660598141681,2792522055609631475,3404862071351165686,3404848875600495353,3404994012746760955,26861179837974454256382,26861179837989486838529,340889142706946,464034445017859,3296967015183106821,280499716879306876570190601,297428516934245598341317386,3188794843964261132,3404994014356587279,4629973125887443730,3404994014357373717,4629964329794421528,4629973128034927386,2900529283439936285,2900529283439543072,4630107279459369761,1584749446703605406305039696677,2900458905031951144,3332927624225506090,3332804475701969707,3404862067592545069,3188689285478368047,3404862069740028722,3333066162691523380,2416674169685748197033971172151,3333066177724302137,3333066162690605883,3332927624226423614,26612115992504192394536138495116096,4629977526081438531,3404862071350641478,3404994014357570377,3404862071351427916,4629977527156753231,4629977527157015377,4629977526083011412,4629977527155180375,4629977527156228954,4629977523933954908,543192569824093,543192570938206,551988661928800,543220756857697,3441027209423045476,222465965343991384744149861,261155133346521670568657766,295005647204031185825710951,295005647204097173703246696,27747218096864454394729,37783111678449780802410,309521317409705588227326827,229723652944902799149253484,20771604159083880686265386021045103,309517479982482315373724528,309521907705524752689808241,309521907705524744099873650,309517775202462693835424627,309517775202445088764478324,309517775130387494726550389,37783219778036588036982,309521317301597208548688759,309521907741557939702285176,309521907741557948292219769,309513052259448690256659322,309513052259448694551626619,309513052259431098070614908,309512757039468324679861117,3404994008987878272,3404994011135361922,3404994011135886212,3404835679313478535,265987294922175630145373064,265991427100947726281360265,212794558642941571084338058,265991427100947728428843915,251482546378114711788471180,34831632582670418068365,30108635455098540704655,267204780931709796950393746,267204780931648221076177813,552017923556246,552013628588951,552013628654488,4630252431102329753,552017923621786,552017921393563,285334240503034159461450652,4269929250501968797,4269929247278515103,4269929250499740577,4305958048057803683,4233759698275681188,295012584026615990945006501,4269658764196856744,4630221644776752041,4269863279804302251,4269685155697148845,4269863279802074031,4269863276580848561,4269911669321384882,4269788524017238963,286545526587043738820199351,4269924866682536888,286549955228785302863791035,4269788517574788028,4269775323435254717,286549955228785302861956032,286549955228758911361663939,4269801711714321348,4305962459794523077,3188794838594634696,2540322667446682569,2540322671741649867,3188794843963343821,2179001769039697793960267760592,2468265085219914706,3765255598414250965,3765220414042162135,2900529273775866841,3765255604856701916,2139341748600321390945778549728,3693261764239573986,2900458905031689189,24794892168196845519848,24794892297952102761450,24794892297939217597420,24794892297952102499310,24795396701117885367280,24795396701117885105138,24795396632935279281141,214005550966207424289489912,223678138114762767283831803,223678138114762767284749310,290176585582277476117955583]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 19602632047020764819293168512608503516740054045054438641392014538824010518882683014469089959202243177859174920203211998454827323317878980770651296723909504213628629683904341377484204998631481622168402742753771059575934549629810491342275170895741982784059031841869219109534950390152203944557123656666825432883860541538024649997926466507094079930927848582669533387552082864561272024513355362456601786662551181356975020381190428255633076361227434309359939503205208121821050726058676016200769085678225395640780723903315252186248948066002311474071619550692436818570377919679230494983648375169476651302938220125079709551284371954477227413983216325682666836518436577610109123588585679282336597573176389344046403493842787858084461154247467478780169709967426814211562308582845207549061945643481956268599311230572779785134678244582854799091897350749379511624804658574665923910212324282657645782700304686549434956171809938999736929669749849582311833467974782076210937880749659980326677878001319413789023992074283686171477220687236317106238661390882489252964826597638621099526495491390340917647109522397581029231175051461612070864737218114689838432934588433389057760812332466157333818085875410608022508279146135351604918650141908542014807514759279302072473006221679038452979053742766670144405184614971248381786850846536930383571469737971624873969453194312807803047449856639697384579764911294940459479290662625641684262190434906910343420583577971627466386950022535556732029472564699309692308232673668729031074703590020221639876535423716097687016834254681016432466521019102913805717301911923487656797549830583481073897742872345167498610816493624130994980431748066472143206815515177064360513243025646690775664403097600463525236956760424683793124478212075263243164717772833074136228785365740771095062425982508705368265667750617545269104905250136049424633393114953617138849481703590214779930361491033810901508550859540612078752418672525199951179669987773604813341428027780685472225100343869600991957919666032360856195258554836134446250957216291941151365495610959260795822263472031419010257334247355576580604981937880917072815005354963163774846351517149095124107708593501239880842321138381437574435828675881221965878212855295438412943401157031615457885810603974152115840027801465518702641931689623999762767287429882005276763881851025089727067299680670605803566834051736270082912342231510196662665066571250493139750754339317901154303731276166851220363901804232313897125013754881081059130332148380759203607218183080831517616719566579408659588518186884196976068207537956007890505624783164219237750028287131247356948447532158742960957928582491055395090176439818133908720017220821744354811274417647236870736605778257943355563338708363281850359819291511697896564658277090699889729147855147205976031227676103145062861086658024532175252570455670396260033461436670947343615375163381433278475609175960257702602414296133060904605868406778473204883291041762851855321153702602580227337480706182868998402147411687152691550623221232909955662465889159603707682514280593883972586052760451598129764078277027668536885596316084124366245628755533161731028917496386322031442480566610277790555995541209693024931331258325696941073717660201912007036321767035721152621930591561384524871802106196827832112802193219306114290179926639547211975535786798803152685353690645501119243728768323709028381581156858953509335929223192284405034861713535403771264830551486611087072395417666523500062673195237137645216551359506370457276317760)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [281713661005989285024941057,280502669871779273676964866,309520136601859309996360707,251482546378114710714729476,280502669871783671723475973,2540322671742043142,3693261792425690119,3693261768534934537,30107626648762680132619,3981522957050463244,3981536151189996557,2540126954376938512,30107626648766975099922,2900659046481544211,135596509685301224903184765609305326615,223678138114762764062606362,26861179736819384501277,280502669871783687829603358,280502669691635288582145055,280501489100014571170841632,297427631382417280946881569,297428516934219210062251042,297428516826132819005359139,481642737189924,3981663689977644070,3981663682459223080,3981663689975415850,3945494157615580204,3945494137751356462,4017692479480087600,4017692487533478962,4017692487533151284,285334240503047360043435061,227304030166014491901707318,281713661005971689616753721,4143749286165005371,4143764709392565308,4215875087505736765,34386910944130993800257,4143764709393024066,214005550966207418919863365,33945342142012089975879,230931693140413786476233802,230931693140550125918078029,230931693140550127528690768,3711348761387058257,288967807336567059718849618,4215751927169664083,269622632606906276981490774,269622632606972250363511897,269622632606972247679157340,309520136673969689182356573,309520136673916904034288734,302267762383909433500451935,3134819809297482849,2416686261009979831313793172579,3188924607005869156,23761586234516103382117,32173914188796843181160,22286062947366245024876,262354761052225875018040433,262351219097215336421573750,3981632903649838200,4629973128036500603,4630239236962796668,3981454775249945725,538793985328254,262354761052225875019613315,262354761052221473750303880,262354760872077488655484045,538792911586447,4413934498418934928,327661982074002,21990770869830117246099,340888605836436,3981659301863244949,4630186457182520470,3981641709677200535,4630186459330004120,3981632903652066458,3981632896133645468,4017696910007616669,4017696907860133022,4017696894975231135,4630186444297618592,3909584115639272609,3909388385120437412,464035518760101,3981659314748146854,4629946733313410217,4629973121592476843,4629977519638987950,4629964329795470513,4629964325499454644,4629973125888492727,4629973128035976376,3909335602118280378,3909388385118864573,4630177648204596414,3765255604858537153,3765464512067814595,3765460114021303493,4017688098882208966,3765460114019468488,32173914188804359439563,4197726519855432909,4197862859297277135,4269924863460918480,4630212847609857233,4197862857149400275,4197862853927257301,4197726517707556055,4197726514485413081,4197832090420266202,4197832096861144283,4197832094176789724,4197862857148482782,4197862859295966432,4630212839019922657,4269924875272471778,4305953663701501155,4450068853925102820,543207871956197,4450033669553013990,543220755547367,4630243625345500392,3981536154948093161,310712679785004512639501550,310712679712929322119513331,269622631183768794732414199,28188912916191249417469,3909531332636329214,4630177654647833855,3909531339078780160,3332995813542216961,30506576349909879917184437866743043,3333017807532868868,3441165780369032453,3333066177723909383,3333035376365028617,3333035391398724875,3333035376365946125,4630116081994843406,3909531336394425615,4630107283754337552,4630120480041354513,4630190850398176530,265991427100934532141827347,265991426992848141084935444,285334240503047353600984341,285334240394947768404559126,2900529273776129303,2900529283439805720,3333052994590623001,2900379739120747804,2900458903957947679,194651372802360575288460580,3441156977833559333,3441139385647514918,3044734649991185703,3296967002833044777,2468265085220177194,2468130931916424493,3333066177722991919,3693384928871073073,393660597945650,402469307434291,402469307630900,309520136673969680592422197,287759176700890805498823990,309519841453954130643535159,508035310175544,302267467199971058545214777,37783183744840985625914,3188911412866336059,2972668238117619004,3080825021809444157,3044796222642996542,3044796200899724607,2972668251002783041,3044796222643258690,2972595670350185796,4215745300034667846,2337513710559445538330243384648,4215751927169205577,288967807336567059718391114,3333066159469380940,3333035373143803213,252695900208841591641130320,3044734633616622930,3188920201175385428,3044734620731458902,3188920201174730072,3188920188288910682,3188920182920201564,3188920188289828190,3765464516362782048,3765464505623528802,3765464512065979748,4197814496086476133,4305900887143368038,4269872090124404071,4017688111767111016,4305962468384458089,4017666091201021291,4017688109082428780,4017648513778926957,4017666099254084975,4017666099254412657,3188858635233543538,144901349133823219849134191889670358390,3188933395314263416,3441156982128526713,3188933382428444027,3188924613448320380,3188933382429361534,3441152570391610752,3441152570391807362,3441152553748612484,3729418120178451846,4161763684406019464,4161781306925729161,35274102256442300450186,3441134978205762956,3441126189897172365,3441134978205566351,3441134961562568081,4305949251964781971,4305949273708512660,4305958076243985813,4305958076243527062,4305958061211141527,4305826106662471064,4305896488559986073,4305949273708053914,12982267467400806311717228552013212,1584734937823747352389596235168,2436561007091750084027724613028,297427630913880183925654950,288960574339203587943450026,261158970269240612908385709,1862017788374426322114429470128,1916636463795692325614072309806430837294513,309521021829217316309976500,309521021829217317921047991,2139411874859382312565744092601,2535586537648440792181857600956,2188929472002606168336065119678,227302258882196275537266113,279293744088092273029694915,34388009956585591948741,19797097653767791632988659221415367,20284826289905448847676945359848905,222468621639056402794038732,227299897410698060177753552,227304324917506126621853139,253896560878381844193494486,295012731402221048802199001,2416720103701300881718806070748,309521022027578026697704926,297429992673582371053258209,19960169120815644304629995424499173,215210638998255837792585193,222468621639056406016050668,2139341748600753815682359772656,261148049256180663871882740,27303343091059478250998,166828499292906827820227497280958907895,261150115507762287208285688,143567333845580147722294597092966450687]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 261578208512009343371928631638954305131140946786588241100438285370321456444263310742650516483918663720732921491648521640669169198948890875835877897197592574793269354137398132288059645411225638701343004334681965912424418822023025070494007397725830503719226768109403374872534569118742586007439608375477694573176065593853962836873886528232853507219633918118566077424282263004277704044289285773436912852270674407200735748129096132852877466437680027356658940630996109148402624134171578544311796830532123430182915529813643998205439311959134618655653731591119770007304440157439227661715961303123146522346108171468997695841989639908747526968934104436391717268826918663485207322481833202124033752763516829160037311163180595683295896961099481459924049498524370818182224291087309941412375910660332805933363527977454540870071166497120306480062694486816156949585208472125005605763298699224100301179887141401842738459180270810041780371969141632120951013008143236006316125962809707454422237194680764336311266521951306742784419220516972986288227388588183090169669180170577471825319465275213628973382561899897155838829347253152929207707358019337412791472504315812100183997200588112645387361433338862176504202307286698752340395862099311198371725169642278511049739275575287038318031811122444854936772053785656613307831177181223755937640069385068308578942591600766507533298080061432624004871215560665179090628557809715126986938514737849537969022557079230688397938108532162404412007434652760848881671049140571162307184008137914770955031999301155919073476309923033842657773179225182120815309944563316459258735113546791684095422437844035455124926001182201903344544373826354703344384837480308278791590177464981439305086065146509966576522790554139736531090759250347096125555209085721939295539794246651132667013182792418500027747073368792113847598169733831889167327989070049710474423078631066579408754843035688008439800990568520038196359053258452244054923537646587059572847724610773465663816885459918878493842539329465761289258865732173658708781111597782325329636986070574791281550349035386025898269534855255879837830821919674944692398094314019504515546187016517086085719524867101767603011153274547618911883702590930169321687507667259541654947183715922979174419235145553071463506590173051466522923007214609846028101000781819659314964749863023628073103270706119465831152909931299208206165662013809939015084976553993722966476174271242981626827649589539117639262891096686799889517847252497848175770073753079817777043836670835394764199630445127738272397883040862830630686629229116272244849575098357506926839785696916839402233921918317724048679860393935595399409124852806658065694846760924991341867352612313473889379899648560922863505819822422264893841399409118798125559476712065362773008278838289883529976736898972071916565172334308772512544715614550490954255657188889736323509985171042366986298851772210364244205789797680208966390758461813512635763174345982423767847535751386625910216102595009572971701359375753496135647384331428108651519020535150159096939314167384206327843062592557317446854092356458480416256018344015031147587467333724181819810615760894072923472146552167737699848817854797511775408477364430458023978831703982922713835095013452625607339833045408183834861344073474937374603599656237941413358124613108411734133750731433261550992054026449604790460487279523533589833889688296793554331218810065453397123923588179363254671497056955699231223303669793849593860491687290993668050232113019806366502532404989126444124894462204305209451194947719657765601620835258602646430279231961521858268542827545085796552075205581525846232897763316103388887378215943715882877734805560978780517588983189251292062113317524496617295291775029021266378554558523781173932576187704449381925493318740404743289093832794682917759345848533139932367725270961373851263726324464222580)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [17931472532025100451799034669975045,2060181287704068120257170523655,17526062023222714032383129681839625,155969288980203687767852556,1328608592659095868902732495505557891368463,295012731600467404611929617,227305210361248067991782932,14929438187508089520926071361914391,33945288105393228629529,2535596211121753634608466642460,1393962747637560196879402538445858148468255,78926708878856106284215245379129238862803937445410,267204928253599367701546533,9946829340583293572720391899734140448993330727,28041321078955369514539,20771623968550035493797628031813165,2535598631334360073257549317679,2535603468218824695829374125616,20771663611648611601989458031822386,261146573588835516111668791,170161468177813165923924059079623657019,1393954106114065040293544507804626042177087,2367204931050850553443844572736,35273904049691459274305,295005056259511152869819970,20771544684763355480449786313721418,421299389471635987807390136371299412614296851482985897207663871564,2535603468218752640433017275981,6277850110828690433699075037393116337434977442547296257618,34536322565486465271380,34536232504485276042838,297429992673586770173773401,34977260795473318561371,2178967919116730649118830904927,4522067079435601504,34684058707055683257956,230930658141153024994625125,2179035627816958242905461048941,2535552680641041085551486453361,309520136169463166354867826,1393950783449644545547652123200559959688822,2139382852079341359376980788857,1214212565989171578701220236793348524656251,265991427100947724402312828,1465838286044301806773513766535,2535567196014765604528758212235,1393962748205616195613820747478534190679695,4449939106989622928,298632867258570470497601171,20771623995146403237001125813044886,20771663582629964478425108410549912,309521021757291681923483289,35124870803259837335197,20771604179638571621174652308571808,81484425958058340947725492758567557959920558687906,309517479477901026290976423,3451187500122290870337127620805087537869020520207727444000713759934159,2535523666421370264075031693011,295012729672812405223933658,37044827386399963760349,309517479982480116350469854,11419310151569971976482688010827401681598793441,4269801719767418594,35273453658931121899236,2535588959633141468272687073001,309516888839801699788670700,766326697141779715849319266755084720900912832978274031,2416657242362676021826424555248,24351954225629182445297,15253837913429559394656975781250803,261155133094205713235592950,78926708835286670145753179930129091543271886472953,33945288105411483813627,332092513109756,340888606000893,2337443590205144230533671569150,287123064924724094276169424281807767297,233958488471912458624851263858265835271,29856974723800044570442618959873800,281706577618392367849555790,2535598631332954807236491757426,3723878399419406515654096603094,85142328420151972753435178121301989053699589818327,295012731618629163450255320,28558900509164714133691718383454169,3367337155829680722554127009754,17850550866327872476104103329417183,36454964027177931065313,28558900489821163078004112812984290,15254115192653627510328088735533032,21094230917208609242281708448184059729440010363209197967920972234597353471]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 5590720495854245017957318108347698809458971776843554022997572266214894224811775086858120912501267520400073489681427724672794882767369634026042903092828881492423351436208446991407691039858479502955752330829776797827180099482649500247514282094798952713934558683658061336593174576183622910427460131221478534879600326307936381354538363276148952433694491516237261863666330321162801336431630455248204590482927789010275756780449970876160854029290330279871335356761938893562044949855358817468205985624072977876093049522468822968149899743426176885846966108192322197054630363889007587072777576900089725706000666245604910900221471855112647269193985425742081474577725504490488595539732092384242991486539669148618245849126174071983493733918433220926397232006684595129978814694101393726731270180025381159552221976353496973712331745983916436462645893158760883094890475135660215216541777189524651635809667069356714017044988993008285701158148629792500572034355797656478593845597644384290338208389911910772619628086295468197387891220997784678744650599301948344547987127404393077734554012255915787107421854885607531268338297545737939540121483151489082826991581978818735438218173918788182320366179937747915674228684137039484012360770638185767097288920960289964972513260255516933224940510545152101984565721946643967339539744903863115444452191077067921416368256529813283334607972350878426665177097678349940822038399195744088265123620288520592337711734952129207860450272878787910173138565754693282528728160921380441939586179043293447940603552313869315734076809918307608916251257934900424289640961184316230727040365390345060113058369434857771275754840550853289221909209374390873832921012470481147741704352741800738789398299015361053515827150109794779865812318322556216340672143283488211289088549077808951531018277216799234562365499611414818165853484582797831474013877636835160029021410356170141326226443871111966232344803499597927522306689904975575059803132953258763253620050489495045698203815698520542338541435648179154192931301769899626823841346091315514025708976926688635318987371683372021106195529442042401759601332998725738960987600646461017587760135290879110717403396792914495408073366587194777084354155379543504002660608242290576082501265123624355549354368212808804645097143312186898790281765863013371299379885413354490423154182310010855343097874407478758372983955199646692638694025645401248103559133499743578016690561465924251400565310290187422775604782339776646171170560815880339399570294149736965528003506390137445479860689907605012085986284702652996871539160292365768752028265849465110650422835754668140784074437444734342722257465784600358267919530685829684437452587711988848659450644479820448203644232388549817931988602345720589805171145335030412597614032980638757313191825668034027304110973095423352940795696432422880651188401856956697616321480922270039922563853531428380481199470034512591526257779977335710593088825520551860813950202069677355324442299221416063942236575366435076909018806888487376771307968680482224596780953939664588987493066442333950416522747880086463764096314218925991468606011272386633225138976209954964707479041228744373341881136038)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [9220510915366472298316395546835771442631033970993048995850,69792412859413776463933857292514930559402053224504,1198452906013359217077702772801,2254113484646101083546334440602290145609798,28558900489821163078004112812984391,1203363411144443282389293368076417704151117,227302996751809671010338895,4215789310565009536,8631781203356565153937626084782490309680453157890682308857,309517479045548845933938939,421287335915909808588854786220149999753107112686852586446720125189,1203383350537975331182300942282685817440540,2535530924107241687664913041705,5709682305021128684317797618645431242288253226,769309624615321388236043446408183391144181191690045810,1393954103679779698685740509165739033643383,303475654573278418782079352,1393950118429958826380440399029102621772156,88403073599629605564332042806482586042,766334006344953687174307866251686916072606009863850454,30992789678531565876372490521922007,6277634581718322784591533475542676537739776628487648856575]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 369064013405313161848454872216545368369961131626379515938400599226470367044836196082592875588758499492759417376419249716395233533031170942723581369425287302678058723344748648148493090730948466379138348774141244036895333144126517401135033337725151046907556009886279273745424996850668816353288357483526387291438329068209420475556400494005097907455003003163325926458348043754566680693035598581335452465608408730948811761057518374776607477354868760583955045144759066325175396693327820304497806076310830308620541191682702882828377914138667267372105023463797020503014963569187853740556118968556403177199737706206394682605441560097266885277276794070029409417589708647763767147916120241470753319781843900501807660380566748613095583722608561465307732580315073639676119767048887846865807734389235526528287445459569506159234960259171840687588487174569048875220816557235970871480591293598126505305367197204099358530402017309331416575688610579695787588876403385594463450268543111600002896519827281209991478033841580610475616005141763032777830907098693687175251243435652340719335593205780890470134329290328315084583734111922692070944601441474000803649763915603570810221308060657184344699466386281579745991474725699115194569487217746479248206028108868713851963797993315497065917609903486981610996574851101641811747258055162844302337659441799344843129536115901185433559452124373411675211335763438264979303395500596448442859234529211769948215678034997189837019812584018924637772413122739865161999401766644097305657124070708361708114684111147116621582284980091304020325527473813067456475187678831140127709920433488442386167525411966510034626295061195005593947239441427656027860267993524279383460467597136647710775770524852342144006298387395697523311417681336779983998157053768647314097539253740433229135004658117298431580772543238268454143380644839456413604415759231159415727504171052921447626368880612163761132210974921053345456618814721976411887908040020197531216101334590185004926091827253394819101870630896148237454967410557515487769982128314573371804432965312466493476080023730827867692182847473692338910062303436650127921815387364233881438689657017725614889466091623873887482849167070140412948842325868851364764045583866906219535221532436152274406702110002162453269907410541430995526671379560014575303079669837038289632440327448235022867570636568847403788862961006355405260589359091785858427509177061888099353378191001931892601052455513662407786025614602078190333790514439125873806696789967062872571757503927952164279990874024760694662762168230645331857383558304540907954139638625117875807783029254230261030864361405975953191822886056031130177289984047906232598047497529726358586807931491521301615851325776508184881534065521537003855545016288771826389363350727127944047496784855939496448911759351108273177028)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3397021115976288838954561260036,10304702164991478653268008168606304,11418874519681492633683944161581629064845609682,11418673072520275438113573843814029458064427853,28272869498274265933829886854173981019454828033510459762171345881785060220,3733781919438559667073521175422,51427314068118022137436332983698945013592980315123277606603751,51426529430401098802340853510021044055290967520692719602289660,170159926605771164555525765585534209023]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 636133023763853219129452288677778068046569093920909263139652958484780759493736587922199710393841342525649655685197055599148155049825308582546631799917906214601859300614680813588483895338507320770135637975918152967030201483560623722250350082127904948255787139888101739886041059687265585935271160269524475687301395919087335285958519928341534251868385930746739749034104021354227962698297914237656483921600178891440715555157250937057846120641145775510135758337885919910971637725813972227304490537533389208421074114898112695356153438213199070980862433972641008773642687494816332002635996705271784331288544764590684460223441485963515656660213031506217279904410934612330400266861044674271950650841688984199399191708246939203869756053315026164723950444300833897576721104548780268751989860212047943867236584765419927748878208400853387653365656110854829036999298902360036842326912520039757129273533372486615215073364539175166854938335701926079247928066382329568237291964092065882357186732475835535257474524038287005431888865948354070085754516153482420890367117955946047140076283755085609129823568969707697298723263237011111521522665289865307416121861512258158220326004313803601267710785220187467799876567805785635470059730827758423229590494549107261081775119326795207893787986161643429360481352840916909507058358395697994484088223922744826246418336528446503704040801612641524748925970500724751892175023591011878443738264290675067000323825683973819369946760102324033456342519117522144925992800862245050848558701334293092662392275067076232839944141149278282885037994856365476660902329624596460371088020889723834069350444977830444048213137858651338158069259928911873719235640545648156234974089529749539653374564403527743768933956033775560525181537248950223496600197281074909009453852738543816767265219435543634424973041853610731217253407696378969338355661152928226750678359075257580671329521009388172205121141104764191686211920118747374160138561224410930312177250747149820235142901739694799014919434206672250458373373981585304379528113303521688736745751624989494908203271895898627312462036944917308791447980094886529655670633981947292984577271081648918635076319719438107013961551318023712123042879812122661664147905636067852521166812813224913383228807219272983651822307391037245434038607976067963335675376355035377265317687499836679886816874402262453020421266057480312698574320193200869257996944950699030386668358337797466613627826278300529926814771189398085555778812123837999004990897117403304226870779367872169423014778387076669510955057422904974194661023073707544849296660003511323031253992422423662361873586865775631996229860839567716109733876128362204790859997998939470415050295401838684506012346128473049298395468234872005610974012271867449582884040)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [347241100808199059581455910264343898151667640347839755,84416120135610193865603435252910148880,1143454043727507277455777829032186898208509790233021719,3783299521305050677263134084376,68696465042815721917671162910183945975834824461610,14929616412183102225111127906209068,3433170184656793219017734680357292511209409208459607592284,3433137251544273013784101608074193290666915036589667306856,680645826567454999942385998443432776584609,309521022117588448206278051,295012730825764712262684068,4536605885099825494995038794810501361734016695979825352186,28640000447901514626222738679680507,76335834895522817545884863662120525117808272696270689847758335]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 238543293780681002659616839891065319844739381565446849466954023657650067085820939515294303848493495689571992386196648437200527324835550349756892842389881411246650197932402694156251868055672577774161919299759094710562253733216271680568803182189849240338327926802427788797471900496939614788506336363416976002606827341371263794426960699650396544120691238739389237962911602956107398647560048613225595416712150844364095695187007167255131817244033686183096935221483021906487269661162002945896531545062510093566907468464144122131777626298975990623291385566311184619379724468393060592065165393361728648199581181186096752457370743672924538073461777798727704064285228671314973223039060061887180373424333392280219436060024151464503553878628025328624215134245392256866643799981953053652358796538610847067093385244567645599810921294097449319024552645108619769842471513918270583076126885237269470159064431507548873440969398718208879531701866813732877401630249334422990973027157222397465083411178736631298011426502004470706399544922727837273744873278662598919975560401344413335758601759961669557665345795056625871137226904940878339963968915477171108673873745451788761568213297177965859085687014156648797247889847465815056547126914322588751347391992709258925702044377704524275119969964377367343011300176991745237193467037208061026837033727059193248756966700636735880852908172424559521479403248371636665181345266043829229541916083379233546585595971668463792827252960845342728947566300463650171240298654457891847847814073415416054928375732845833219595127776801352767190912754730853058186906158970893233634783484492873121946453735153926390327650441402810076097476142110851834210674267253352740420312168814991844741807798980698052621874385502920898945161263022358743088254858370403534064852724790564075352521422620323050396754616327399776080524486975716128955932594284107755442207603002874466880941050792588407111749010824932498843199346393980137158853491661233121724981631457140165399168019605116801645740711832450870552187104240232400680891444113329798300944948764613825873962473958488850195604248967726670620334379608724298903698670501260130489869755471886778753673719222945821718484490285756995971170697540283514151600338882642502926889299561826415165892903258861797195244184980246473123070951446091390970045256716849548023111249124989571576741701956956609770964374147453447654765512443783063858162975817248711916673027305926774804431982191757585418309724025699871450852004808824337573721435809092814428954381046650156265356447598000222833727437966530375766203010962126114532036657828253282742983748776288615129604243111535224981936396607887637387905461302907145591381990167908492014209932542344043807168571315673739563570197597869012717457924299740558108936456641478214412443085509236)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [28272923434620033969960421053984073272627446996583046911906866099028282898,253228318989209752806616308317693300248,1862077027363117149589393526381,229723652836768020453740142,227304325025605711818477167,562767287681946225236836064603650919628157019238321789,30992789678531565876379088396996222,93507940110432899052042958661122757186207991978949152817354530514731833784628400404450966,5665069925588325898673208524600929821414706871,42387338957769624233930349765555153145337640832815,2188933102911955516578702479152,20762232578275742526144722358160878000215991902474557635683786360214441983]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 13942852470819326356812224032567473806257520396300272453879448332255173851357383535089877290490675617231807562580591926950022565449477841627872559335152345684367054537660436729417233572158603362662820848186741826247497050674143836836848033358368972252485861291325703433198265995584697975894090803517839862663411981047014598123422990208573772577251510181600441895302079702229345508921959876570280166571282513430277508026537149346142634177685121978724462105238204638736604374218343523555173573761160880019413533721969909699229713640716172078011570588027059396967777087338945227818103143970724743636734695890147294574261394064859570678180185955695296942473175892377632987433588600084731765533725514689526016806357970563098731646362045782489221839704523987938660611965886259740285004841863329300817612078006765127953720911477577694139732073477383775233544023087289410550323895967173923644442021027076211781007452513654038350934008096705583748547019971352500571980043578306869369463814542973824295874388381927463870871040407583788029465231055867488541227617049855925650801856309505179646745414177825351304301050659462267312373842877409364038153474111860213742844670145741224946629166782895206053059193257177647298271119216756987281664740718270201252740500744086217396194298340665005432380071247562662213309233526958680985750184930564701476282399759017943348456744694275234029536594439325081549512483233872001330064900555298414989812286298049614687339725524003527807693920471704434022571780815504784239219165208471307036524744441548259812465079060099286425971011312352826785343506522153177885709000133707841260033385454705869958988831666122485332244793109934383230648013661931977843935130205701547083392484503063346702283934883985635952781554915280939496427157865243708092958170564346512154845068610410251172531715892979606211852181735933249731557809765233060071482723924401817024478089054687606542439108206418644456309490154687717384724817977096594256591627232701100533780375805700972602194093560771493914965643128226106593615459155656082933855633797611694969678552248307884725961420669856675051105283389188331214175763770264216324370651882963078481525721848843901300016497348981839018434049799828126463402086709662045005664171017337634497168507085171875780545156923082930746214121948724199562238667283359329337737308141469014743713095964362494653040277075828000159782386883814140437630395007287276783645967847874456992296210903972759444386357228710719453911173092553591993515819826006347914236406214704284441882107857602089217986877164711216266908792769816355307616995521662477224147686841052987117824684081544628805375815796953165092026569066021251131928888642173164827326298529958364924148800080941962364964048586924859095174014869645879382576411190938495481583748941395979682414049699763747163031132940090852421241937869)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2436553755900015486608018264067,3138925054500371383054219109242078922991774444050922524903,5068680623119031595927562264580799318649467055118787731687742241951981,18743006656268116523824427928146191,3261533680524928365102492044491385097430143771838230221235,32945663080490402556527461519905365571431156815100775917343169,19216686278500795992219506580576608006465333608816397276356482694027334117,315249421664517312347057365551578815046760345967152534548901635205658591083213937616891885300733952593154539369583103]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 659658335715400570649065107840298429939063432341185973968223774791569959448792348074020698329376594522442617970549321624706502638778876590929610040367656459747525863665552638779998122512574917424840351893353185762044862587520387242847377065716358311979287938698322738518417669056091957748146260598937138170278932332544550890421404189266003229608873771862840472648076171237445678802342459100410335793674117397151875635572465164778901688047032388171159436711744660962224226457700188272469099337529362160997691315615927972611064463391543199776250145513222091515897781515962569902865130641655529968500017852117409760630992744871670003740757918141948500904580917333929284742745780065854919788249447384321695699440075833452691281609851401829802294433835255288921097146949771078402473875573902111164560867243945160636787729565712414552996521394906478851369698348546400926433975106797822440977528059195765388651292463324682238118092097665094531189948795951921395336961922728448731661327432457878275804757680394179698404711174956327113215908482432356730209938653796260475275926393952009117380374629715052663432795014334658528587092966065781668986561657970960673154779522434848180127394885465829437035072388641508735161935314427166510905100065820681529241295160012272922642666526414174113226488016346897297290261033286716364111906807313906133551376376098029314717933741404504623929300232785135456598780026200969878793049385259249693734497540225482422656658207378551430904034818012578897994490094664913730862966548471978949182715808339953624190831919041360023158742386591445697100986175407439298434696415163650942021923030240213044590504943391295778326143165775126679145886717424366688835967501053271865346838748673334306938617516021397031534182763551305237476751717393981752915991077775143085869419060212082861085434401416446090582848822985960693844522723556827154017957207922254561274501608646742522300006431379053931334869382707844835451068765114585095069500607573622795161364880394239915729933045715398746267677469636010051812212789941406209497120000586721839567099661681645032725052725953714701092492999438839795455234836925133765806076980109997475710047281084572509862024959844549096514339761764934899688135969267187042092489499522910152405934698472146235964886684450963696896914942165841664963303448561630709204795513515943206634841509491484641641715909541712601624483404888496633946970154754944785032042941976080650496436188975216852274188599929183247258418702000187286517827217494102167749756515079447425193135672940494011053726807036299462502572489892461873390730419227943404284050495042861339568274684376432843501384132750676977519187832517337834072342676154492972018464993651828600280264041327789424666214755265108476942307859839269256564095627654568450819455180279324)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [122302606976210525231227183333777134119,215211524946524076824613437,227304324917462142935257691,295000774993570393043653436,45677100402301339983958739577393562235050978890587,2535586537500866839592181191552,3776491095833087184799271007375323678698650720837826696151,2416686253778423729694073836505,25714123086324350390781087105595831612604136444620994508936158,5709649634590590866137211279969311724025730015,93907189875373009594500019697682782234767285343201,4536719638890324953986110291004022169855294619963353748451,15542989071201981349841674226049038129064130354352330596090874050949066961830174446591]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 43163262243741657867712571076216566356682534937287641179437290378819745093058139852025443558919241346169952236934035120023621072379430407639149433940486223238976012357702019821799394754883233077141657721140083282254832376526842706222199081335967363992709298618649758365130123286469620346303512406717857905490838366033742657688309449778679645424484845447945461137525401823138919966603157145712571445936892698901918983891788710731954008024517760177667775560487117061725464345435234191537419651319061434982278088033699974348296105961055085702676669462380627068651219937004596641140809867585236273591847044253555899925257742514271790602753150367069589647446267286012599379694109030190283398983773993280739635399598142874435074805605811962208022409829393750458005567653682195576512070197572950369813072878167177658375618901212815615282527844833612270840871142021440250055043384396377994922189399123616560719286031280925520237425141606899471906238186466099041165755870304834225648132359939930493915193820056818309918684678027509257721004366016368297490018900648874782223880908560072823706524804124305179616367243201534080308742264464692131154088216795770305274290770699585826838166623572372969342496728219774110208045402888147943476098760865285727695487989315391184712959072057257649713466606465225975034495217349315480890897939200986109961009465203147540017224246002692923445648355462986736832891690061830588496190874495809550315874805215120423525336441607894831180417611201451437081938034317287361801207458227961514273887359914559637063962485490659308055660297572615362495345246084475084926907204518484742835339904822619474658924832527979951417643950782462012874512323338937967350771849644927184307465313617041501479861293586260538597320308746093476754795955345728465004730029246651411361499585299398013776276026682020983591375600845817579367364575897304721524930108834838103849462537245971333962254385127151242101495169802924652314408546992520326323436898759829537513680367998116684002580863708588984891923615100466093778158524449739902152991089684611448470685847297529241983685271698536327852340996840905764033390324116444688127886695233478187549418027002420362234014704325726268191917342110987241955819845241161038496570334175796257101135213074105879385138250771312171291927517701924559832830405702501486127953462067901817909239981160431333862242967304162822085316632185584810206139342634758149131693250063448189636243736594534717757717053698130030483518556598795852380075264613452858242458804688201583851359761498300332234428725303849416595814759684485953675716412170361709769274195885649829853907236496332962689870408625206439452546771341495519361638686391341566595986990564572748406423273769524203776134730480952996783243290006599855198281578516615611676649409707885247171839885694484123528933852086786538916834222949436298329345114224)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [56272987272950386140935454614586614127556489827377,2307770510242852293463073575990,93547078084425386124579238983620977641053162787896,85080896402660028639841881043818796091,28883300220580992939569960044352643,658863766751341893183084829705233412707512,1366659066207492733503746379583384257025232,114633659627,102822040815,2436519902286258062873483039991,297427631382437072156185868,42387338941430088446677442639608797629887038019037,42387829688498867193074787275051019506364891452927]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 37912333471264661554045805233039385345340505269541138747989584415966021662506504403465602231910522678461169640200509376258879480395170193962218959353316384910151568883770809512401635704633735220295220477611193986497761149322549323435030236425565771756357713224169377338493083477687040728973550603803539088548764734120980118247150156024350874378713450138319243202494400104537502137858123467896698229192803815705193992982943992926178529109051485642243147306615041157728877295894463456523074739364688961700330312446407581795282640767059581892249992610325807039802909281607859841073492385113390661811269771748033900887571918070254381070161928086224661978438130962147582869793762870947239534237122610744541810063748662785579677188305305101365720103437194426550689625338894559456136457078490776247369259214184597650230818804633767908052858145256762418745303933558671725652023361717923569591979235981165205510721261734034588748246655339736157763254697803041702164713697872602045134803932187656667225880839876465663573144026160646777086769906407316063335654805543366532193218789993187558298476631720050528180347450926398158460964232937653839489611573208122026687502661664555813107419656286339724120328759348388227565830409412585772682903397342701594589669704228567325280236030276525334051721188705793066762724644716451898836252455471441997606962336490938611987273510768179701977336414902580807245652077501418941380004745580023666955204521457636246879478806945424804270526249812038577358654825869828038691950709482292012605931811922446211882815612750912821521999426385903323011253826865647580250301884184796584292441794656167495584187536816298018737986076807091201839173189474663785966571095074888612096884658140630532404253711524567890873144849962905081546227700868610966178776145886310228146230250050976116591273347341415483726411015847780939434648407646626454310924320191040543890511359929387695281532958683878988100804723339982927906172530142331276509653770348191291672640074227391725318312363286437276493968756450366342278976218444887900412215308863773124756006091278733780224208640111711927822874229427917061593551592855042388045114380851976683409037772034469634459114475177878775049243328777076888889477717696660391961939034385455844994160761010265525684307646002395962856473830353003262578802271528216180358019233072883285330268749651815850578766043706767743255700405008041413374514366590626392581822260700532519391480067835230484911845801199615656831058076017730669198110087512227044269328486277517488040407519397747671603632558553051998565498851917452703992289284579176593806621170445672323327686800801800270672647905278969478271390670003390596986382389709932966793417513654675567907447248400725388578020672236796795460073813928111671895285753184100556487965712948573251586086334224759602365)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3367337156862788469287586780678,5174235710623790093588555009717870803086923334,696978715159895100069745281147934830777927,2476175091301586310109243397704,309521907561303985727100489,288967364398536516628862538,696978715322273238487904572326184027182668,10571250204812923044729704138868933948190643790,3397062224620361103849827096165,1143478891931747131265361611793079270862201455909033577,2281419161134938358446809888973286359979672,20771049441046023515519247469794971,99064272631,3496097430124626995241842923256,261155131941134673973368573,5419275427615809816250709437311436017003170430749943977862,3496253383621626832231899387783,696982703249649489134168797501668012840843,5709682305021128614987110789295840127351773068,93907189864481980011145250216502552543954335684494,51628303947246215527187569986501238992104652420865139937564622,127326163005084004849903283690009093749448631139762379916081203519357656537432560505116633,263574018381736817709799386,44394704291054631100073724101612494016845465388662488511469558,13387975089065733129930569744668666,250273620558495683493517308,9724235705190920014828331708111770391916599295]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 380325557621619133557595833196513826728219015940922526118880697385713273610093356383317050447241854105878797392908668746910283048677841376432958557131940805578715644669350692897036509009465230836684959179650506220746536060857136469457998769212002344076487334343602761494813674989293878675008574593444497447742558149582322449011157669917710651323800534647236201867942695432024290825489774155330918307603077498899608636750300703520075050111704288669327321883086831210287106527853840461025522942671647177344879832629498088478081152849806773593075343643633729488009067574137311597963176912488435283969956683600941676049954780063742327261063548035446278912682686596363788527399745164595727479027346276916695977309392872691544792666655336322664413487345819162081326655569366473198411804637484484024766922565824103887055192893187699032218531980150127025275626086615378828229457351362347944659011201160061809739692041008164859632433663060962866741074945259329849544552900209831889465728672546059827352015811285440705815986590880733345045018094146732346528644306375022636283004188430556060109562663145885375193614200807538276633918586646823775765214013156378284120836726864932422235593965490814674836612615241640400552196662279602524969745766665951695698314513196197471140479855294295984160670310615290873810751103259586911917622502316032061799467086086028508398498198205418418060244501545703375417889756288029694165209153415174827394926618640485548355807055992418485697496887707417423629984847577977801613018581554667798678715583407552351716728290103923498647355309552695561683789937289557933826826998759133271032494777277770872753644761182341187830312233124727830287669005867036171236686637606226610402681833216264270784515020411802632728561883815106891835551217680805040472611289916764014052896488629039308415943319479581981035711763835681649433955822407681724263810276634024120091304035979647110056637938845070707746452650734627472414715480892827685374675105159914707282711946382807085690144198845056439997482271707569341909994593871369974171567859765622325818313801539901509714349790843283183209047329661127296945198215103312742571248938231573240989415949263821645442546540472480584767789157436590790562335048647153282615398571227502023883288228490810692845501754385981284895105714631428627455034199267777807098715663167465171219586122204365310009214371301345982410625923780792339923938062251602537927074125173415158387060084652658983081185685377598947287277324383453999349189798839303939919747462667539946448723595626002550647559914065372900877140613608863732303918348238715226944640315079012119936522958596662955247538741087119418213424818070374962313870627423640404548874736672526982757608867363297983066520297113387780381315820662367947470751774321223582230437370046731988005414565431865531440797138666758088870569329082283021666135445080236355163214)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2535528504485741876639500752992,309521906696472113339324615,766339125258540128622677788609202236422039522379847885,26122913731888301889743,661532644794058276615938725755662363144683299916667159,302263924560206647998699801,371193651142398882654953386892805605384056878886213980,769286237511191086969260001102168477617875894445201916,658863766751371614628640114319759898106367]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3087351338175780136142661022060265622322751864715223510580910982165131940348563556953015657390982941461473644582000899887748605878776984338442974957069135621751631513856530576844229692627060010950851576360962989814594758322212263728974140974348180290136904720142489961923904554875393702753560987363602472097866421635839946148774960745401460837613882461568418507737666187272638731642334019551195857091456658978414025955986003739467643523816001275344069916222221065243876243390390394597425537976937075552606720796580998885757871906127702034988825274407035654893422766322492007464022626237907147539121023524374335773157674038625554547125456471215293120369750031044361587906632912990838732294336961628230491492802719182507056392115880163297586478219251510011279726123432623191808559874911281488023928760008501758053801161174281532916273891773850874420737154525682102582933074283391426451165586343089826294108335958763959117455845566324365906197778312229877476649748326484654791987075327744174476673600541927920711195835009712408532382648401687867752315301709540269224285843286809113937043136165075762987098698997092075954744832855635535992077977945128059844262020630757957163749538034614306855573202238658404239346232042612829785306388155629026387785562760672524640104708244617978120916192313529245834928228564132365704709065760934711520137187162781809296408000478465958514994424373564084438832594509218413221612977624599608650820065939604891441374886272508960056347434762005767890198467464645509275101395919218205955525216191764735999057314951592039123108653287840272361606667312015998128827082015862154738070278362819722354648043585548263363843108623190814398193034190142337841796036339033149481097685031887769580112152538329384583991561380888930225367650034910337992329054025728360189133062623158671869025978632558450606204616995474193947836571795209718739505026846748781865739051520121756516152509879395522748602805067329139540243476111789219516453191451496161539360121828113746729139453396685410340789741265935775581031469740215449868743044993488241513746821278902028031333568601201334141423509768210822725705343826109863998851249459045894970182734842179628484322591504571013626629083465701593557306054542352020338691876663816733992828035768434883125560764806981660033499373763851860766480362564356291768408306830168914149184493007319478625438347847272115406355940777129310573126181994086583144478622439208549458586802179062493690664906031220373133464349986375038133790319489175989911400016477388500642912125594803832855667956910430720125828099027675217063269659011492755456231047975834462065864888786443164982399646090136536025157083644229551796476148484218161565889598623035455381625264881625852840041299666206186286127076219328801495225629702942764882634521336154701380057461938246062892)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [45311724992968613605340989610938184250983505386048,19482031767178800028251,227297536119247087384549981,253228318989209753544558128860113296067,187402984053943327697820361,46773717448180928258658987742830911197976461990620,347247312190157715918209209096124666047272024570780631,1862006906713001397262152915928,1897334819228996599729710191054682845206474550116800654034418938494867716023540708,8578223419449324295389657829911951987106584867055904136471984981341978234575329802037053341490175]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 970068845807836199111822966350337311927925206649716184718479976950841018043260555165389952338473289948902851279266837599915807891443672113286200426913106642195269359004188049709846628079158942541835283289813644009516293373842773958596239419106371246526862330786588061692944017166494091703619235024721987242099714444515638857562566643604512957440067722621523543654567329125356849429609877243843003574700030458266219185077759881142100780468443383133524731636323886047730293450436221865754019537022451854161744353217975243918864476249825386242551662686148974215801071905984762876156848980000213239070722267316382195340861308858601509465556641622132043403629025488369812929277593729292683492206370949577729440406440548901647853808771076430054806096895381900343902537459332527070092945528959162756209928199604246489931674142041315662731873921994578973638507589792656633853907852569048040022622007724364833605433002805495379500450525043278365387889490861924246353047539531829941611698982080978436220995506394254915696168260059089006510192164465118655861573821118277229525877209604441338927599126583083640397367469564796521548166714872885369197027963627060502837935786959123030267389057136366765352668350802050567111630630356550909937121152703812906470844941970005191390227993838661819126904277278101104945505453500493635955454954591522873158758427988813047854502830580050842099911532110960052071935679993573095997767047952463023014207729971983528165004538744911891870710739371752477082079512532142986451093114645910467841516853631750258923519187379248603916258212044105880462871817847229665216681123133028457452480367536677091750237545069188312952139964600914583596284893135090346851571533708918157304512399169477151040089762349024097749808266074712822915639479543686630941487624788397276752193109865418301425025377390115317858775349418069661205012263956127457285504136980122725566571151499424860802677953192058135880886238764174897118955244125252164022566983352449348159212786178994414553748915852585603527662217557992446554677411335988634406245527802473734053877150742613364226251958759537403751445008242720286282298578063531877492167575713160558730176289462178311929352261750012720880294294721607156944172126191625706770236015371637097783638386977158926728104046243867830937964186195924601446910643556645493462767164974984358401268308220920588890621064260508423476791168483447393075642871067578609887730133762950217008644984210796458069575069123181002075581300292869432160708513792198993766783624592727108450650174522486505951717143021466912279950026279054345132461960072597573158218270471277791953534628670576729499316470876007245792968087874528849281927193529861748531927025875189619757815627896422265891052715606591476832993115881338919074595833368774067548142859412744098947718589362727532697029)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [42387338957769623584863521007278845916184150465702,377181424733380379596329556094103157314981123737181351,1862077030608663110708699847849,295009779274655323624332458,386162717848702962700080435752946921597086801072413870,27155877354625513446578,5174235710623141026759796733410641649596554421,1862084287411306759111644634296,2060145019929407421476946599097,3138925054500371421181795670503351552824711423233372642547,28272465020081200243144489778988889544359764696885376386641504348449987843,146231631844632595875175642670782012677,2817569505838543427549634021625029075114440169305714408445572005682472,1393962747637243261255917841398660347649322,9679176835411171119644632212134686800340475194,19229903306032594525466783772106124,24910384285114728602109470671717249954047502541442887784259055,11419272027979309335485849679804865292444524020,19392330962053210693746513795276278,1023675710514405512932405553099498145340925,298628882239309843935419903]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 339758882829872670948628718730571067115311565465071275824046822840667575891175519783996184052468212242464273563499201872075231970361279662604248441451260010252431944597470987484701666633881203379867795463307360213517937352287624874420413455402266500621004374430385744592282418137768378353635191593547603680237888313781023812143849616133408421877869769799116064076730477629240733772521699684272071743484017965671943160508476510151842439791402318733990571975854756885951682714594532765865336963713148224097087812896297460337380804305739165747515133721993772157669659473153778891214018926624975224642865201121176240547726284226056985223753396726588852921270738262899032970368329648186339187206393806880090106880168294430204326466394276711745139121005162689327546971101532122696044251317123571230268167180496754927986287663384878553228983520407583191554200131241420372185484057628771465890995204223339081153435114929071307161202871460882513789396254024384336251958057960291121592309221187806035314519043372137403606564164387108997669809974847206583394865619734978969957176567014941385622915853451241008728340133618139440216974867276404886100427479731371417578977577153520040603860079047360414789303277917156599005682831636666011421938154776139885839564896682983317483502255337096466743673961666094538966701070857942489642147428041903426081351669798631460932498325083982640480671754809110284171769203224938711053356643360962854629960996022964438909578145875236074335898077879292385935754828858948411470124749237568147807296268783136034770585339692077283787167444969552650588362952619657126195592950451652489835449088344245179134515346721587956545985917893947366319470528714364221076434057213014411876457011101022870343603469051397473333821962283278156026138736029748940741206768423134607560034328943098461636749067482877285060501291598788375104502777886254017005016829656128237042666577914449173001710811502104415071400893944247193120559704019922576132113650166170172324853684212789289919060470901987163682503385138452516481654640909581141165251987236334855016215858761690810530179862446992012911988299089274903112641898938875048740975920337295410563355026668696817419216675925366270036566972426026323013923501460930879122415914346609488826615187263923124611095174050032756587962573515709888417361205947615988241690559189876121251892783827424551024715970869143330470332559214084487254578127056909825185382834048836171459130920569007806044718304481046739380872987100178330886617043616865958159185755691755056607015399869232008205604403425878551892554865881680929029424325521656014425493066582275447544052497858410356355159000139111579840736667175516391152796668973139387201779039388191582721290414101694575568948856682857865239636559435487101091963148373164324787706337408592365806554854679876976743963090025583969891922877579782519489283143331681)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [27748544975168081707646068865162754,8251972706159904779951581879647430340656127493,27747218061667197410923,1399324178940624424281719466015217995898491,20770772142470139824442782507392697,170156112898653103745347337465875029701,288959394504172196780891846,2367161405736433252528250478279,766334008129285576809480287614196562318130034286059217,30506011840789780536712614140763881,137388290844547119432824893310978871421217138433779,282921554708838226305179380,309521317247553995839921910,309521907597321788165480186,29856974733472189069180194777521915,27586226269962689858565979924750077,236611995357477056886263443175060725502,2844599100379331209058240429229614953356137809598837088000,227305210901653616742784770,302267613945190943207284486,309521317193286483294445320,28558900489821163023976310447595273,51428000841637747384132351734908021900057179847616213633130253,51428148128849754674847361647320187458310955791618061176594195,34643504541972847946087474830401355,2942738678101813169776704261897982800060222220415547924359,51428000841637747384132351734502294479821632174799675063459720,2535603468218554270910697529225,275159607076763946997125635692680601485,166172891338591739148200365719557693328,23302857729633105357498331852201053998375713985726368364814257,20771663541514236550072381660651488,20771663597138697861373962836729837,2832589371556780384488814108654,309521907597427358463647727,17670101915454216430694951450602132409154964157882850618985904132753383423]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2799947325499010178177509293481464609153064668509445505615648335365115549216951608221343039267357663957149607277527110717138020006824153971423462011954932328771492139664380460677419807463905422683438459169327039091294342753418218320959458540747314868951301842910372557751477888566975143924387444334902279779952393443930203483915030284717432646873281143313653461394606046483540398834395664575452663167135229187203552919347526873845205851241969069999597118442294914973840211042592471623179807769045793545992345153227614856631051280378127854844334869929731657663227553569424367692530726800565733822883808192747264711540539013278268216497069662386147125780158284908803895269254015636992869014472103193607932971967524831104184958249942386012549890154078615709201464582305944002435515116383927752804479816535000955708478015457061759321594502138052484402811398788752272244767595564849994311687962617439589309230554897852130208862399819558955145448781725611945885831811572669929245866738074845100285808164284461100004589827427700212241409281127821403388172300572688801963087911781718151020541636339652592269331636283207125004888561052937379911444201510277683544833191724531160793168120900133479014055227740085951837060779832402494189331065061963867118104655344243004465424394965762079383545777862275562297685952323477628681966408205383315754842212460100703952112344806718179396637180029450861917621591049648049992268635587203528450428435068487894172404506847839234015641824093990169285510501056327898486630211754069218434983850042022503682181353923096235014136236585066307011833434228794386690525412684733585103208971467699705136642983143351070135328868527139004117908389205656412994454963799338454188063091548353637405920433627122178247937780942174217029109441265780593506852704789833789379916316788036370897912481426416791958290595513899198671499392711544760985170910375524493244908503647893327200806098771491367625013504257033508923332213003821087527662173760689396148014036118974863583765744036771345606057621420145116200416886307736545484064994220589190848862438603236173064717265698575019467350789588067233911634066118223845040913109994571698172028055838040087974026849121048295711833531659994904862110490828723827402508193501818659536748204151618090256454124437347302859890061068276582301908811751461928665277381165316638287907558732743430611743006269223060964698879155313059212260430380569036942433950060682248668773390363342850708587548922366718507157151425476432289775395624960838542356472678017278973962506413767864537404568881088374074084136108106177469344259104562371817448146798844204559232901054597743456964690353826599149059243492707866166492666504487635727686385024136140884016072271058809573516034613815397964393392437338325274662711706215482141901628725466748875513567997116816883399138202321992203304904210943958327177497961004788991494595808821856530822944968784255092811272)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [413485543209087237142274053,3387150241825214643048379277318,3644784427818549212905823821831,1862147413749195516107245573081217633116178,11195671072365865904995880461569725013209112615,347239639306561728677969769389167512243105823031747000,302802570039842766249443832020253789907651574846203934641194852804,2416739460829466498525267517894,28558900526089675536221329599488455,2831163655519982005919365058736333097771074416637123898297681392863263718325412308,146230333730760354415316930051254936026,896389337527061946620154589161432990929161529261875854148619212107701533020375854228013900286,28189345411296574562815]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 251994901993754897987787477587863457211664455345613601878061488571890307468099314779802086979206722307272710444780867081620537770569836217844748017800754496414610158433238521569059870253005042453848767017802067117530857914192518624026042628827713619936008354044321485114425431151237035510121295289593065162783274353704309400937464223062414452871983968240662175633176609848053800759038980418185596466859184541879470135608229534780449537179959557324449543785728311782489098387505259443642955418305111361744350424792115070590089115646924202394913945949349538628902744029185888513932960624526319791154959027633417201494180967178224652859846924396234736641074835716789761697077977161603270453128571352515386497063913867484873989468099304209975651168727019272419059873538670424836277027156702035557650434827639409032427083425663487593811676230335709207599563751185495450829961809035095374357916236786712231195519365921871126772779482843564763938673015151478812757500311325282836252586690436975394103042969978444559840888505006580896115960288686183504062727399489738998955232010136808460248566044894018098009357556978901453186172177205182649896342454534302511381161143837259812100763138553481930464679748850295262158118507183794339717661006455339416874788155581603918360423427368159614997984539502084099929949450612272035978321530049944997076736126934326856232772461587901821867788616516374049319594471905910069329960782935333121466462433283119323197508332267392795870928131849773478165671427812528886161348666950084094387906982112614388668633674636227119619030845766982223918591854493923346822380332507828297236850038547252271253140312107252728474324583993580726391946122022988389582586096447349479569023179336030195189516619115016769332162064353400457110441647294514328473642799339298016466782108154208943888579238761599095394412536964699248822240507885803365279860992101309660470370504208049884153878140201001760795672087254324539589862892511506510532784659109431855442257598928132321603538079677730404856708095292397638098522801503676511560203199042126261916804100878264253394225634778573002602287303620491574889741436319390040120095319911677511091277056204085663035786876829253593069666878458703940633047640945711956756109034009754246053429772450649483042371087397293823691389943804428937302121944411258978756587293085254929274924224095241934339209246517281523928323333270071363984487519785655255612913523371733360496067245154082997210188918944984520112688247775396816004874912047466359598864867177902712988804744077164500815991435181945929577850564618618678079603875391847014543607243439452170956437001632786777398458550461307380623749163338916861183825399752124289148421518026334688112432649597972731207735586971249954124108859552165883093055626403517734815133491307606865521307371544473052883588491607581)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2535598632220308038011507204734,10061125052635147214813601842750147,696978715322273232442685178436080498795292,3387157494051966757516339897147,1181544793663738137769156596524914416608190,144231542195280534395648998597890466751,84415795567535306351844551099689788362,2179035620733156281831045227468,2178972751277585727135343862733,3114378176120228208941897913736991355915814776842001507299,1393962748367875472442148667154574142268392,3040818390158665543740697256433776515102115298977188602868,288968249103578110230062069,309521317301526822622422006,93546721130923474832269878385766356003574120342524,766334739504525105824818900045373493057132916758176767]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1446633143131620314873639637933031308437430563435492148918915336193186032618623348513995877263752406351511033659880719078246365086372325659293262075416648552807415983449355499485630887842341581563206754911950560439088465873601650836187541095727389949374722077938325035772092635822659499953513509830235542759655486407460945061298510188444850161202625894094109516145776027431317236443366148948477085403398273612968246053915111661759720011225340293849688282781030418762983042866867506658513513633178588782637398171756765348190494922755296692411595868479159901743222534529150034408996258002023045901758055592962487674475832601947674626664079448022257918819965059763049356905245123473853888742553640028283734391296662888312742078092660011396623895793289364272893200153313898305871644419888449127520181171342073119843463706468414547758434682157449980645567250951707001025782737811109761443580265381565571053308999615538416954985487303627305109363449074383626905084680224991406013577006854564121210122058906765174061176375596918196336224350818012744004048516930740877678352526746376644992185973822682689490207749614497233499076004674712359373388590386452968674693885530380341292648194628983848383579451571139789974977568348446015363850553366655759152057246129953156812983021907217862837262892570352770989344841649780859363971710563335554966223879499528911260604743032992258546340414853043761135226034776310652805602156132781566360935811486795535776747791159241220917828524668891685975627830240469266594777350682018000030998157479633451719680543792901394214049322672150588668486796240954825516180619841917769689538662438968504369959902728478084305161992867276531643916837057310397433349876934395061317464458060350137036474377049970053110067702610591159038860368853403277380405272255943017488173724335933860764201593055007462759125621076733252450704732104114301526247074543269859951807558502343807096551868412364762381273091186816717822254924528251783585380724256938888862765528996102508752581631662793916406423024714376665119099866107035019701827644744021611371050228432374666522358294797906837158170389330577222145816413680096961816427777787432457883790281531462402958233194820001212305849834572328593153035427705840333233755208917660749715007818888268483519847526927832103360093803400802542174425839787176732840274442130148155552420035596065892644101395052629574776400610602191714709769136136684880847573359712699213616045711487737764300983949544207715315823769542420964195721617870609493549354264358521740122377808576519363534477841328779161042861628245425515979346560946861692096843566805879955947709567639112574186729207402856843968718084394817087882427916148999992372479030393495141145820093575852802308160759328962898533533512079800312951784884440252110847027522246085611784473575208848637800680065)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [347237080742048757736754567563094802536880564921885777,19482031696802539791444,2416724948111604731999782233174,1366659066207492733503746379576787187262551,9817637093724522541903393038296168,1584742191379025358923307443306,9817567764243519634663350095864939,2060145019929479674795865433245,2060145019929353439854069310622,1198433564971132767903240709545,124961793134527297363079825343017149904,2535598632220019807639113590225,19960030355466986186761991059465685,2535528504486714880661361878486,2535598623364970281461831853527,34388009956585592350169,3783299521305050683860203857371,1339510256959229231974047556741453926688221,18824235340775347997534425465775588,265995558306801545015485927,2139382853850444941256790140394,295005647204031174551430635,295005056259517751550961132,309521021757291680311764461,309521021180690184077534702,45677100402303334556138974560323081344960197486063,34977260815278487692785,309519841453951931620287986,2535528505667036179848013309427,2925361571267849375268637956624322450080147180663115959969184303212024,222460651078205554094269946,2535603466890064579184571409918,170156112898653103745509484648404510207]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 8960445268225096300656742743665612515240271432948210795060694230172788417468961573477247330658675039242069072087497245813335150476053640347819175517575983344663288910674325939105107388416540659530824050363979029154596141540566957557760727262550381310332819673763111748957948929830239558181683052635966872599410523706331683007622503678986385247793380801188881488856440710153410648403300462384158823051574104220925986146801193152922226258547691008542129444926284622336644309559080060510168166842143215616704153666295527360199725892086279861007853653820356236106946608041178480343285092766118528945153183561447507944567613083842153872178783382826790765962221328314919265132890620391953599219771026995667323407308997902766437205139279000260910142482193186811677192773476223490274673499738928434067147144496279936001817809697615341184513195382754044472652573399235346653882199614135673995168046132144065890085444093239288804134704249089233849141496317214757511637141353588197045395990302348748452110597216134169680047224499901929796494301945366046589624788654959819482981663106271449469281604424952790837013050180242728562243902677058611067311587120684666283112077623893725629058326088503559116463770636080147166252178592072939101341880550031782986278599174892949293236668218538938432892829831064021528895560522033864264019457138652755816753361168515403051736890316256827876250272197472889703678492588172812629270165208272566295232083848396009100048878193081122463249932390182609053401613288474394747855009269320933538223073519673785780206306156177917751692331510123018045028808906223117858712031716990221026599518653296279119047311336997401592560482278153915466363237566798548768518509304809757726019041889952361005098736662788378979345699005598839791233361191774176991272594373056534869447465612398321829416473143509998154938377128791500142193780443253295883547788400242653308329515470946235519938400763887205275713529536612558226087636671243495590054055346846628645453230198876729459343342476668899365134762933266482651433050025541535391423444621290350032804137244419532193914692507845002963385420758940805274399989163202848737233753702365343560086142128920164487840470847478159403549936989262539348973156252885127072948109283629535148818097657215998621375418896983667052268756527371590905683546264276411894333901761097918990618720316212456969391291097297234211485738360359575822356169034634809034874472136813109297053150051180198317509980563522500229070818178340294283585011140634061327736083569656281193203798605230989838633785234685890148003785909723728887360055294928195623201595539825295804706252687937312688730658776245132665314393293019826480051750679458777482699104254329524128643287727873187869208947398392584326987303697270005161841014157034755944530325808424532834491220778586050549828939176878468211778169349430570929086432691032771151879891467337157597583561343261810549430639671140038685825426405274404196945)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [696978715322273223978433319515419535107666,5665048144193529580234013366843956884307895897,139583219716643022757180121281525424900231462938206,6277850114117916709369285306512331933640334888129493657260,357111451358318765744732473838344056280612290724851940663404717759,51428000650072880389861045450094166037664872556939024005260992,85080896363045947382709650666342573764,24795396738501280458437,20284756968898734161355306426001094,35126762262324090005199,170156112542091316681658199807118730966,46773449817457150932455018066683779756039619634914,1862084285050087471287615645419,5321375302686963560001085047164045355493923541897766430515,34536232504480978462531,30587022612778262002377363609511772,5397422868256819770357688302587926526751827805,86599503255530329720942964101904171508754130036575,730409567712768916040561104438254665990005277121865660,696978715159984231752573828512334404937662,32468539656637070862273,20771663601974991489778396503762882,43591161709129308326954265239118322773213007152012374443223017,357111653844105123865232384825011294119479273064647802709887969279]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1518669443115978579687866051047112352239424220429705664934656902014596450422910954463653263674351980603918073599636569938336922648412129510370232745541620386915652257496408390575576117623432531137726714188571177048361096305884833529408027478580674015213652357651288266245884122309454109552341344734415452873685716393571978450776858870529088867887983277359799025644424506832359479267539995629405810368992692642102712391755248135083287916442815529382794037433988895166839437625687202401962404946007463066819129860825505490720363380514044967764214580515391596569377622931203312562265873911840726604850031334525284914319246227625362300206363441890741798758756070829272628123871270906400277527509697132480285883907157267406711453909085534731968554609059105380419672110842751726158301450608764735140815634230219086334389798386866568197491499586894757998408440331643725581795590903735043678785279733086312864877822860313016414578078827591563470534463566403764315200400063786720354598083902723136366185951801068985414873565901396198074183024192709778440195986350461651289981046247059457294131848231567012665320641738221885727579475667860048138080864196886643513691350091702125247493299988701439751296764630164633346394559530903036994433836929124099334494169888910789350806227738388669205336590153269885909540971986781493013700977757224473933820922016433294549574831930238398458186311437125695175063957069565911407750622424891579860797490997771910935899417429984650676911229857267012749217243737872569390764965133686541488601187364504269707142229075078305654793195654294010563252121545716447065073641350696685084407801905341155415462576014571404111267709047197219683668359186782740373145758583861718530428780224744374447977270030549577228571314596861647389974190100233034450794004207693712915790008667273735187376981376543500227967050377389827677592613853102459687113497199816563184763789318692929482593920274958178306960205864890653802886580142643998760594865025566208249432271626817882970221020575033480484146785691011216676269606417601328050972241599188386122383946883786258135029673208330477306559380162704896165228320541800659559426578615912037984936967854541709554753006539278824343900686447076819619717287485981665913759778215461230815942553705872467015163672323459688611532771568873386598623249361610040128717689071368810279274524856860953053459202487695285247318491242789243332816024142697658312178064725988220598740612874560534189699506355845073795728457303256983255733028311126470245451002689159062752822823843534702961947868080637523841245407259560850823197953433169938874216241420430892196405366045588706403128938887772129957420186003468967382381404614166082004316205071520207809194191349906195820615029808057694705802187346490870565857702827807961128611107496739911472010975847831515313100150754414989188052929159678499971162138813339870771641109)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [80388121296872661548880670427271409375380563847188,15254035992299359008612283017783337,3195030148126328906492228901690196185650369350346533265766914747197490,302266581756288517379811379,1941288267277288304173486991465,2476162995254988474420257286565,2925458656639455785458813242894995005009676573868978949596999860808191]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1218894975890976337574554665130561325554305433409413752897201776791272317433071489320842438137633944682632563001263693806326493935776059567319886406520453389736675838286375945691274391069482166270502596661792666546473427779853402503408362501738666149479581614206294082249328575605461387484595823948847686844557085614590764495168028532950014389097013659897321678668233270585754262085832506090948855914750563050143619212858320813971594346965111174161449848035333536124189303668741296286032209203369996322600960132479035867797022196383556650357443557838632744438306188447293181199344634187321702729895219492158385482672185319379898825092798307456181880587706254321124678523978225581844241070805205617831954707193377619395717775357561223803397577090383599956461395155970567120826691942867465809331279184402003500390625584985689721346109541951613028303767863720818498726305927102714176518568119135443763228248920849538518780028691632237119719998632486892366359858262037298455819580666791562521062634269803828759925007219093440031150172889898908158975744802250975449311938178844915476251044062428327499441380041882489553508329619188214591772013938597641466114296517058644530407611873545109831607533889832948909214615792498042669700992448975165249126912766091666420776878152368838617939471383601086400909725250074642785429563974913298280638175663069100812108062435906243320215432045099544293108988395696832473743462781506538206200620193193286274614899299276033824784554070174536784681283101833730703577586885093448537020139522611479082185964644932207238861698726046618301847709973734095966209599623425345204460883943687046286285357066474635094098975057165135996061826641987524444323377149635360160787488965917107825874248677864622353214177806566200686299122312250279010341983596600256767719861609777219050234147626166812535681317456242703555666396575361197594284977336417666460166901900394501030927979540912039934043060406621647241104078078395423698574864581695327214728519040028626647036583133680471876966852750239489539726915132860296405907675956362756716032879840469519462131193562854405422192837905178167518178125259794209959340657802636442852734828878628873180012787276397083124517593091171602249700493829984551316104772389336869898020786824122893849277535826592378464251355576767831163245149248048942797368249851406980826656396586405908756964233544957831918131087475963094744812484826407318255164423135932544246072279110927361102225371384142138129720892452173777755875237944226408240089460437001319446480314053685686690657384056749828005848611486121099361513868660727713263791484290603239442754785730359755265398673065693413989628957260626640193213961615759275090355798784769798183775989185594762208321434518501223576907437794005222200100980224136520478374590167528871868)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [649558927254815523728046733906167241261736221284166147,9817835193146799265425077967022597,1862084279737208899713297312430,20771534832029731627527569276627632,2139382853850444941243904977702,377181790108729808668262399002499007454499385114815298,20771534851374907582130056791616346,11419310148911515955226479741719239709822774116,24307782518515048684268263945874112152028966730574476792228853,84415795567515961177024967877585595388,24307782521508204037521953122355258689431914354829826640243711]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 58627629925341076224516243283754846123529421924143016246542077538495717557037999283653682655413671836493815918461966155459406682459435313257024949905663652229773975438709064463947511608194046610651887614260927674167023313465699447728500424563725299846733972122923501076333957978101127142362755137650999339240424755561132734646491323678799493048510064198627711629328009132721546869645584099356881980576735016218855015309226901997564145102230516517324339512760204357556050570717446345115222769842036224626337910014433792814983512773058303037865896763450982949961767672396961042938879219998466981170898051413716212752231034885886475741254817496261053432450077434821801964877630133092724598062974683538656204927409975327610428139322411131481946939667050492443048034871630423714216594082268109252842803612095307293964666054674313811339721746037903703667596031782667444406427830693511664180440551058440190568062248716235664481111559576328072115986722519077935299065767913763119421771180811962355706284729560398483240006930456835483977854449889475493574453237300075671087844033606805699016391365860197971856827083778326369056970041141467099129494225399894517403520632814914070755631345329985872244680620512600885474780933498934309896404284522465495935866886750176063291991864103921029806757640374107746553436990569869712053503173315759590225412678369152979682967027196525659223706509665078072074592347877605837410896174106613920534906235195399894232815265458969406287573482311838214798196955541101516776042624020393228182747069192534210516826465220806412094342704741862809708762649706211734779874854354176797680710070632223531144397033256729737201984849189266462866758454407780382244162595885661400238635494854668650430443785780482272316280539717229975410800661395500639968806859782799026648885445559982685205239097869018295145476580817135311141169715071872502043387206861045952993354592593773322928952860668840341860306885134775584172840913359775145336434684095846730264065467488821486452474572433451560892717678810127857435242608398565103193940138446944625275647953205800489635046512492185725689527132830323604069333670428228251830163775267456535355561949945414346055947760603974386523553967859588507642610647086695294312072326183283389352533835804817958358189858125477644185243720654604813255104293663176505144075779553890253350097383686578844386709271586571610693058800923178676058357453822138921528663018509408641260822366814998627803296672721308480842980919268648897133364046701974538813488932353750156661000644990870171872358000508327666922945696343467059989242568265757419689033035006946993971431099585624486623572572536142888787785298658713876102192098598797459356679956413294616220065513068639495324486384523277368140654180979974437479407383044341309772117044374458216125173660223217686098914266367726847631157756712)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [309521022099644417903717591,303476393019532904718560472,5174235712618362273823537939236980712305519998,233961733647573330970902385238375165317,28041825482103433358728,2535562346144171509243148299661,5174235710623303325661587683910740467272314254,85080409565402373894641550811883793808,27586226269962689948646768565185939,1938474340153056685617284796918037033414039,16714448743360997212434284463811992,5174235710623303325661587683910740467272314265,5174235710624358020869334916517878543874715034,5174235710623871243038847276427703809843850652,42387338941428094766982667056749941996123255401885,42388587913835616990892496123312272600506831138206,64678985735390127869118568923731066922081016016287,64679253344332510236596267352350338702419087781280,69061126599597781247397927046752147606635752385953,42387338957769624233950156806183719229736026828194,42387338957769623747122797836492209307762160758179,69061126599597781247457354214595127527279450844583,64676621834621012140125504475938191320128216559016,69061483580314968867646885207235377628513275407788,64676621687605072492786872548603298530074694970797,4305962470803565999,47139003621841822236967528156577077649941670849968,31879288692395890240946,5983569022246630766029884250516483240440801864501252255155,27156814112127991049652,34241048387993196064181,14759124775379198209465,4340548242151906544858544701751943481175327534724090621370,6056994134851264485225567218337364279997837165343996571067,4365008292352928348373810715699579830079672564749164539324,37783183533699854134717,37782895303323702422974,3723869935315049448196860079551,38169094537544265632789879297856679498830834894372528992742852,51427412453174676620967420115612730068625695430887774865255880,265981981647278481251659214,297431761831604795537124815,261150114426746624975334864,253904972629681872006573521,227304325025471571130576338,36963890902581279413810741171608162053415264826237794857971155,413471373767621662277955028,222465965307826231103483349,2139411868069124898237791006166,2535598628087192530390775524823,2297844012811094458693144178136,3248549315490802066600730979801,28558890586300848794992708804439514,1524572014448781904819577396587118719561179,28558890605644399850649508184583644,20771386279225018552927245278473695,579253160820191866158231849598842359079319915619443450862863838688,421286129290065098112116679238073750199902060759490469995168853473,85080409585238430661429841973366910434,658863766751411237172820705648734217235939,658863766751341904067402171331178494750180,5709682301696517112868875247692440453545356773,166828499292906827820281540474875932134,11419310151569972006240404144317350303599652327,68697178655777028787478081652660004282267376184808,5575817920203124898698347434231942282479857131,36963498580728200712966019767124757371453119662386779170991615]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 330600121172756837305966835232327066370654012725118428591371583763246408564060960567765434202131707677019121596804937626783021966949842771913704492946176551350132609294486069442561071935205462487583640235036162711470980521717041169786055190069929656469247505046315165331182188853968631265631792550049677948131025890542661114977530091065545245900795088088702894963522352123881402295103925374669060525645745254410318944572309922934330781840981537888846320179850007640674324426387709458784410963249925775070710282525855374418570219460092051319924511726324555137324585143001776359594949737503148434521433100471309200092381816769696369904854407873322663507360334669333314126367697061552168448640541837949524670019648962908231853919763861595179733479794454654420481357474607589546599394052991531468762118518721261023582186011271081601879916773554913877306395226859234079058383823790444102784143535919175368001459871068304166231920246504098870321581263116270091570288733180505311747653386097126234718260856431880747598965980571987825652369600201734543849418332257926573306940315459101903483415859224633436759505094541458011262706822836764858734323381268956543857095958682548393755135268413762330786426622094050336474992452096396071687206602406273176334955671857676234962290097813671695234613979207239449847295765793557797806648427499593693667012329387876359163897761032306292445422583900851779159244539286627444586461587705671500271359864061292849247544537478918876079157919484657862939671479049014197000353184912840138734559994136061042632965694255081990442109653602103958167112490132052794026454416771009845397911293136552912303600735994308535754521680768571832972682084786376782504973632878380100647177997340036846319766229307703241138215087905251703600468374215742050264964179524886097641895598702283376568729844646807774646679336735329059617907500118595983653297854269544101715550436642908018282732366111310904202091920569340084768090960497519318107369118327797111985790086865637924533203770663634789132366637232670618899260973867393626595674675930513784793015212123141354611062017832712200409359983273381734491782431686735722908549928668220327823221306813387680121160030482732564338332801266120239723857095972130999281041524754767737714404780425340980696080101311970262600157104123518463394612492153578120353156519954373715989650488120748652373720328915665467909333962369471051304422590548241319459754815286728920691352722995684485695685004685226617933160156287389755593979684995976612204856338233429761404544984899379349850109203664793622171818803448945090628234655156705131157040498650112515565152417074148104882619987131938871546229411234112368642071406977587509732677746676841235254603681315034587219877964618198687434024534601628720912224667572744537703478430285808050474439930507842616009383681953886851877643383016948984248048249724063026432729729948634481462008207350916644405449438837886444552998966330400892858796435092866500588330470810297081456739164596108366299964074446767839862635741106968565295258229391894412175454089173)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [51425940982052267832478979896461117559444988989623941487324704,5983425351885667012476399241526240723789095678070466211370,34536322565486464953900,505897335434690426851649634405777401725729930456788526,32765308862096431935024,3776512042073170650762710031708695301177172287802895953458,37780733498543997513268,193450859274640665521843768,297410510623926146120347194,286547592640418585009417788,2535582907033158461037272198718,10385792183276656951541931841318463,144231542195280534395648998597890469440,85080409585238431694609639687687663169,2535598632218290407786259181122,295005056259649692946296388,28558900509164714133658722028547653,49014700232103241382738099342419560588398911539858097899236937,295005647204031172940557900,20771604154251276929176833787719248,236615970838519643366243419429390413395,49015239658561003558246907184137285957862004756926420226338389,51425107286519105383036285775006837187232048569246536425467481,51428000650072880389844709902234229990288959264212970947931738,51427314250709269078577579070512874680195574890315692038614621,739374049053923587262711245436951403538454065889603167,525619979152993,35356560521503432957531765439397980979941036802500312602701412,822207278890552744608516969918603631160943,288967807390610255246847600,2965803137375832595274637926365864196650297701673725180502152789028486,261155132878085723250519690,86599681677824140808476148969511731709579281198744,1043055927822996730052301879077462247966853917839985703237874387586647299156319902755683757757,51428147967197443163818406562915245110476781658663565841297089,25312216935754640088442716693355938856959688924981256236756682,234619127048220928224491502469831618254,4129916686052077215054167699153,385089046423173022153554193160947752032430377207441367042613243608,1897253396179392226391680272956874196657504171745199070366084179480847430709342016,14026020290855638790097753185530203199566450493381980785175198247925510013,25713853274309283272149222802287151239302555786104637902483349,25714074046462656794605178115495172888688133722307271275507606,295010369642523277441134488,309521022099574049157312471,210647886292932708255553814027103355365984351897755753101708685308,51428000988342555538655072590458860905705746933650064500223999]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 107560234375542324465768821170505406165566761694180760847670136612377757810754987789325226496452549101316770927888713858838643951479625748322500800784061861872494796225730201152186633786717189803604595768528873047331231335368233594350977368203463122267177323740222922183936161190399968648641836678071004682753531211659473206967661246765120759566324752093879895993202055464746321538928970551907128119597287739667123996660089912283616947594077913853500360521014822987268588479161981513952637545179596476947083519718945221170133878549116142620375843474316985413101887617737418266771551626740412781026762067739413333483990003807685343443717944630448649775863145530881746744327171940780854231765698848517565177450023161658027120911621209318821529562651004764914045745733878261027252912881886547774759189373141158613419946997612137362463422545270443658349086613494701994268807684727939113412615934376041559073755487220858640093486463318795766393798753939273802067448130969909666942905867070770744088939127111558678520526272401443916974638882377734257365888061011558556241005455562041349886775975643594237106310413517367465612039560828172568206132836048244230937118416778339309365608756643335547602608897504086747516612459283969909160051786905094994243458376955137206036221426039510371241139430892947293678352692021520871412102769226359316122836195414694186754475421847930012162292489631115145534784640878047436295491945165921871700371323008172672643975741482391661945178057939569864842729673295436109656970207806840525853760862407756955432500531706378988737511553095791841532357173849221933391364199527443530230021716401030692195747945476533230654852194952434559451147315309311727979999843335718374106345211774737458117681127375833702359708215012223281492446391292840549387734116144470560686305711181624794480390718017932803887584311850724819510363868454196689336908268075538079146965958409067943971586148705099506513886750762362196768370263057513793946631894748901474932859205488630651734032521427711745988206421030671576844279337910976067116233645909981118068606143254268906772469330278806135988291733429430418511892609249116617650066968427248808069015186644273816472360303756723105472326999721673318016218916119073650214552781800009190354090683434263764772908349918379640977971195782177076538238830516552103791855667476335048013370471885427627243340327296963603074883463406694247037278237862700141924438813040019845032993527296037744692218576286248218290869863898835943763679012512983365850541428524085556070276625201386184131921896524929666694056890969518459315496677780161607584049627415431540003700980052618951899061519053849970497816106799531646097067288592547285963011065912958494581621707115834156379870343977782756448255546970289285751332943931485322705635153090593321348087063903001394502265148477628983204881511835087896224927526119580401891425556209045651810984403553750442756603333805385271288953131724744532985410991284103135938029169929240056934)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [68298005794088965445910583957456275174359594145311074501718053,143572526677257799496838896751829086353,20771623995146403237001118296862867,268400128506448524370342077,383166272555413647336651685076877863891334764664385753,25312339547381858346903090450399146253251833260197271172215003,412262447948007033103249628,10304612998245521277973545699930333,47006027676779502824686800374013226229642910410364492171112701,401529026903171317767547076047306071561296519191245848303353655596,3451080531879986790372967418372367717154812236123663279901077240213821,25914720565767194313063919202461538285116342741729589321724254,347237080608217067943982270629965648343538218706334099,1017766366024558415000062848292608636744325694394888630,347241100808182722704286908203878910985172286825492978,374186806495652579807208245464669021018568715120341491,51425058246661796470221901846217329317582055557657580445823477,8544909734584319952580188235366170751352623589571341449913601750761600520398653826501774464446975]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 36836156328598036781513189641371990327500492395515996102699039914297050432082082775048857261437061889240749951140398465019870601499766349114380490821071542552040377761822306308206089925690931142274293490063013547529877203041772177873978593438052842032413937694485777449747098524110903055987328010832328979473042487060024857176656831740284110794271612086200961503297765106464112810445064860902698207826452819546574838212486960264208447088978156002517498556387417678115289701456929338801096210638708422713917608918542245301153355203190654675746711495115606065562913715540685649779431357163337692656145453376700346719556764658583656782685318002738318608874279426185732289109710352457223172939392978107972743279764841946435214778245276823788539782044863540397545263918875216047597945344380456324055191463311570277814272134276204152622316312045563017466703885846134679556734358661003289073229267985454443665287165457644104714268442180223975812540100280639556040986719900479052627569641149077066948010882712940417299819024706991157811983374543828978134676580301781748460103784665132834256951265793082823882238419910361537496274289241357499727828280451263105368408906831712531917102386747561407743298903483248187797978233227929212045274868471526307610840494501688519469571369932708962389820844751460735726169592717638739919422449336310586485279438489303902283287996646676038578284434813874141636829007837705492554190582164791851891830186517546199267534480681363533681469801503156621928525039509261363163124900592508755904419622382062150467448886825512463747234693418827918811113130978977227575091704034355983734196597973813266627398899014022795194549422327091974043661923822030128556073758959062843978385392081529296584900250754475974760399338297278008035282713707683965882807994073645355716234055460504365467071060676912574553208340609506490596911272616961719048801590215086232324774081490655347345525862824883697768904976084772479378641367820163407696187770949957036558401536443106168407503085370330198384623268708728914447648159903224222761877197853362563734273347436838253199126617178324021444112463564119478069715965474789028621777526926125508530731032713044207325072719069246751095293718019530542151383382106847142371827581090201538364908624959999486193240194595979840990532228774028496024425561747497795387832457783638007249154995854929779030604840644592789992309737405885716476751345913913547278593852280327615543570407565356338176874843210368993904445722478725535182451949887449501714199803307027840858918239671772609816742538912421111212035824967064666455406389416040103920487946289964644673795849369449812910063084721949465723731189853180175779743170401780519572576486697033658166067733641758184083453774639705029394758063711906805352505124217823663779041774054640978813520024429099677768916895576254779654027677276)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1344880994886811948672336857882233263518235,51428000841638478491931736367829217819157159047558073107542604,5174235710623303286036625946792049825139585661,227305209928726561501770420,42387829688500861765255017420949076565653767517121,93547256457698592356981539955834224057236826649588,766293447533346732513729652544877883428663900946756600,4610189620690503471692319857070197783106148760081126290431]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 47241683300161091992426287964712868571211217728909101683662474692257444517095159362662703528041877850250902199276314062180678865045881756522281211524121220930977931369241425065512886881878228750100116537745366340540582201580117548187396885120375707607513068856205960089804855250056800605975880984673964149972703507954833126582692836447972860277761642580536119005469718046268945690230427383505438462748431938133088738617822928677309730552416378624613475378394343925979131740399128193731111235273046512860513776551817315753610077949458334577575770651888974244132181805320699282652536122489362116024863299923420690615188396630027134893897748167380402414122476559483598822970906911644371652348429717250236666430934205882203785927252266146279930686257097200862932663409111037922809850757218948119716860331769661538743209210661400651393991585832120450837717111762718472335389851026575722534486121901386846662824084897692565848321199169350007345580085592752014095303181152067275770956011786207913322735862364864773074224467945511827316834837905848480267397194311505251684613337584297988848244550182757607674235274517095229876692031211505882745607807660983264823026385290908958093602446824236076677747305288398221642770036502468033457924619051234149854595772457050950583964601219672257723988335842052210807520934097050031937716078023780736218700945042666840957768032570325288817580850097526954144237757948198407234491496582858829051313035922605880344924588804448335989735714367592273371738584339278931118986080058215028185511120684676854363972510446134408926965070342850485924660020309651914188256815483789117963201688598174650363193031191272124385801529530789205637273590534487890140245720588715783366621471194099880074390151207714852031108161110424066085895337923146272011453036688820445363658540158820454450679685343426863539527591810846983424228925072047501128244800979177633190573354497675476619755696661611225638029290017474704480094796233759404798172474145967547336583013217006783744993153894282278385218433890401617780403076132435256380845456016455068593847949262839966432113853762247824806207330789519573819279366771991597964375912932331034625430268110854988376941104550421484725389233762012860871897783846674881071553271311551648118779444907704297583975330835601785369111672490886576249261708745530334027250359543908343001467038860353480320451522654986979457164955010925360944409693549433404499608378068787337467200062282699731686822825578229673770851575205305143680191419442345311863726580158390326315177075648364661980728258744317549960817797429848184301607997000848302002626875927890547505122212932256574127952527580358722395596839097641050689119283465229288664586928621042815696306692895786054604252031887168354036251899392260058362317089505434932003868953755018342061627791670823339544848665427731631182056)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2198845085706867772596064842977,6301992857692168131526273587518393237436665490015753794801,230931693194456982004692215,631620570144446201908767815770512552031587,2047282951019700642847627868058064464409958,383169562316939866095485651876861592372493555431830887,5040518369665793692715454110888896775879980397,309517479982376745077568878,32141850767383842775929109494622103486176769221637259888096623,332926111662015836293449902985990341937392371429523499356837773062000154441079,295005056259504555800032632,19797493822388461071114506871928188,12981970327939978393006643297940882,383166272644747299882741807475280355072683062849631706,2942738679563404124423276669159195913950145635177526916601,3451284598551543932403524758841518084294497540569369049741450292033023]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 69243534863699059932396497016958125530342371306433730592643085919784222366934295981123870010882729932682088123970604277520805765586570640141246650052805477740859231127504590637993213877891064960599150311747942673320369983164633116186472075615540794101025636024558156902135518399031544873395586828798047770928477735995089230699959739789534002574242372318683900185498855357198045914783980353020076847180294326064223032179598268370232443917116102872958762652860712286564386247533850274163059135550243169059952845739087516679864692015512167880644659209080410368684848272438108858048111527453805122881477104698581166187159119476756368592413771993505119860711923981440911339436702059364440264757988730410312735745649478388260154547685277687547948808026483754908918157497639106222716192892516944384972236517206247930133370050929358644659886472872184466600348154661949651892839480211532241279221860017073513838450475611013731824186423701572878984825628228431469069720297048178597953058197141940220190087164283732360560245302791305637817339760068077406757888560124856978620786968726787271534334913164614140972381929352285286150092426515749271588781942388500079549490312895258642463190762037693943287104374753900517202468916678417007565448741183227799683013023426232885126432644837915840758647929794100584827656040501322901328221685493849653773236821328284137528236799771407379608071897251051040009692222269906419439693686533949605162524771822116959260972348040124389758623679299525420429435288020169035240160301044634719195938206499821063414524034210320814437645880093131123391162922011352105228603153156014307364421803792123072448288492164567393542517352099827798559981453129892725146797101795328780629874210627015102963909264962012658140477818376898275738330453784915026299103776159096932519546256063186998313873332205369341735634563085113460378579851128570817426927757075556758840704285202953895164373726909125579340956342112160021884749381229793066541765692773688223624562748683018797781318300204886947812437293576170897973066183233613215426070271433086460505444686086463404629482132209985001145387236207619175999649407047514196282993755908551103545103103922180464750580069737824116272693248590752219299283350822180335997615453787714597934269382362313330427001320695037729233351532638864319281054161588713369623774579618768628902725913550250592743283670694492828226689294618386422802893261210200934270438467786537955774688735152492546471199009354966101924945184995077004111214561044215766394758943445039790459660119898379187700862770636400142420018727421496087279981136257314138702255913269564028771807938622072356107946974127554554406270338330650261968810246439938784418916605830510498197604347454179749425431737288559820817871254394597970523505772606031435183452422788070249015296400821342691670201256519904735546337426295205324813561212206111276137635821003504980424017158694219321966681851738812652484)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [20762677417395549644445801990125371080190279162503162109363013258777785918,2159119771468162565584593778243,5174235710623303286036625946774033227606849246,380173117291493610707072006850505525685132842888263401,383167735439827854960109139043717628622105881602094932,2965908460113579309133962790560845560022862859734820027202977889711963,205712176580413737944270973346328593694016606739640347302251657086,51426627686735265470153283482066055516549942986903091505461119,46773717464511158395077826821642942645731886036897,13114363926197783905208646964680878449650604545764921497027803218706711737246901532589,307861244889242752990981371659538766916107329691161669646743348564781729615471753382868427184756422017383717738313654,14136488680552615282707080768110615848738256549234350732936711758080571347,1600881733752037547493720299214730614868599790470357644458946328715708819059177438,3451286242650447399474423058915826242341905874027568578197244579837922,46773226782777258386970113329810858101494099113961,231604941084648274224327975197637018738037347534977960262436990823226889402350,315248519163543843384744711020302131745973325137315873949003918344276288057617209612683832206552858736606406317897722,3451238518798601342985951018713028990423390695280034346285501684185087]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1112291214274169544603826286057142948091655254207955887454605477057864398989282572355129132851630912234693591302708600300816754938702066756038992948618463989080210877909246571614208112860551902145946684888422065216019429744006859651896652892951918263936055292989316910236785734692057294562125056100956450021859180995476941995149400219088355023794311026718670938960522146150243101241880324780167990320005697908047575496286887513724635000870367567265980026728190925636236394295109398114201443853998840493758821235770272031999654137025316382557152957044179443261925368734827414047667434182456341644636356139515103045792210900994430692630442895672969765597086919182551942864484171991654846545023361509080743237788285453156340085256535784857761085229223979104425767803497639358389691511753446987552591433144350438683541968954576547008139703417078285920729631988306544027268720253546356247774445959909346319733619015735551230481083654151810072467849928522590235251621180739809909380944245671057780547074457007646439636235189465332788752959566625983808540523312919074345671696830314716244254028479702224876035852255785544917485784638510983913737088748287420802474410365249327544622432087194312896816131770998257178487241637051354123622194785152762986496583198734914707457256899288543455500186879628299501535712106671663027280055862537099168242797853956138808047623264199701686802524270095517192155458044538269423754502888976937375282814832164186040514911149234431464136470489317728876721916825539895998107819263602774575431053328540555625693646150750213586179197620902486466278560987436847269819257519757701381991374701814932029418739421435167538325512480551066258359628667220527992384953091202895457925402379778495195985379384759089130957738761596969258612139917416620124619869552220629218231038604661014642497220344420600612003658458573579246471294263130196816547860168611022545200636961748039288745919422924167725686418369127251095366807325776877437652205268043108000038022736253909771159129461831102103088894377019487023082140310824983838364392373544714163115695452344507081051168258850927272543184257416044096944492879039386953494897546013738441852590781946624166896891451819079986171280141874966371954025657682284398566345391785334410970684182311909038792764649132555507279867448518303829577852546876843527181945638232967992357788947316683625457381987914072144133588914336537033436414724369767898653530940016384804076667249825451257913049481434908273476025657904054324705515239136241845720060118145234513115532161804857687144896343984404116339674982175470385942510521593825302782606192154976964134635639367215879067101001413599114815189894556419052447676059311181145444392324631195595361083395536593104352559377387094372931477687277229035184969973692721525185947829378556084714207590504317211245840997818736231751912)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [18595471075354700085421,51426627540057499824561291307357718848443779630776186008959150,46773405205057110876518085128074308004064805451961,44394802400705186160362691484779271205574912490157507592485121,46773226630302176358789625805765283460412921280950,46773628212509096182749500485257034487679865256421,383169196941525088851885385747278627874104131543300607]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1293865680770001136409494884114509916201752908842328504736275003397363033201408197820330390330015665504050652457458789289351634587011493055564959643871987534810611163386641432564618104238542664722855534937444439993376445985670894708335745955368101632395227450200360507418400444577779255516533503594244578133345068792143013866189461176691282960943531228368763164991639701882621171782446100586322701528327757782358293258861490895820195722263029361876566050252698745530007438447897642430903504946281805955801061705773428481641755754543357642214929254557638908111587880844224834472950183922404068635740887848528537261343243526864412688814499849999218102283185019364993316966517206976200200964872016259876888974136557471841403704025529111437596466244571868404309760588369078225139745593143629550813460681620682813476702863843907873706668270952504813076197040787972745181482746105355772342168281202199257757066577743060001949443536924004852388220048435341185168534126840278278335055482940662855556516958987446155439939719329731767683941297668574160482957857440341511760490377274684352729273704628668373454840731596324857597430419801129627751773660487424840794534411950127538504460356093782125602681931559968284274944435569708471809201881617516148133485736413576939995105517392965594895078700076342351208336661609426262574723211610333718867160170326266379320517754555423736419524376155187342492264241217572493227565470598081067697608943713637546997822453041303301603495115576080899315669031205001326987108171904512356097570237350511620130558285093581286103088821573138123791763270924038141741355999987137824306669571937130133087796440735143423569582242152365396648132671487930970070861463558575854207701537613927498151389701970914325205115491138167354814327087564614532742078208785862521931945364996074646126791426828448761619262325874697980108127015673921321526053887659142772397236689544446252165442385582669408339279220348534950575561182302090688407712654893050081973943817898558940667884847489214965124130156408136233206381054534518625206247862401419587183038618787554624756713430084200110004017470568784502511948455529572667614206687346564885083106702000558478451593508457340247697247521602900902829118816992923707188164423081325751044103759267459526241297284297309552651494046224664873753980921504024577094455000505787759788647061811286766527648837071506269724897117871391298751285428755003319599141826920226688134094517329193298986487278934243918491932820902766211547687838816287121903135661578546739222056774742328832527789907632601535767901100804837858728604020160948886619500102399587546675541633563307423166298402375577389769232392596839302718197035579491797598830721059476552246696657822884481883371013526571840253773502556862980318597828844525743972356816)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [5709622391393983970435052645613748859059763789,5575817920202800231585838335977858690023881459,5352810468217494000170481153251375074964077478,5174235713282976271711158844226831423079906231,1897307673942132029580257169202304069578219855390421299116697768027093172427619280,42388587930185122312602617498277817738603765365759]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 44102741444828006709013845854272482515576123176065597811927482020146419496310532700940952603155159255496806239992956700622741166243754900264938758282953532686487402385518768496344193956205610456372973810348562680954500822440711245225946391058653322865907406110283133916318302612768699945999447153229303200322117774418050144468313667745023313696999579994350129836231161051810678176158216676561619830036807995471113209184892363401897307094280611016327474985373939579729077343913594449747666361030775949355342240647818837146122571501440282854930409227182526722122144632780944906379320558806841231520248340722895435429889991347777505771787656934682185225852253674741566981791489023943712866120774549095841373638861327499089860379499764724105503565955691742224440200336853955591291863309508372098149374161131475857322118979603902162883055015782837789433314068530996415217185651075432126100946924753318346947520741972084862283586004599054160028803916471819672092868098655581664480084581102441733682065478092451988306120813459735038463277270468020550691717399943040619771956937800335318156018148266178429169716414467988735394596574487178835562142727335132842247133233956244518428935922759459461597148392872779320247263878507610859973711536602594917443978228885705844076735838185118503887399230123932466612253256508551536257359037733198176786814911858823862152534083143365914289697905465525913665758459610310820252818126226389703563977823532596562140473674942899458182897766768845879628426043995330551144787422501236789085936521041289752350969694106841688282355213428324254921462987378053236296072270644865297312189901365775945588769212903211305162546683171190582488951136249062590096115726268540228491344462653536959679295473040974368248439881317794093295296292871172208954232701523511637970383230255885277988892979931309883542478562607868032747787843200044168044764206171098557742038691609546074722313795683522222032801063740427147688327611689639618008075208559762525510512094201645507150843037091514575710335414652916896755922642218182802192851993114303281356236115169830492038997683817587735810780905191181001177305432496696709929227272257933260194290592630188874715046431319773182213034161889375271473508020401743365863755886903928225087990149820007811645168396523625469093126748734405993558669387834486124638664093863957849647058715066059437632840802627590549283437008177675996760817533371551117423470401626801775715023545231979291838329573617492978956237044454118739388915338946029881116873144851985763191567031481117166075586645276294042504825585278517562314099316592829194510772466663827061981408049444697800655117845378889490231894760853092710785421020453165691065944772836260335806530569168753458639831497541775804567840975003632526582869947990727144608791652244)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [77102120378960718006441383758632516620]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 13 s54 31744 (Replay.Compact.unpack 13 31744 3090590928061767322015978614338972181868830356264559970930448265025)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 83076749775242870590071658282745888 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31756
  rw [show get s55 31756 = 83076749775242870590071658282745888 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 2 = true := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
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
  have bit8 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 30 = true := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (83076749775242870590071658282745888 : Nat).testBit i → i=5 ∨ i=20 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=61 ∨ i=85 ∨ i=116 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (83076749775242870590071658282745888 : Nat) < 2^k := lt_of_lt_of_le (show (83076749775242870590071658282745888 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (83076749775242870590071658282745888 : Nat).testBit i.val → i.val=5 ∨ i.val=20 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=61 ∨ i.val=85 ∨ i.val=116 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
