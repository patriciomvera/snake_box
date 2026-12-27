import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def a0 : List Nat := [39464374273,46181904453635,81366276542468,151735020720133,151738241945606,151742536912903,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,46981746713,49129230362,62014132251,49129426972,62014328861,62014591006,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,103365636231210,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,420063108370485,406868430917686,420062570450999,55572860985,58794086458,63089053755,58794151996,63089119293,63089512510,204530908565568,459650896138305,486040249208898,521224621297731,486039175204932,521223547293765,450852653797446,521227842523207,486039173369928,521223545458761,208928955142218,459651433074763,490438295785548,525622667874381,459651431239758,490437758652495,525622130741328,455251237245009,525626425970770,490437756817491,525622128906324,490441517404245,486042933760086,552014168559703,486042931925080,525629111111769,543221297156186,512434433658971,525628574109788,525628573192285,543220759236702,525630184984671,521231601340512,521231599505505,525629647851618,525629646016611,31947657316,33021399141,31409672294,31408623719,33021464680,31947067497,31946543210,31945494635,33020809324,33020285037,33019236462,26577834095,26576785520,22281818225,3664450022650534889795930886258,66311590003,67385331828,65774129269,65773604982,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,60940718208,56645750913,302267762492004626020765826,274910391472259,266113224183940,266113223659653,266113222611078,274909317206151,274909316681864,274909315633289,257312835670154,257312834621579,257308539654284,556419732115597,547622564827278,547622564302991,547622563254416,556418657849489,556418657325202,556418656276627,538822176313492,538822175264917,538817880297622,279308438048919,266113760596120,279307900129433,560817778692250,547623101763739,547623101239452,547623100190877,560817241297054,560817240772767,560817239724192,543220759761057,543216463745186,279309511921827,274910928015524,274910927491237,274910926442662,279308972953767,560818852565160,556420268658857,556420268134570,556420267085995,560818315169964,560818314645677,560818313597102,552017925607599,3723878398533908750322635641009,295011697808224143180173498,398064284766400,398065358508230,19797929666750622442888318721102026,468440545136848,30506893365331175986269552153202900,2416735833167861125340178550998,454574999821002989960433880,468433028944094,130083280804198016664320581103066182614669075943662,3763492480381300689685440237807,27585315141255268490995351576252656,36011917996005155180788,28883389355891336869634975299932405,345287726633211,252565733509590738456048842815684120830,111413072127,102286266624,3773396000105323967916475683073,25475914766627096899847914417197314,36750057930947762262278,113023029511,102285611272,468434102685966,111950074127,102285480208,111412810003,696981374102783361978077160749058582122773,101212262679,3733781917667420008022474756376,236619865813851644096680911161841193244,32470161148251430588702,295005647095979992025796895,250568889313218673551303019961871634725,297431763849446150641553702,3723878398533872666546276143399,3723878398533872686337485443368,19797820673622551787526058064613673,33207976841616005435692,16771336546733791791863159814881778714424381749,112486027574,101211738423,3733781915305948501027127824696,28558900489821163059899554081837370,3477198968457204027,20284875877634163164006128634532161,110875087170,696976719776319439693567222224401157886279,27747505070471363116819264557584713,3763492480381300689674971222346,32470107067667943395660,30506011840789485334709264214954318,30506972598331164416485742591906131,3909597323735077204,3723985993964926163634930585942,3050483746679072898637832458583,111412285784,3773395996563080669823899799897,696982703574168056091517481936670884893021,4179440331810156906986159477091,309521907741522755330183524,3763492480381354750475570647397,85080571636512317136627024050283909479,2466237714718169757560147808616,257530126738967899341623659,2535602259293131206185735328108,2468265072334999918,3855294611787321711,114097164656,2416686261009979831326678323571,295012731510465797989470580,20528215269236653302680787537269112,3603145811899355513,4107722697297138042,295005647204097169408266619,33207976830610420044158,2416685052970198506357725467007,30506011840789780536686226666983808,30506893365324092436534248543588742,567352831906186,39195906446,319167042423459685991584143,24795162540335207420304,29517817253581004345745,29517817271173190390162,30107896891158669955475,30108185121534821667220,30108185147923100733845,3711313577287061911,3711348761659150745,3711348765417247131,336094070185633119124132252,26861305980577678692765,31584104822205959606686,31584104822205691007391,27451601799733551108512,32173968282603196322209,32174472690159777059234,353021097515452191935173027,26566410312165588341156,33649960036470056161701,33650104151658132017574,33650104160454225039783,4143711926126645673,3351060798986621355,4215751927441756589,4215778316257694127,120960507810224,129756600832433,402469848453554,411265941475763,398071264022964,402469310534069,411265403556278,27452034198080779260343,391704363136410020340699576,31289353326164871090617,33650536567599693697466,33650680691583862575547,48110946184425621393853,48110946202019418051007,3855534333513404865,4143764709665116611,4143782303461773765,48701314078768254816711,4215848693592887753,191337842971082,200133935993291,472847183614412,481643276636621,468448598135246,481643813507535,472846644646352,481642737668561,32174977212080062009810,508035851194835,516831944217044,516832481087957,4215875087778288087,2047375332365407694500056957029581749096921,4486062474086584794,30992789678531565876379095108882907,109264081372,38223563444901229498846,8600633093964356975628342196834784,3763488852275532137509664199137,2069153403604909313644324564816465576989154,295012731618618168333963747,2476177509891185314930331718124,2416732202847744546635873948142,899405343494639,27747505070471363116819277444059633,19797870205724148533510801257304566,101211410935,104429883896,37635699906033354150394,92082573820,20203696715578226576055978371224063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2579756642548186259771711528690177638016527804777655748594174445590082497363813453082705049784126571591319659322455555034950529128828661102789408312742143015888549083524473481138575684474982853217793097852640037175639715963767702013832127615841681584850719264668783694135964799387579040724366057277163509729624299348491009943430322739787285542604365175189470811075554801967027063142224635583636706260509890584571337149304493951034273276312008191098328284535950009930087151416134856450949467425212095963591017226458915231008126064900403876203117863163682182625712049261697769197525555151527015000686878510129541276151449178012526395700025441690457283937353345101580572081734571066819136465776527470768617549503128868773102116352981856319482009742033869552560359973754764928305807043657560943794955391220506338340083163384220964604223104400760448409076075045099029778961136523276179865879568093382163600827734426649444431374765913490915937380039525382637783944442260472038340754630396265112708183174661624971196299810870477076786837122144088413017083897732114939343149391019291687669521436786376842779438110154086219629849224672799798083218934475148058531335656705851490890285972800955316610333888118965415257218446094528047261745808470389930303254842002923345470874383712906026076202207852693338877240346291954554593866288035140677238712511754675600236247204157799829608507536025426240975639407281441948055682557045855626361853820702523828004920671227485082519258685641598077173201814940999466902765623824300761542711711902778839549129149443182334516678887289540880915059487645194443242258111860563836524285237404992485903004435027407951656140352071970728957412997062698652047331227779956475127971592773633991444363162948647834154281942286480024338738058445000456833983884685782390330559231778604931535108331532238482730111210102628080676517914672472532973813129984889636635324034612556539167846385936174720286655923089908351938365937554934201973016764405634979391975930327777780141819695776656429357002578999009756911446298877625109075766901150756650568838755476285903609419291065814273231335226162041648751527580705090966809890625048024407780569200343949111504734736368973983043995142950240781424576456201895379513722091166039102910200523164436527591016710496141871047810267080150148940102627672922779225319951623154719426769117473327581543731142462616884030480320638644573561067135312535699826376065083247878995543994657118355093119336409674208307685392401421184434398710039487590268576152873970426966705943446134308169134939727227250801550347602855404584369755732001670322692510445781989656954093673800168236991513018803599937728620392542085568224367041935191703155092086527056277585818402016763595599899470498895690269198470111114064582844683496902384163918348943890096601059308159030836784784552989079092084461294735498569776120931627590934408232783023700182633034339858859487921509106236873848455984229002253111173691970782917234196101142690267945552454951083721466765937816676285289700922347666682379193027013712476644279379242857610193246635867640738128792303393722488870237359120645010185708812804789855745803732723306324214509582286436899168180582793665968442736083882792360333876564965822090432650984579793715112623391821409114967037448540508917603322539641525122370882174434534254533433971101550527713374501920753413696998744548765092418820672162014261155438152384791743145249782010785713361381385826081216896462406126075229798721214703800233082635926952662088188979322492632197138795932849223023852241358025248470497827049562311098565482228363116728774300520099210589995864151904378312202166687052425135070403898428939877726789059101986468226828033556799080379080453259051486483550589244351808271797928197942363798121375536824815458498285865319636270314076111262320279474153094137874042809309038363922797354180695702749607009886772171644114319983017836027380844326786683025625887404917031711992994422769686445662156991534791268532860697830433724810095378890811141245034835374808524978748870296347218978735611576417961198453570083224722425228052046861735846075170818)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1137511580746470614783996993217666788812770241674646019,2416692306082340262381890441732,3050424501049752422387882791429,301058541002038669656855049,3763492480381030438512956445195,459410703171527897864081933,3763492480381300654490598871566,10385851615283155049269660640612884,393640733708822,2416744296976998177242364416537,30506893365320402961618717065875994,547623098323483,4060598090105047969224826229276,3603196387286094366,3773395996563116707417011786271,275160580959274943604685319674409390625,251482546378110312668205602,113023685155,468448596136484,2416716486811801317281138250279,2416686261453242209024809800232,3496097431895766654292889309737,2846466286233031210,36750256177291491480107,102823268909,696982703574227489305465317472948042207791,9679683183549491135212634941420743557280862776,3723878398533872666537954480697,2047343430893508856516154993875841633620538,4233764126655844923,4630230433353634364,297428516934245611226206781,295010370129103360006689343,3733781915305984529824146788928,309521907705489559727772226,110339330627,110874169924,20690533973234595540424794495193669,890609250472519,102284235336,114634297929,309522350427347328759075402,115168023115,101209379404,309517775202462680950510157,2535609512109710710468713058895,37783526058004213338705,114095854162,85080409416844732296273599627350250070,112486945367,3733781919438559667069225144921,3486308759976618446889656783450,2069153403604909313643881680776333404279387,277818063226805817298431785350772953695,3773381491076774974126438879840,101211869793,3535711512562530955135843832418,261155133526665655663465059,95841587813,2535592583753909079911220318822,237277583079404843588110059891242177132,113021457005,102284038766,696981373615926288814909220071280999535220,3783299521305122741461758972533,111949288054,5709671412661668187722193006384028221581693559,275167477691614204853775309866681635455,70525884537775496818356689277560648221316087452293,233964330687431858985564340726730330761,2466273990020326953752115188363,298635670749404501880967820,20771653708129330552812377542398605,10200936920124739174377453475349781798382444208478866936469,268413411711560619584590488,302259202013680962824376985,147559967137095173201442305608042386075,2139403405146746744934171710109,301051014243997462827766430,253898207106931418862277404904256017059,15745023091536722770809840344929953112690135726,28640030164507824100883262135341751,36750112053307322602169,295011697808224134318658234,8656304126262166553449275062318221505101878979251977065179,3477194559135060703,308312834257920928134238945,3763492480381408787072151327459,301051014243997454774670052,110876398309,82955899622,2822643533821134352216683582183,631625222361371146222838969051248666743528,92084540146,1911591006289756746950906417907,113022505719,91545834232,1911605513251928095719755813643,110338544398,3377211657200935615718815568656,12203567418922194517258409012423559501601716216629746995813459460696450205614189450009,3909566521305731866,4159589762029295949455062078235,4149686241715012907255869084444,79295429557859628966097119335723319337217660687138,3441099793833661220,3909566521306518386,13738353512688271525866665707454544426954265478,94768894855,309522350517476503427224456,3477185772704633737,3333000191993844618,4558164037853516686,5296882335451590018517870320979913105499718632172390060951,115169989529,91546620826,631622565933907760608991022519300987163548,144237546115305531459219388994568197029,111948764070,101211345831,3333061788536148904,309521021829358088429114281,191584598560009084353915809960932470845737107466654664,2900667845796959177,3377255183991758981856180048842,330783379495707034793732913802402887043804097694029914961544090576,261157642067684695001961431,111946929112,2149306924869202491183758709734,3060299007143878265344639767527,301056917958749768822232040,20528264756611389824956225522439149,1176144145753431295097907438469287382356979,71514138000423920559577352304990170623779023528260092696630271]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1500443336176036454319134376742807109902292417803583934957246636730212746772835757594940586163282496351408278268506059369969095314625916472131721108042660477067815949505778106077330621954710656853784653189057102595039766516300255861968436332255910468558444740840433904958558309807768293746228092058719981676274887718910878691129387084690170814874299572572046211618459593382941811482837198894170937219809071961410292202575658529458126912686237402653391816181466640786785340620967549235980989891610043286533849047529353040124002705850892836789273003599711707036212377259727066470102074026695171430012734476416788137914148113748340462486332056859382234328373103535736876100198121215170380448668223045171144343815319511852064805706521420406291895159545112474162716367971931521583332797647552357862342115238666229973533763283676545414631930895378141999755391960089992090826614048998968653686580181336604671615945460102320364802734280514061128047465382587157376531218342980999204210382553770736456985739882978621691989760787018647609971946400052645010681179769939143324103324531648989193489632997527844470034182755251650878845839423978406967592363389367778299681780486483151450257202093091760823256471805291259123979576211478759841813190291143143990564955482906506688770719124648123953463796022617184544717572974484867552582041282880259701923712636094878513587401018492833967774529396028807031351270553342600965429847355035912246137530136467195908032400408657493793574898892847477323141407459148406729847699830512262391381231952936639225766917556716696224119829940730161252121989084979213558943026596567696983861105821166033488733486416832742175107875740269248653142145901649451209568809823742005546935603573181450663260841621294122719712939503806332198657528595925401204920116117663075380822704445623951676692683483077529302678780246071770771447891718532135656201588874473941801982785398689252621906282282822749887294398701539742070219244426413178365613520401530182731639915992004080646023889117286627867192042155882864845855588746079220010442553475331313948353868955892524936784533204346386065969085386596356199887202743213105559541041900272044524683664616994738845075003114726391386485500986652340481933966354363862295163626646110811971243539718136367289611722942200748432290134167798302536821965574639591117679898086231279525754491506559411029341743770894658678607004245173052466629037548727076983597744613216940619189932753309865018422028482715755420241514064670849577420704351242260547909563037730436424491688406987911369544761104802835385528877247129696235405540223977898929993879345431644692761017021674370943919769677622214608257362477852163056905027017461581135345099584011338231477131098862918994502489084483682148626895212283903228970032428878229950257198600450729783630598193005900451697091269842569437140984382009025874131304481845804359293303064541394820621519036403078989779137518240901303448210358091508341066479034699751107051644261837802741689005191619601621310093605774788747465782166703161226380417516731997665557796693567681855151181955511990314768891041268026685766211853561643903488714452214338018155735866856098297907523620710535540315840308677544529909736146506193835185301840718905943223040708855738)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [279293744178296237845058575,2505885650621626557101383455773,23855145166767780845938246640012190395167663363590178364745239165906850854,111947715624,680641835962463888170527536750125757371434,543216461878315,268413411801764561581708332,268413411711560621195203629,305890702523649436389348398,413470488450011326327755825,3783299521305050677269577536562,538817878430771,2139417920077911419181570364470,2139414284149948771611616121911,680629206267975747251247172039073990054984,4732906017482072390696523472151823052783736743855905182811,2912019825740554068706831653769828015890016069532215953535901232403554,855655083749088011888642743897898973409294376262253684361465891589738237911395021880992076943,538809288496272,680641836124752875560683749268301346641041,1377628528437742168822289988157660675052695,114634429592,102283252889,2822658050524519784743469716634,3367343204000553657863777162396,101210297501,2139419128709628192471013135520,3733769825604958437173826884769,3367337156567550485514051785891,642530211840993306454961979872010243282086,143573906237714960561152654918059431080,78930054121324919837621354413115837227751898223787,383147272008288621948516678151097032064441383861261606,696978715159825769381883039969684073616680,278081423563224318673982761,152878096391655033524834200723002758442,4053699299420673323,70525706110035833844820059008850204332627900110136,528174731574254470410785986085841357116735,2079929089491877701312470160707,13738402495404286789200062148796603257789748548,278081423725371495029708103,353815622484071142413656106015848412700642981010214664490413593951,393664624465248,528174731168527041710248818772874065483113,103776251332241759998686127121452082000767243130223,372358007887384040822150513,508966625503837137563948403,5296942208058281919599348197485288689828912557129212499317,411048357058066173695497591,2047372673909416101696358834950747172672890,370277297314254869353901166445502004183131651029556026616159278473,3477168178373072266,3477168178370844043,3387150240349438969606266393997,4630195248981480846,188757839645142328804581019277699978639,2525703573944166763373861180857,308313424607778891958719931,94767060412,696962762638974782824964164994150900831678,2884966085716032717207974568290608567375363277792154649219832106751461,43191609603438438691001936464632475708062855542629258578236919,194517938310703750270791047414799676922843611068863156718770441604303283426815]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9155603677686530093280044083874111241219294596678970170186600782929333526544665647181748869086690692305585435477842922476783579870991110866156621176979824313204688101871676662164562148778254444148597621884327610912733722652946105677653186020786921714591486651668203202116947152294264521203534487852233933945582187551542651847630124702299493714995822575669080815628571063064932360964394717969512733456196161118296758831308660767833615951240087369786771063280357145699957449085258589694673677276944151752115422609529646218794719520920224310162278493925187623150575599302433755320152708997519319848052352361935185315661795432856037944947004388019799928718327417089187693677598267075204976392989082929402582367451472811135900021275952548833555009955207087959161342178392871298923836846581828582133104308826536500434355984291946083404825706069894922147097560357757307886742403337395898593458078764606445386130159594269930519136249870059463611204141869041440131406271842239540656777730973489690026797226327821195022720359383574520705768895474070731671482111817334631356805554651587288869534497110496717760711315003716853262439348317720778021541445059058961334029188221502241486045840890898815835679332452601360940683588971805442734730641194541663934770162415915441003433071765801629452970560478961900169070826227194275441091135946693001087104530726479569257303279894720042258444213375431343095123965493618388219701000017528225702367731051605367490105715952219645681411043872799160528101190689898884663653932680595731835295383995741536888395729412791796284352214191009549889985554551026130004848506027344313619265074570057825237173118904633911287725463189492446129578933508913178951483584402993885926948437616985681225118925951189588714163917389353822083487866339184134905947541806049802058353779200514134279640012063216144503015893859808914357538842927099831912197490878233369434619862278851403193212514703451135322276925610017132897812607293185697195822029585480720903817663997605382507399710827001511547722751623456162092474442802457340582764172638386866014668164491213828662959908028896268272658500537996484433932112682281503494247725758414512750831190997867325166797369047883385023546133651411033735786157357549916834188656546893154504917909251757256784551458946636008840957103065108170531806218410616503188505711980231665416251665276493546842646296123555200091533950508285836903893077411186498082735247029745802530733939473639746161800171195832635669225468305164708281053925716267218204649962536103937111464337678395092541400011121768990941385047103999454257840970286095943041578517452519514130188952873262964524610046766483311960656384176328786043381348883950186194606616140061642155500791461018305412224701740996623769736777723997142290750375897895825282091254794191686905163090323840451626447364085968161274615029281562245419610196522736903318119132908106960645957414756212468173974753589000336515078557887193163482168075256334906963378740174869048880196340997405934244)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [27585225974511820179247453560247847,1050914915055570513117286236304709528458808,115170383470,44214617548532536998367958494418294905372731020921,195422674570632961613409718111743873880056840531283678366714158657524225152677,84567299753,3060335275214119078536250463914,4053699299419363032,77050320602,305885389230775280165590748,3733781915305984538622387295965,18554916981897254793004451798469615983517800158,309521760131528172884661983,3377255183991795019451439519456,85078462236196931347891602451451221732,457999539955042018296286870012464352811955060731975459,2386991418316611182935186609983,4159745713460026236618599176000,3060260317385525874907511396204,128624811605354984672544481781511967047814637557615,90989450110206613217050088868615731601390410078071,11106990824445363494671626174796391288413034362,3367337155239348846021986359163,33588541916203553834712629387073407,9655298583894582734454872869574530,547622561388419,107434872927561086752504722582155112107640792373766437864537054823800707350956726320338837,696978713618243768242084889407971471792027,305894982708713084797327260,85078462236202976420017857306657691549,355472175991082728997459297502581583210248300897757478226894657446,107434872860857602701666335075292145766319080974893234778840433753851246560225887846275022,54445262705409086456897891531204324361722015389659,4053730104537192412,229723652836768019916855263,82219102192493999659364072259911539739536486701037,18554916967939630531829125529330108263934957553,9635081746327066922024047902713458559727835127,195422674570562197485037605668035950022381645175218050855823180721419878537211,165506411606633980984497753435193087999]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18493738858941901205098168439513572881708567425811809984155519482999552747319949721690439286965062646192255261882510320792754976262117208195213666749622759000563507236132433819475134999224470596755816577646298319905681709259734437884134987281717427703824905194574678888103027421317397077594979056932102808453074186158358674747401200888699805045444446257100035929597150591413097012224350961121731524878259066750250622250475357918691403673538322330143990725172582806752732784200396165882525346356998669364462292754940363456463356696049104380575439068091818127356701054098022782796422402849028962877846133005391060249734554931450276526085207708213291064614080494498531823975972096494819251192665462556579466388334432366570021133364960191319201857948051891861647955280959858202455166798001845623072700458665664313491871763722041630121424080986146439837692488497106888032603919619759613761718370159691725583364460198075133033050375969270633732335310969342097520574482066337295209946041844480010050511923186450400074435981251154789985375763021398093048684498447306823206674807537023637443663439473970532413067329110152502488542274826729659570140688619646850551907746956518133690681538852018027333795814639785545306657351806260610463678376681881908911278982100159044349529710964488573903033514291477736431500598323615953268086200245673612785880331144830831803716278695527835189803171728116056388199260253676212975416939805498064756840403262511463126745608197972649728179837576080638532745810958505089201794856908275911164351508521922688621730431439783960250738086301784833228406751940338155501612364273351318838746165215489068563839179203364535989680474730141788162510469221047067711324982417703518323346912749193669447030090392206228393618446008192920987315036812648810899270019457431276358418327786509278826913214951725579580615584333320854694752626933057424103611404979803574831451957063007755747856207465226609889725024113607726022239091810229421775989451566508468352929428380989997933795943750070310626480334366353450193035622470503888668881589277700630881503195609952937733499039827208101296248539374621013636689187354770706935370850826262147368543433950896228746111056363942259085067588990860036864037091062761850710814613836559658221130660385433545022366523780248584665330001547815714135166852252697049332388784201006768398860360350874088352925320466574485999600647938598696367740611243251119087930598432593812815936094644687501758840225557499585782946133339215938210630461722525023081327773761615886367897269424093636048411497059835423179542379140077961274850243885793880657084486420176897363693431817835750843017173143087272529788352261942257167529380659130732106134852614695669781772850724865294156485817083392275244095546164415325815093144231707171466150071642504844650253497692754699507672967795673382109860718185676981622569749099449406667707210297780768954390968026478055820888571307884628769885930240)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [143574068526733786921160132937176061952,16309028360062847708611617916983307,61151628056168053934245693527026964596,368636413390518585524351599317748225223959115518436960190152710270,64474454488311732681366376610561136767,2525703575124884535462131931347,261159709220025824889739476,295009779743183624014010581,102285088982,3377255188124370147898277370071,85080734143383198393100473984323557595,309521021829358072054552798,4659349222482405841878995555032263821485009273547380889830,116241766631,3377206820907361338047855204585,21315086806888127017609948770119680407275337612100526949885332793785194732,403192009143312752469834671657701283640490081079063312031265233140,253898207106860092090805680271099795701,4269795122701572343,308309292032646041167403350,393664624662871,2079920626715974224237244029274,305885979526585640750291291,20771713123204816301605542233119069,1393962083753946938481796895512651570551134,1600904358339615344162415002410384529209327137458991712308470060279729579694004683,114397458982754450352735635577039521547485353328996766169067762490161813523042201699490266,2320258581977793662796314903367011466465458644854155055010769165908041073362191095762896888989910508841789386118184442367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 777106823488520531502755314532753263808234226988726369836960892856898064004343964681155115340980256315034749780524843336130364572257993259862895630817544430365218200865975408018374189046635045213571558917984440406925059496633689864334012809476796691242135984818360631175577602995563322206470145696276411452467167667379478193194125952850079219232690303321998574792638142341977095421670204998272713766289877100262750105485619672710735006819147157496260800182678269559361796891405118667604454878124617516239481493701998316861894969317631448793336717287615726971731235534634164157737200523636383412890824580878652273106790848108372160596275840558030706287940272319759798439374782358845602050621296181229128327619498012508516288091658111206995101307350731534016731097531728020492182665372382293951601175413483595417996603389408965143337089102898440199048636637399410217520554711335871167017588529797082611205277366328189506696278081249146515333397718754977100299196165401259637245996483168265445522088594012361778340416730103671748299198751232583967139578971247034308744414987940180448349175501315941549824388782805515256890773578409518149415453609842556699247575521832904371952636817935527160936609117825700771590296045018249631284851365513188045097597782164701136412149313113005689755683510558099939312408300577079098993765694446507790285047293585019143918466102386550319978416742795495763616006976502196422823255474729353822503866410374878473389230529890970500583975891865285047665844627680239573349400975276285832684401290595735196377723098774907249665809281920906592517461079778647056542359099721209672134598364514259063970676796663166320395952665658547791246356300402430402009859899934528460170858022203720928139077875146663414922689455725867154706692227411207020892301833517586955307705222581113982854324501642057254809516687199560345514569317753641061941329901319503613990183124746672836723557816403254449975324111017403790187733477506319664528134617421077716577541086170511521556553157559725925062373757610409797797626426529301651322152758395117619758334429493305847415007438457173930341802682253898042278863384345683977956326908532328166681851059308996943106078149114635863257034601076199859706591127468361366588765718333356563121115875457620595425176072462194431013489572667962179437611833835605526416420701678499344833798975229705121400933861532991559627216449872440483968604377807427611385329451168020602445901920364441114607419373425948992217248928396612712643609521250815895788605751605633480773825139075553162161689634586280506267260203655676773337625970221329495781865694929044806457327183968191756977119841371442126565930463659491396544065798686381584911369942121197045386444669018833825309413014584733454488855075241658660771132043898618365684676676891632064025811180152254492608490762907492576158617621602314595535506999237939197)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [880106478475900927534955707965525899597830788113281108472271064924420142728518674837362055702,696978714916476474264982386933970236348983,4110115690790947402684741458489,85080409288095339661941498308821916377,5272233680652552953703480616827463847158401769322779417326,249915715753162150311537458599251679984,5517624555811862370764076325980261898219812436501646842650,15255065550300759433314986623613685945437199136,111409928995,3387273555357886358417650162468,83083808856980755362601536536185281317,309522350427347328490183462,9635087190845587020967787425371215587539295018,1225160094902656701037130306925262658476844,305885979526554850129713965,2535602258555117275268959968047,10385792148216774822712206363859781,2535602259293131199588933606214,1667601506366074035834827643604038895983956476826273225160392318463946609211612013,3033346178407759540211338360567991759114657874970729248146227928013697,193450860229511541347523458,696978713618263565611306898575336460131207,309522350427347330101255048,3050424504443899282153278151561,658851136975565636971691910924628455463829,319359818429528965792775937607978762284471642533032470852407523811442735586222,138256263751095364124000022573430741935,116242684848,2822658046391908618701372398515,113020541879,912699551420733664880264231817833762505867096436346469682820962395115281595239355005700283391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 81586636692782428336420576319461985032108999829614635655001026173560181600459633333991700479917925620115018258209569720155668547652271468573594794649868470505076373419643877570469012995058560552799395693226003714173766504093860552993872217392693714586093232702150839886759567853358851555736232594721400473278243532378380090111628250046260054395188726523283686227794052306490320314595698890668522763787394359779390081081803454443631542167137499051670244125617983514980585468976587634937717690785238116996634087976299072400827569256087312930485815579648796152422289868389004205864554793575974281005961877625215300713034454406342250821352717252250088084752740227467717820006586782417489724489694991532131948332477042479258944420003859687127476640861702684214547925594258557091408932918029086805569486834270382972809788988492570230136874383323020673510751779353795760080620749559337284209571130198316783844850861775749525724808282165065863346878956958415813822820060127064401260802520978837655058802154690867088024540102497591387935780349249875921992965926175545266148804819458238006173775284987242080652168395482960595226851357671712778075996202656077238493798140311616914385134688514959242524574365163619145828955092097242865822792019528758377902449736843780963674551823155700984636704789756321557611987873220211835250362737385032293133026760350771842905119441829658748502047757809966697909897507281355707790317096016793066934895431766248769395178292777116662587015581901770806587314387817593932805938615592932966138304291719446323041637389492606076957082217934531118435015763870347997742676997368086995577965325243417894934593594990487770933927465853958614507957831349003574843354267943804136941914891547839126450806470497870907976075642968936793488959312253655645384134363361976105678378436138151099469125597362460391379229224988911249353750399752356064103433683868145082692413398072349782412303992026406427330273401070208652631105497385813641243143152521363855516467907258949767882985347133534123983182658667180162137965134437953353254178110549290901705578846499172343762936625328947787795896016817774206329222517321175294841787814214523120355050935260353666231728240604309210006279058750193212942681526621681471492939799617917138108448923965916145424752944298826224497733597714447170609569049740064739081530893459815673299044695117089248246454108740783330049892881583636358199477641944860107526241209675281723544754785458711869871903795447186465966032361300209595333226536140254082554066765750399304466539607519907732449221550388133278931613471286019293826085147364894863957087655376636606815631580655233311568167993818872544359845570055252067310459042630733857745462229357877434165975977461300201453653548287880803930013574575914239225460072914367181166218372314839575138065208985197068603921967714090213740904444985704381981771457976706901219513159070464888275096)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [111413519460538777451204129860575410462141979545397992105431343904690321046610167023934464,355460323351616000765987960375169824864108115521543953308635536490,15057344106468117039024699303175851565095189427095218865820358280707128865588626463911,233350430457794278639738026,13600290559727529155539151205007676346666389021799024214385511626461735694790698605751,301058836167914263832042680,229719520333741153487625401,27747495166951048833777065364593850,61149356139072222536005628371969383623,165506411576917374084186690055894605003,2505891698054791874441326795980,115168156877,2466273990020489103136084237519,370278903541197251408648974981557277405719681363118814987007958265,6008020109057977167114794055350147266284714509290347044104,1600899835211075561982699922951431171657049435868009643598875917703706431369649431,233348954123678873798122778,11107099720120176975757126215014334220005678371,225278967157582922910719444746658259963732522090967121198201952429444914617638,38771917037389588617687497703309576990366422289766613650906408,68086389889146050973925672073622619348344031759170522635392298716532162297438598364162077196944809262,90989360907224489785402387625394350658097997454649,194516723010181812518643888519681904140038654947764146116035431645206372818263,15659604969511309119721916924140888,3496097431305398779741196787034,3733733552221550857218802982235,696978715159736631650144885105955707690332,107932135477800072473800415727933698261266715767188512674568119834970442356043358585363843,15117993209324150818495562859793286979555684579971815097909218389662871951597399055794,49820596957657412420562276757851135390795365615992297780551142,696978713618332922894503631139159767916017,93547211785441432194737451414709401635160091401726,295010370147111160102133247]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11537020488480121298591689535932772364374338279423493223608843995252376401542623749454678018497515278215335791092122746944872294173580586172919186499151582224704796889240814576718375521663745752130243801096416990095087758408174698543434171487379440345118085548563676562267784681469495407794377868809471804074170389970997015482182999474492450643718900101852596569348464523835473753439345801543697377741977855871354896225580664806331994239686284233588827653595683914053335891947552927736623682687615873689469161363379623557702212101308209000935859245641650182038106645421710382134318799328440191987645236627418280247632430813370126145067663964767747214825976898388642735700363094392134119690985041439601766889651774523154227288875306888473661087296654223554590783730854338920856973516171985083687492821589896277181473394371946297628428918543181439090926384022309386079704444580079900754243687298234178496640113233643717948512177966046810198808609513872606136986293800886314417742582322360902733541125761046162742863878690801660501072064224670553153904386364152580461339038222450505306319912103114968287291913909095292349052851435290048395069402622489989138496902006231140974714996456721275264913726342646408723009540944719758769444923089201173019543311937803878607547403118928297342131912943329201483045935910320129706216480474393395317991495475948264851612111587353245128305900765172322368535098931907768985551387907080067280669607889368777780744091039877165340558629051150779822802707131648109610098713555004669051617206773842080520894902394620548562796353547175423759746152353114701845408860487378130552585941211694195625505132529136267660552171397906459336737774080160729175352173549105176750295863480039905195218065461253284987254372354065648232799918937139294756319297634079802533142312472910030963754441986254083223847332909860372748972557359201650153640467281020768571093748505432081025204277859449805291279023253455449322842512928182721725173279857010142432100760450875857230026864608413772761304367826090614406403317770751340785078837852225119873644416940056848238327462838228473221785530964292959720683676220602009984542419005219351306126498269323951785609480024687042281230424204400245813495279440877922401214949104014101619053233411026586794397261191079784410844564481266275814697877437679055915738723439692545196104083847139954799900545022911058183784391280458671524307562598496195178654523216822499963348813067429931672937071675371628497650670503907302303270284571156012243525958207379004273382800244845390607938105544121481768992746200352435092025082293780477986866461750387723950464583217800000918481302478741390666722868417382721436289229061946343536924930779026685350413117149517484331395164715255293998628977128878129565366728010931148951467226034041512211716081492385705206187175423139260339134038354534960728030958047494763382132317181)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [114094939648,383147272008288621948597956345944901338045124402388568,658849143133859179823835915022408790711900,28558900526089675608296515823443595,745374612657505231271565464990645442162625921432297108,1125508632103991030462686182256869025419969172814438041,23855306954413928351043317052410885122357795027541898812193434825491095205,37783417958417406107343,696978715159825771800767841024046118477523,431061141775758815707956561097492468744977897075416855,20771544739177414800245473228103450,2505862676308218940559023152924,1667601507912658410392506135091160471550887673835170363836807268655595982363959103,85080409278191819347658456109628923712,203564637007636636723691399894115628715120651085063455389929274322484290264905,2466248598445738116050577989451,4630248034129551180,2466248599036051936410014195533,3855518929074495312,101209513809,3477185772706864978,7209811901316820571605592353542264435656244996610345601632751697961881388105368841692992781033301,355471171237858515459169798561938235718735401415243279052965191517,646592080581637439808864013273992372793131183112855399,646577465386847278825737279437247130470278013257391977,4125695326173929322,3367302095947641991225313730411,2466248598445702087253022089069,4100212171067032228439365918574,18256308055159443653868521228509049,137390788996295719897672137028689649058737673772929,9220262496994075751611788235239567800139891714335654551432,3723878398533872664338930376585,3723982367187467326339911819146,22717170371062338806881139238248331,4017683700299800519,2139420337929748923379275767754,2139420337929586677237475680204,3260977809439727565,78433863750121253229365445259921334222,455778612383807453159628751,23855145099294862578356320485424113788594645880615030831795273744307757052,10169836791903580128350330790421779011215695871]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 67859717458448743583802352054421252977034697157125664929970880030985218390537436669098276278305442513164953612388541153167658394609173281622411436333394162881701625175468569927635189496875144158339834962075790452791478955921643036741513353495448248411461962670378545200555777477906559887848259407635231742883165919879336042427845834616779278761991143500176761123211410664293189793268516614919467968842003055328952192734925305605588317280827266895583102362282797294215421372070234040917394075864581325526424015981044383793803311812763011244259690545862460743201995614951334439932723992298650729884312465724319916414874397539195890434062280355519498680031127418072132466698296120078783081989193821539580698860783212704186365201357720155240217164768267469308065691784785963425790047385576677730756541316609763664329821047521415127486231739243238057909873252183744361884004344104081696079767357095841846077380975962581064827335573482256517211203170050414205862062876062465302545829840488733229397265465870338170697055578997817351736003397008706670873482227697928285068413552952255003740596786464642361910824909404628053507639198047420732703919770844962425278096544365331520615165880159156617078645466119382736917139924715104422058598593960074692712720052261039916667403367382734476142806063001385861679198845356931548057748303022444171861960719944450842787165621028044745811890744969540968201731404302823360569189720246642196948966446521368943975322529716537451388516189129820933714005875969454035668760947911917415604813708409138754166816216201687507150960501580506062222017923587304191229360042895879099952515267354504030870435131118446783985960476885407411683533095768193722213137116674484483138262946220075902950912694457471506222454233369743407232932956169446305920497760593711607558883630372562184696307568795010541239540198195157572534910179007913988815994728026665529465536061606011993723292883263075537436765731250513921610828918440811515657555110760298125732854833497796580320133677531565600568556546565247228256658840866932577887560030744283069792828492754516690321324829243151815858095606461368236004831909476909839295470252548862375920028885510453514983768243591828109536576582895687357178397974154970849886767882035530326800183331631570787070996957891647514841667563194554166199881875807178727337337154295006905885589590071603233900451261326947201897865602858937972426113288351564057594994111609062687759536610676038424718987117758861072944326255737461154626498921703538247497691143349336803980007161652501228874921488767830428162794096953921443998694372601555255993009846128296546155412285061403383723312014135442708746025886928541637604420770806548100759329406829930660424751786320677542933604908260166475028005111477600692783343663983089565101654236191382909121454043161610678338569476014038455542154789377510086959744231936673550548148670157084553956448933739960502514006341195460358572126)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309521760131561166825889833,1911591006289756746950906519594,2505891698054629703074910249007,115708174384,2822658050524411645567264464945,261158970269176840963727410,170161387157154585189711884206973067406,2060181287704392399250813886611,195421348653423514241894977397229265044682251401344345424001963882618194010394,62890968547038744135181287807933535095350146973644383019194059943668729594502621998031929548699214144,5517630544680196787009038300557662390271913023803774083395,558584391508292,3763492480381354750471275684165,2535573240645719407059767664966,305894982168248144163709256,3356883641977908204183678728229516889187823739593987401218002791047543,18012919148380612995316553119015293,3033349472230217272505867149249751787168182259139217392208630594019789,15165862569506312342908983744811828898358239697,2466248598445701970702373593554,111910842793302965945495444403647516099001954852726589138837635579183157002337306578395647]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4400932859825361244515479564829986761811657255978546788955332359532531561445779613405746909964077239933616302842129860868327701967303682045798378228287175064961574926897600988867031729959805120847038266671333926959186565725541075021104941716488002723138122287066438032650678215375796644518011249598645776915599700008473646528851424337438295688176285852900070225008178444366783873471756123893111092619730308713716539874304457307633401359956717779195768722308809473180135817737218779172720382132142053524846561202832607355874593381301522385777562094704628540130702562864174345349453293577880204461992383968430114387413017192402100619407975277324448000562905971237792314245921311426465115682571985785737369420044702065475149350317951393765571190502584539225070264222409816135114339012604123422573245466710590674337283423517811072814468843739933815149760262338286717967416201279827199597676379825107984393081240745074499138295200665930593867591468579771606885287821055096039130503160107016871066507470054974657454542559675267859158248581649337384313524961156847334831163116811401112939035625020423726632320702749826224431552991619908023422877738040317055643608108915587175326214256245963327343624775549081668023809296380654973798426531883083777076959118308385891774397522927355163787896554490342166238908243494969312725773757281622692195127088431676602795132490100573775882075208828170453821467817594297831810094122936897294896320525812825431792567011044226890424413652386838070130406991510116574581640188400848946752421255401972978114076419453026530782669809085701049475208178703199221390828034092278735210841558011782232941543710598585866451972623663645487703433392587113119704556871161696126344800188653520070793630232495504933207319297901051380345105230306204909616728728907848890055609575554975194332899145219564670616252496488121923919908491576132103017832713328699641847137638677614961452987343439735270709106813435800891283485836938672061380585040075004265547916105950735200304010857682909167587891636477958739994787949408366337509220244164887820389473494904181091796536084157398321869833085591084285953457068040907909560912869978404766067778111224185728351409748171173532954865353994582535808857900539726412113016189741102129329877668524371029992604886810381809379565181271594984685289668652437600403676447925891217873755010366788735499473471852843471528589439830211356061276192573845469039922985118867975815412154723980123666955969883752755398485133572195341933572213122769018421291750462271684810194624706378896994141195520404687638084993014724371475421548578395102451038002603197062582144905055168438876835735936951460325937201535457297367061635668451775780257642807357512059348400107984933073407450254939815131586203436042126303310500724738256308620049273435765610904253745275660030438146093903110863768556924279528009624733030606706685)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1667601506366006631029034477236452676331540553892203332530651543601759031484785438,1053661210185349227376613272828686402585531808733831969,745384844551983020987036015418909173191860624363823921,64474454488345583047091487192010597175,76513321784,538817876075333,25070296340731645169339422460748620,912699552210002187896877028657310940254853021861901150246781215348640420650148028063766946719,15057284819107739914961762058725494654539686779593134328868873192893459036347356718042,1845465394097370093165082482963098177671478849400660532214886706243831999624520703]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 77631634177864891543655387828535984893250929972596047540642028386969434201758008109062109696142291241475730321582977129098684602787575438948816619261629442804628933461164736032064761220613930070877594692353061305231672788946468738514198534492452289558468133263086614207180237166296425592536136167470112605063154421437394269041762979114691493583153912791559146952692979503958984827238845040800635742212933423818026084823248780233206230346250520698405659959107634229790211234031033058995078893201513199176751036160428148215312890705144268061822576909224327418863443647105394367089760273657124536223068873120117550790836010054302419607542241124649095794312268994338304654269748806531210065056836149975090496439211381580602189224816659257216057792848992510983624349454364593435524016307517702404606513140384328044917174897109103236106089273630982131036431960176562120505932247308650308940928236666555547629383963953498772756894260836780876008991426415623044760384846188511371915162505349141425121729358734696769053402227385128631233322516602805876626869783971660757229362902334825156627268333697214808806931817930327016582490033041718265527472527941942595483160300703712627717137890705433573394838241549696874507759778479728875730813886017492918936040621440586464867361795102344739219061120064801302891455391641388467647127020973343519062921450980353429057013463484530290618074371646782595583411727104940748350947761029476600605327025228466800299855881723813705540612520395726078140653976148435850845672043649004942602905908428305431339072846251605804738254832088031294108385764467571152798244372836440239979996523775365230949878119503920791936607297325970704768951134206343767778540001432427290837303190247487531637560343758532274944286425227085954763393264606667792570280087068132575072063306055046365661098576557011347786347244239822999230055419863225543135277490643196364218820404550381211773890273201287996451851826696197230030681255336811778072560516745698709340388587908477867194979872591261577588251493219320920166675518233749210668000805260838506698409613085806399366618867713363182502711808409252041933869054988172365998695425503766597715903061422466389388135972161033494227201999674026110454166120979472430236404337135811495552960972755977695341974159653001705190616563687253245913913613556089874241511274509240002005099636932490810872911284275292590227739631032157351130969740767005296837087775838845852998224611503527271566419993230379173430370127894207859322201263651890169926439512670222426163198462315443707269346180141936616155846207347198855976235187970775357790397777283210206355416185803577263610974922002043187997065304234384799446347181460823156543902542907802036829914624500349502912631193244393737619882758241917631529215592560641294749224277446897834638484059755930300672931603813060)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [118977832947393811047577988222505592022,696978712888096815043700384670390925534423,85080409377229438570808282338099340512,3387150241382492785279350121697,4486062470865822946,551988664083684,305886717450398385488668011,170161874024146978508079233787874289025,46770907227574294671459711468010852207518961280460,34399838300349620723728113476445648,1667601505482596585197805391371446287285257224423254720768654980502336231971137013,7777260877037567212177548673384503415052836058118814152394793635371212690334739710168480109700607]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 81971931370647220213458185666375557213408353414230563977968740994041958519793070915635834584309450002247753861484194808778126785237036635041331850028722017817696849300547627188077595252342077690590565467183569914369551536546172039715669386471393302173371306526571377101627384111804719623377693569735810834849678854868954313847702498784016298851407404349008548950668480022870672412065432878399918123109840598246294860459957130135436733080864333934086802880016875420910340678898041419715678691721572787893748781615471430430209268678306927768845147043745525416622274689744572501655399725271121682682035395457854011086146981287210170169829529089333541265505028993577471903077368532182819991898647886834388330303370694503813980761821254389127933185166018000312724479562503848929964433715728002211348102688012489222724493694822187087018581617735512376831184741708443857023178601241893130524632779793240436215213227202061260079822093956091695555846365063168924068302701958307664976224556766535499441347283863575075568080311242658429869226074339952254262511590836759012203017706934016694586434049066618364349291733051616713922373337979904676354777235458774513688119808993967032482749658237781937677201742478516800242877542043582099033320453100669611502326759175921666102631449967559911140246001189404102199291842127268157309802819665437684028742596249384302706533814655852101210368725728037725793948772916542153202830296280875802637332178721273404324584937636665965112409945283023407887176786226609319241997993580127933957416999156380563732737022001813860819139162730157503796381927415963746734782182298317254180198087879218366140509588315010546256926287341373273088983308014779423714729916214678692175175070765041898203237983068358423774523494091771163476867463375008583128817269380320454731874783937483896179996417535237586567267789047215858529136025304381488164997301149085293042425237503382718463617374479520530969785713612948504970736216997213855805993280133613487607821202557477261430471726071161970932071939975528686549547036491652661751429074036420000306045322517913672943046522878256361405621799354980530421508662772055319541290537946588038183288423078643593303923005654908276211143712729436954352530429371633583117249881784200038601171518836043894311933571068769486387513090275226760103716110032495148184846643449094747866968343455079212374222673172774792419668335328996211364478920260229189015258165625831550609831750908036030583963424542839560968631398468579491126056968079578951845096340456735110816761047207240087561068442897011036867196558768996765101383680655250916475524388805326129304169381178407343802999603886765363952388853022010239870420643641777228668617732526661580226821951837664023170866219921385033335110725950757811523525312295585058408002583838897924745613427014344809032334712137965170984162)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4630248025539618336,3367340786149004507199608333857,2047364698541441415170712255066095569479202,205376111140952779020607747143664018984,35274390528624593086037,85080409565408419409273415886410098263,3723878398533872664343494796888,137391190420599654524171460926016194129685206804061,3723869935315049426208776005215,3773395996563116707419159275128,696981374102783342633197795423546388784761,276875892503038181134444154,31878640050896728401538,19960169131705718057456368527976181,272040188053505202720515834,261158970233148043407828735,464033369696001,3405119387944756994,32470161110855148250883,3367343204000643734258934490885,2466237714718043645774659856135,25713264745137949810138168324011731002077724819772131000887048,3525793482629348993020049106697,2466237714718043650173511968528,461828554846755164491032337,3060342538067312797524101572370,3763492480381300654490599139092,3763492480380868238557358761749,464033369761558,261150115777978264850507544,301058098532389076026009374,355459720627249760375363523470717434756112271152174690444486289225,305890112173789270858409868,253902021276796855387793293,3343388846446889565922648517323080861705584892391381409985067336509326,1225160094983875471135156084039174276523924,631625224633317973171051548812345892022168,5174273840196140618331341941049137205503993759,27389041430097340389965832512808658784192687957013481775448649635903743989,2228553227175755047148752349175,261159413819881673613486073,16949551910315826796808203882492425352274388991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8135972660302775364619725140149774411206098580212230882341944239271093435413754591022090707321010030266085974828503303988435771625401020788309269773534750270327515624618765265899598526820157039587472892008871388481310078796123599266494379632498607902675267057017911962319984951258540967015416167145057531482042606243961604397081607259269773376231734012039386260727316254031825718310789939800468809879755286390793980243074529400325195229003544587000901408443021479546198295017280957947492563601896576923264261700467122631921978628446810912376048386761571940603611397475650859076261083201846423267894513696147045288333571562113145933487937954884665823726363984187589893385873231812334333860696495978934009106453826906848972802222015813822883497079590346332385137918260126992656183896977813251438473659045160089202848909803629689485928473424899659862280484351841854969222846286206015911663576852953765977465599518268350504256006414895332774795776430572926726349666280331911300842501618249532853752356950069674748920587814171121631904669842735322938131437279033585374293674217593915643473179659044057410966661159898523415103066463012426539168634977415767401305857906770512966832675470785512065537939656813767814587846438918068954292732525915361117203570586313143264054460637590845479133459818049159468858146915928677850520429553717142663112188378995447115895340671571200423982604686335315715217195864405576172714133518320248674814627727294113680558968293724487425497446558469489319811066529787650478067707768044832642045521920069939489113597835501676887280960704809725334336163329679747123931124799433945631276113683755768637916293347577355050397303656644695582543293725273003864479521772390271937739207036394004261600392751455694292831370702783883784227443619781038786906528479833586834387898961491465764192588274030737995133711459977389962157818580072590020620634478839268656187454243564593004879983451851181509890159175970869261113216337783908387150528423850419805895522418717688692494213873813039143024712830371609741652835563903814889264180025010883217620099886489100467355673358266978638881585799662317196750404947150619578592235891632352471591741961410347861458015841481924241090871736772799325770684793177574884685146889505604729899230162753902722131199360660393864217779520046381607509348349323122960969194951951366776024810691868265794849891488085844764800801051338524707417690589850817662659485454478660305230676368769603481639446451639863507075931335214910382589233829210724141270798672058676978863326496745740793376978631123118415296433711557598187103945330386969860999516832314687225185979961212115834254770780735545563079461352376030606798016551857795054293068704101160851463833615500597274952906439747168566846626691590205776317065283324638546161510513784338813476423063698533885363620727673021196918251965350810815850155919300563080063322535668687201210739632713987824211280662750410926228480064333731287205295667430797394184373945)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [92083497078,631625224633317973171051116414000811092088,115706931321,4630248007016655076,3377240671420984715371491240175,4485992089236023546,301058098586432271553439996,43391079127224049143846859675331810575762027096087094265817450,301050276302176912354683244,4179382293777139200836807960941,45803153812212018874504323989431710922491909462046297550891385,5591121481126100540976641155753304439998328690334480345481,696981373615767782922593417164850370849164,5419550830796021552959839837841738820487604361680977537450,4120019211105230444888230472108,3763492480381300654496773188023,15745023091536398202709564798879574753651927486,355460323425175807554038171414226035571027600077516884889106033112,3763604910925408731990448581081,2525669720921750189614031710682,23855145100940567586061323690298236872668104394522260597702851864199080437,250569863037253999955964889059223022070,80757466434861346715742804091520192797535718484474,936542154500506618359728089378414910384639]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1689754921966375104673963005476398132639961616064962532661233559208597038078901912639644261928777227729824325513282354576923789689792030294133537888434873352719112351498133479184385400555239433254278876216037516022574779117828188463322138034941865065270553154798666911332022947391964829982229069357646786620007154601887465674399129021648939382217605883545198347218167163270781099731011082023006971190998922095441074606604811404368956063621104567143921257912703339395681731900013390288869309037349706281700392912094094802895871634403729794145560397600788315266688674072670552759572659818503637031828254550320431874613051951907810491013241409771715899455120338521079342233019126259612437542506324331881761694165234002144717349956243186293862326335207785301935378845175151778858507762233442393723132854778236480225175346499959583233800298501909864644526929572993049478215675530123005885102031109732597373497170423190797479116626590579111275250167815430438027588223338769590194988619211266451820518703045006318885044732609653325294920165392802606613303156949070892676853899516278598600980762135784971013207687427021269811993680383318612897218166882737955758287867729485332129044878338917570194950211070235304982632586896849213600742145758477995141242031120025966714603409383387934831651955931617864386689901834423075615420903541575823936966795251794344974730314790496286702715933612267659133002677724028893850502170768108897141202979519384891428470960511136791909198709431442964004988640832141017229950608002918513368785044370113506756720881963636134938242091142480981613213642196351915465218363173529052015669722576647064372639764101399106340200427152215269813175608937858933039912620983897252242560887424421838503728715612350013164053147181542196523833536581100921710445837977808010623666399867650587512587776307604063998383331309280949281866739962968702189376645254115359123077051761867323374004905949271079669213258079905636830154915532662605420978105090809307535377180124563283186689385969674639720757049846111442870886314803596233084941398393393413815991306703061354546962490809436186104739277811500137450984305390055000096405364836595756205845674164893331407422311283178082266628847655047658774847382366819478904500774111396282678851147063617001350195418183340777188062467901404737380973478449282017769980723813183203112066524973425997623210029009153022032527897781498221806823985288646651004371627191660464880549610827025872914160621336057489361801369258820466540469160932198598466223216583922707183252625526282786082395420991171030268305345081152887485837049476987039292436557234326522849339779609549184304392117513288735785488494994045102883278532306615907977197296045325300245565387355430213629497251798060389198932271308365466042300813456683899204261272326617645072827556169378468146227749332060457049357540613658914340687019535025979828)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [168167706273830821572112055185643940652,85080734143377154207030551772196121452,5296762588772466936504743612711402658174075573250671422317,305894244658814945802496879,2535592586410618537690994748272,241813648884704646470445938,276875892503018377040210804,2069121502376488532259658396730630276262773,189425375231147869802389764286326647675,2900654636356610941,105505991550,3723878398533908695342758243199,308313424697861878548540288,309522645521213707139394434,2535607095586705494855033203588,309521317409670403855231877,2069142770024421090913625362110526580730758,275160580959274943605189786606227827592,277154422952952317414545497196648344457,27585275527173273435013798521613194,85080734133502650473727616095751121805,27666474501114692461457323891501973,5709671415983845592688670844477927284609559448,9817686608908242480069699531582365,295011108088938316237155231,309518217924320462598319009,170161711527160271948743985524848077732,3909592909584804773,4125765703511387046,24989127030200700483504968248896424,1245245808433158783942446447983615822915921948856593347,32470161148255189773253,37783490024808610933703,2535607091159018465829089356747,4486128434318420941,3763492480381300687475947514831,30830530399284500837729454481386448,295011108088938300935810006,25475914766627096899847910121712599,208709485307637860243042913880676150236,16771407327461332594139393022149968706108173282,4209126706414113260082641120228,151276125068385229210873810317421506467825455803379,33798488866542830005241,16771385549389606205713556529441638531110546428,137392037848919196018428872005521506458925913648127]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20573046349398006825603017340606111052083366377601891631704568976749569230300898827520474711471250478304393835031547161100290874964276658393386202217054699523331103056615611353942826046689017389659162690796702660580249193344339071133308424406139193685244799385167492738442992904815800915332338968761581720370374677960066351593185878869211970196160741945105719160776451628284205634944937947003601483476818889248493730739626774856488255589510329549367171621567803446742405487073261188864429011598961308079405971331996695969828612656186098333771122660694420705798429742652382691578430553138625834218799578541607812575021836947309184869842956148694939539258218690182542151272355957042829086715104435922684662584796294770411935781700539837630766237918781021233841772065590707322458409980245313183570798313124788867865519500516265537461255896928506738413385788555232434922304158454510638389554957631855254081751378362569581984474281701337343466659788896946968741115341046069234199837818652293489118256388633000207295382478715507778530823543430048948588707228499103028846489130502025614396109294449016847082307066824007414205625136574102241321060309018707115724627308699222168520680434437586691328279709523607413823547349693639232973798356447021428954851203633177384670431578619474425051203047692487007883629499778367059006710982483491937137680860366025693287140694583164234983253137836183083117708630065724007148401026016822736780048495952222649167318615365591111247518443241236410908627101155764702164497480297628900802839957699337300901697161960674219135291083492761131923161433521899830803094283664977545187361237331618193544978427220143528992027374308299110337053766798255157058922319836148032278391839990718392053964655551274371712970932879003470687031552205892363090034591005259704434850291932287408678961091604886542774226775899557181862244883104856453488612023080758565190847525282922932296944352436111561555875925872276744336797152619916274406232012973257266925895988989934714548730933011006234686971635875231265422434339453797542461177664367800806933552699127598359579433174355053692161747541878711347172032001614821053150235644612777023604399073010231023996564687417042298554270840729578919626066721888857505315441837920626800436472760977072992283530176265070733033400251960239527024244228484487945840986302817089559816686067782730672367796444942725883672201833051588113962938884358103628302861213835574902578869462966758783066523342519918529880744020837243046413059286009087286189696340851088705087418310694469883825109066053416062701466485724322023875329729677440781633083177691284401491719403862136270711518234829991192029037544216330341476555579162217890580901800171711501399630825461132306553543389481104670829047987334001137310617180479508440471298035233514610326363782909980049943255702955089294045159811023062775919750217491127151280768472247191764608977041405277204366974669086073849966571363627166598653)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [696981374021683408729886701797839614028808,10884026937243248534613395312752691284942171203,19960208737324494452344765805177926,9318321265368873911149021615724841558600435135439221468241,2387020436816935488611519835219,3235563881373128438774110139435841216673620193432858709381812159130720,3235563881373128438774110228660610716103019100564371005307373591342191,257530865419563517665389692,291385068013400438760287357,24339961226686310250395827815459966,137386863580520859698360655193359660743264448588927,3119722547176363657377157426306,85080896432399607344244718279998712964,308309292032646041163246725,11374420035254300493641834824022009153092725903,69792412853967264750987281008649004956810172345496,3367337155829698741366789123225,37635573774458804382875,23041728506161468258095874416716956,80427868072397680600426587184396414115,11374430970148408026223771425199643714831297711,251480184870609704674929845,37635663831053085715638,20771713134087215055784415351221433,227318677565578017557153854616320650428,302259497341747723753041085,2476109802223597352983478250686,2900667843649481945,37340551996411657497821,301058541002001273374518556,35274444571820121533737,58490900147502390790198005455852809516,3367345621852282965716307160469,170161873984538946456008863840242544024,3060309892199630209352917986715,6277847120962875655219191857390331363529418504176117886370,3723878398533818651938318462371,763347065630008483196929464869096269256593120294776318,664308280484059270060495355668400039407103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 29094448363825825695661763338785531453825323871484437189890587463367667470219144099945778580287924944187668941573657753058163683638371609314475142958116803244911792118708161399855380079459686392226906909240508573488564125743890437897869537078685143342705125238723495193589320738554898168352118296919240765702494103977992764580011375597555413378408158442241385664514545791203892601253687167576289354517553916587361938709497888779750295765588634647302642506626042222669627910105489272077296609456430752036016177223621875734944584008964219387269431520980699373086809523656585066154390733133118927948895906062526696412851941734513806887012243869706986155338743044054633805711635499138818640108244400166056688552741569507113331555321566859571452847143115263520073291167446837151237845900854352768057626497185591253996987044985152153380412862751295331168979785325278959359962029889925360410111921359760996715244645878398405748195421611389375313849106723635938069676324609417013431318532367863692760271476073646227022574080787619024554757524683936530926529768222225133871742324327269021470703438753719344076418848043538065419529649593062421530860134351250829330203222462127153320802560701653510823285657101373858800739567429880386650342512507672034518435359773920686222981347355520953889263522255029892018369731494690721082718638226749633597019514219916020110948459674468671809394512877945540663831984899245413068835948720612218361374989452817554041438743436258813169271993889884307326414837809085115003375224305139829854027838682026680362512474786749032610614681290542592793387648709044142760377151772138769230017345590892803698191278168184052916372817212399099165548575181314011753357940836957842131606429324750311980581018161762012653504687451081050814867044094833224147981887632746143310439630000192059476216032170028448178753179228143876490948949737982093298024010047794482461812055629824351756285396858567704232219676330950807388051252554791247943954667715454172194781396183063839524320508803156282568346520309862705405795872240094803561138503836855308964207706338342749618451971558564046069846733401174978801729947352959742962611945808911119806100151793838650753654954748975696756495515188515367729926367337393087943847621103157958688467377688643707313665863220993020731739567151193863914805934022947555022943906031835967170887069007524988646191967847922427605626695399599869613978288518297906685535905823698257817572506371370329636620908267282526366177448248520979342995339985303179370095021823272957888276545824130096789892400782001603527704305165086915050107411045518302929053399215397815842748799770908544147980823925849689892159575450296911197614118013812140497038688902571925327634737259642759031928691351001656981740744589303576390903462536368417871428641524229943326438448907824680420250045595725522955088573703049583185884100243952850810123679860574089833145174036532589307611424158205587881123627465247386935056942886)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8609127665863885164719243966796142371498765830,102822358558,696982703330798934589699265315005591989792,15165884363526664913933218418854405305583414844,3367308141019678125708655865405,114096778858,5174360963117194696409208404110017364249685612,2436534410725430145578361466477,253898207106860092090805680269757623928,233954513109755637540777629268199648889,1143497889088565393482041514176965710650688576665824891,50825227534338657466936807752408055511791888777720729725972116,50825227534324406755498950294390513683050529975125374056935082,3729330174547209899,1245276865699453586812212320080529463196825756075962062,472846642589467,1393962083591618358769424305634647139462942,225993748123297664182642430146966597410,4269801720039976740,1916598574063458259509621684160089956560682,2535602258996902140193845063469,4558164054496522030,20771653705711036570010122649644850,4486062439458418483,50825227534324406755368259933068663773262703139147630237855605,20528264790460131840080213330145144,305894982114204948635266937,25453237359862350709002433456254492676526868421149033985958099745661202636347160395320180917162165534507665438229281406070762,2608795798458373497814302528887006747651190102075929850213929262449668122024390639,11285532917587783696517181746561914646093934591]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 12868070067342527286087998967543576030067900104543721288863712177735361623345206334206933807072706276251332177835293930049707984457729946075653970704642692771529288374202449277267647681687858402140649509842457500879392825854628918045727002541713497015324299131786290893125960343644059175973816183265940576828926125174945922799827539505070617531463023515077851588835364935399777209985507642077100428043198040382793305378654808256820832653213843375260193518878223086098861513079560855802827817269755243935092734114915120680296124463897576553955824119345275891993772415046919115472716769969906613701502298541422970963863933916081058040888542396554528110984199694420533244614234420890105735346236883115602932576630475104194068479825831121539589948787067044056082106964770832948576309163457693889881048696883116926100853116117418245853756141500301152333151489869629446615249160003841306830214566116131769810843364110167330497236573926492142963057943571246024598649661976408571586797380621855269557997426762724493942634280614893015327454172824903571407694347241827174640872870380198449726932183146617733884852816232985294689832360258525081199477348054024498679453793171582957861461709798955110170364983790578577583253142918823063617963939544934054028828858723020731819601870472987484102321829281774497848728483034711660993797385305886568800038273884735781730122928451479665533020295189177960256085741647131685360484655511121374274309179735375765953414310138742431629828029574246957336790906424992138403733757515354848964291347329062666291383958406267201476083234402965441839249184669730913164023152014699239316808361957492401433153949250535117464582423139852814627112170229211149757994909870625892663338343759878316240608240101170180094551275129265636620212755065736872956436585877298513131747300800815758558804990604702413286625438964817519659975524884682324896786042910702647194051722756424554627989097523882675673656034616187393771601298814802765783867522865422480347876019424594818715210616063668385834763063614820335195145936805359833093934200929882290341724625776087809329203083471922303245982515375533212828467782556593443501474714471181138306074727522662765270773813222251491744658827020036043606466755847775120868157298571551590347679239117080282358729919674747039226120856406261965889882772238419538348750548565543461978840773092311917190293540861583946096661693518204153761735919115557083600624931808127831125948155110433689693873636485948724978345176304500894400203296248423070350303063251662962183391536710601486235311965208491043430015237522728923516364610350893538306297451353045776267056568752990787798783441809643264975594992983376572402625087398072310719117472220573706338915339803953704496906302623458492125252245679671383805074937922966183149576031852326535357969535934093229332777308798952784425817488912071265822949293937870522182316593120)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20771653708129330787032541903138954,302259497341730100159819915,124604166245535766366358273303286715139693669396624,500954137036049498684588010755248139677847,2773168248785530329362929954975,22717170354137377332263135310557344,1524614557614944906539621125509312399683749,1393964741804221002479084519859043618009260,696978715322035523773821349377396588556464,115706867889,3050424506805154581182138691762,12489468230074614684549103394635017948674797747,3387157494051966750919270117556,3152895787706757302,13738620298054461313885115237059477290586091707,302259497341747719458074844,6204251407998584808982982118401381052868674607453076599005,58441194949686898077918,512428528087265,4817510920336914944484290252481657758326075620,2535609513438380744113234325736,35274372424054317789417,35274372443847674573034,9322408471700717018965668400616645801611243792,416360263961113690161322514970394758672346417593334113961752539436,1377623212498373719080254356883194757394739,33588581533914097254983533853290805,28558900526089675608296530587431222,85080409446566175637804836508893458743,4594223630059450681,4269832506096922938,3451289536271081566087060105274387728937613185291398382175065039319355,27747218134252147847485,3387150244924393752633693909311,308311653612226236653711680,19797890041791246993900453969015107,5296687736504520183108395923787819319633952995644876697924,3723995678507222218809292894538,2079954478262363281442927653195,3723878399419406515649801630028,261155133526670056931209549,3733781919438559667073520120142,2535609513438380717723344646479,1125541151630507911615351644249506143182195201311420768,25475914766627096899854507191480674,3477168185889272163,162847711562510269136046826814946324857,6008056060540857626381962451036139583231500820529204343263,1125541151630507911615920195454489604393173341084496352,340173939878660772564617281601076764777523634516498278466586480322692900631019,373651937880162610818360482757510258725968186667084262320403823256121070989823]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 108745070352597142902305542630406744804671753824749382374764212743838283419182878659209135117905842407426138000875417114786335663508628980833416491066676285876514464942746216859387012726740567850819540694899926055782604708452846818897794238415853706904303145614391777341557331832279965336039717546864179335858645920714556568190499530585450492079153484056909369187400841589808757846608292639294258841404198994235946882057624396800375610807796957272238576371053209247751569907881019910821549980956478879490096080070760676958790129332062824685672052578071408255797609801108663387476082871880642164092124023090179168985449825908244102448082527197157407144603535117783204889464503305200652522115642513409178962232542004691112186932816298215202336155821244285401737844254580889023740728456538918835742339831606247520772609750332794700842621687652555412992548813668084497463858133569285555810662515869275985646284692467082783903406910500822189293330692616469420579290512295394286362542266743006055098010732724440650938441785308029681893944940691407999133877013702513598712904321230923920207299754110614441863425307550356844844054700041832728425501763021311265151082029480181977001611153246771265326147486499589191247826090521153365019491596280792219174743791293766066823201188348761456835460688592080982414276505244414820052340116442892218883971960235414485995065719051619245941921722767701739653967759798517266741677399821415579580967516166226834373191537720787562728954540689337311821506186980988083303670300345619894056555511925174923792620698038707445582951183032130413685855080100510025449957161152994145877618065786476048714811141148382927300827452441275279188598737870143726047095158691113903648128160670813957910462910741084181861622745361098655107438659449830050848780560124503011889768964840467375803390117053981832544262994746813799114412244502981426133223936834362158452089662365108919224296729758651418743945235367946693611403169241852813069814165090048140655424309883668369870793103639484200610234969491625693312533131278434599106580296144021010384364658603819193242315267718537053234141998298959685012216834643828911610143408316714766894040110361977334517180476190269172008254456493660722531558309455374597928019505814918858581055841262841324446780606960749631591244505031588901673203407176561218218045209811482438768450698289746580940847485742570513809470430105166439022599558839808599667930504019191366514220711044963644551971915406322277978784066023109564491850525994592961192867726333194295262285221625422220678939954344885899158287678586171827786701530814287783660661145321963195315325508017236321018704229154489022800412946582523410012029893900500831745053306007979039353319386977395195499025392868378038228389756686430735785905178261458519496999529134499436830219587256790586572874347062845901016843054966053806595123855406994675178729939604620866307443722610176567887511555947817222862878738529081)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1334056433762129096304667555602443489030752,460609592719251970575708926,696981374102783347463882910898697907352321,403193816899512800764864179211291975032789673016103064244763112315,548798985603532095258418267309239540371559924271250868541907817883958939173795193061722772625201146770431]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 504162343833327923000229579089265559824936030975730003351438415182048563084449759910159341752445709175043438334054884614777694545732849647901540280645837883269910292752457665335928607304009489493662447141104305317980429524162543390452732293112986288345796436164045498673024556515320177811155279595743057450796140703203496319902029866284000792962059633199490983056264585995220863676885270874866100949387674722980675867012014628723854122987481422697243061478492134252343222098073065983817958830220412368261655228480480993263425738750758511691052300476065191399806617686301823489156144089065714367940443650767173371511660674019240463516594386726330653292695392827705870815423784073051528406981892843434823078612462833269578143121823101666506936032310085489684369248283769657718574594587320648223213567005583089967927723585646298599845164863561737020163410373496166332426739642116996280405333658870294158107050776593722342058121148217896570844500137121900873496851454182953692703835843448190380813911042189649095350286708899339778738872553609271736470712424638781482122966766249701527216004377176367621988960630334838081552375774901428364653577671605640489543503756536819123476530651405902790940772254685853349256954279200949335272707689183634739619197231356388390450379501626651941630138910989797109062881270889822007926313550725602980743103845067280581864056853471664727646628129598690146936344835657473822589562700314606135708382378265823977457964889609341578222212394295450628136035950905636066271222804694372035471372686192980695175347516880153923399807881075519820253847919372066142793036998968720604957079128256468879478717130280432544208488247617692732737834289125881437704514486496613281967880184158450859145910995521136161807968308067810673416001923352334329250567066182050879894493453903301039037877047889535285876671776214181806829565698103608622160953407422944764981168576008464104984339599680878816137336671112251993424680389913432549980952553600335035349499454206488243080545078198258758777387625325255685914282081507429400189117813805152165821234619298329049845556314974143281860633254346836425975260040256087508914830673287243340044197260620861835144469771547000140028412302534592410892112622503940547613728594349798036546345030522455922984783241073482653435929492113867098478463248741118602190796291462401138339163748544113795625987890425418166870607261336793842546370736166726232517257695270126483041373052226758537926695040431275797239331038282547902171033036551286986824153866059298495985296309155880322795231667505332348865137352788048856551661752631655054212851639593082474064971214241448670948075550602366056586392334335080646822980620392294321044124361972667796879316861)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [49217995226991307794738950962036153587481708827444291895178256,5397411971243194900738650048891019547103507484,5397411969249352907061276239535308956682990621,69794999756745841757470422772019969034060160742433,85080409278156758284847949072724276260,85080409446555289696609179166680167461,2864621454982067238,696981374102832885625458337764288428258351,696981374021653717518251031100181190554675,105019397459156566454308576113694749748,1388501613280131897312077593726989168686135,85080734133502651802055275002784920633,5709649635920062280552764076766525960737666110,6008056057979437931961187501513857176953045527837905663039,85080409327713050205361769213288133698,2535609513438380735317409576006,265995560126508718927524937,20690563683795981453724519863497807,169497097697633707674127224990917899347,10036386238300503480278954457618937983026509021,658844488645086475197946986103024988763358,3377211657200881565926217364854,308313424697795897379829112,658847813905863385236999176145090904470908,295012731618618159744038269,19797969284462345950088678071252350,80425758533430589018188382597249152389,51227354433116865446617565225698950899673377653231352335971789,3525801946881099906468214355411,24340010744287881665606823780431316,11374757673133321302774188681941404094517687768,2582557739031129281847441443449207893579477367060083725294631020639726039113791168690701539468064118341864474557045683691,15178768323830672284493798571309038157297079030847746974477652279189053590969678181887]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 20094505982455008351047385264086345719859985562404010722757404717436007250669899911832336861074520017604028203908983122895489516025730649478548356149755176592953103721273544597344427966913261977939942701299312856325589186483149252907528611804135161047786480104914848191404591877910902775165849574180296581249389442107571619897468641124651345924547358772147511315687689436512548396651994557533314611889884599571489559538212621785017374382313047267251271856849799122868213912982965375930668847705443380349053474762008271867255564868230826403572259959708314828789539330411017209773471446567863610787636120786401829809634076122533469661414185625409726542413609614633603312578658996151908777918382311938898620057445270189972232980713719404232448299294427193454490545107346483634201050332378484698915595976207994624130523029268917262467924147558148122015590281145386872310147051433372444979893689474593597719581446440907218107197442442172415393300447465717289673003680874892570859451840131032650014299629694070949058791049553924115186330373223543243046636676158749666716656687655733323255239904617118377372035741821298498552409592466646666683504731750361395079354779159490865923692569859989375116148962581550270899432632576108172660277600031134699655926753440476487425104244663113105333348339609521043387468344729208709511014898328573968348944917893117854742384621868142295757355181470070841412517630901222288690952360808434158673044565164521287333978076604996812227263147785785668525500412877939037762965627911817798658852487636981253165739191304472787859752830590430245343913435278376956651448802738289250906966255908973474823953459895679122122164342924625358178001272251313939607855625146252316168679027714613662220953206234057163616662024890172004889976191052575025802672751317489131870497386851318825694664793298837468633248487719532478142458873609516287415292996886874421528886136234980965421100223756075296648374844216266193847367434718911424650422346318209300082279044077597693344195913870059019534370310601184602285724466623618604506033205967655788558364320520123366544468072040017726609866159090639961180977127628545226979621885625070122495521101845230578882643242465926812753990401582186576561103172993987720449853135918393867786690935554499654518781228515734881021919321994215577875621271473951222582606558460602604135996151958666580090374528896355157270871788150639908200881678128638915876444474824260269266746223486038828530938565093966483329907736035222800097483570369581461971759037757851076285623401642017064454592282134380665719995300954292831660496380419299291063153583000821429979247177338976530575798341226955348631240653605500365328582391194342937201139498665853924623451623160571064859816034530142133811629291156568687101692106899187630351420836062074889115837812243816793715884330971313341139704369797606969121095661582663546883076)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2535607095586705459666366150371,2535609513881156660471224088295,305891440393341992135472879,35274444560822589339380,631625224633337783838457141342288332076811,3723878398533872664346716026785,3370394884116039778933579328489517786307654673128187888692486577502120,37635916076618324096974,37635916048028336601041,51227354376243621430833870926484199815772213883226740981381077,3260969004756776918,37635663806857926162392,20771713134083672740419935598295005,1393966071762383533127007692584784856627169,261158970827684766871893988,2228553225847193157073919129574,261154690570570116933531624,252570844993723508733944868938359683051,1388501613280131897320932553352704697350130,16772022499487229543104469770582475816322152437,11374605215990840502853080362509074617657341946,20771713135295107641551540827731966,16771837385879624552580341709830894660703008767]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 10695786681117188801743840597502835248420226302190891475716524410576705093077278994209545567326375659655760194985211295626707606966308931133266065844536242705817675355613124936591065623573788648872542759465661417079321048638102160311947460509572246152129313144177068522138121341786148348142795557983194096735223876898422109703175734160052550284727928041815774254211055671578644943058477428043485343065439795516741817085054308980425054359172840610047204934121572230026886579523669715974459794321545297164117468503698318788753108638056279351851182485877568151193497268022890964577064649416763886076135945259789669567026337757060957812956716959817781672615019471095219803237453224937987598756685944292301946041830630656015099560734954382048498643339559313824166978971553697525874197110862210469079327879588440979154038845272888241420401701309106888347459933529575509994346240705612230284802256909650132680494391019806455546288609513903815136776280243915681377724938067166118586597313337821432422230409417429802053872696211319826020956019088563002886040987510797613558419110286978179425300974434116403479798080364135770242589867879444864012888322048865960513910117763556054846838580695195584773137166117295641596976899181973461305400671098747884970520958454653756032749449880822516807820588582180330395338467720073556362998633487096053281613881440883525404604212993031672725905796846872089617214410666265861391084615904685473030134610032860135036674274030859405621775803382958854440355203326872293150556344125094848586799635138004414710105778450687284034144779547431911948790559202156765555582113000581357647515876088452789926481411294010027917807000361340292491629865896004061134194018267379453682041616307566026451767525090265609964692359265861640913823124357761710806866923865041974025364002934143591091172246162087219709794256385424155964259239656579028131443922936513839009803682461515169942050613756239528090941907460411675424368158824330358562031429068293301399204585148813200343714766977424379432131644237956132948081515626270846974387129788249266755455113902373427263928840613518425037690313116053019234393616226747438985546659628310964568792616799456076653552749232620727599241176773156964628699619580384771750312988616991361844815494383853909963476531880347245752002190705146034867092721273250823278396518389815605097363879615890115716703898820823511987506464290323281175780266472662162525972645429821168906978299458243705297431524163167213467714166296937102550853795433248936766044229305495861685622296298821470894918574999646250535212565234497529951999276653401909651205807902546353882705912785143177084215182002444676900459357852010785680665917718520828299786762835313094691346534756698580398914765608371924456606510433668929834819414436422266680817124257983420313646295000864622167189367393310426475966661832977563868)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1529994602086104729265390968916284338386949,275160580959274943604685319674408876039,340167535125416261189096384499789288602329056901908357977048965582931607566356,20771713129248412454085742837118998,2525686645587860679074663118874,3693384937730357275,308311358410295443220346908,170161873994446093104884662605880506403,35569538438201992591397,4594197233455872041,20771713134087657903736380098132011,309522645683371894986717229,11419370059213399892184681947863272733923817527,295011108016880720856889404,295010370147117771401082941,250569863037253999955964889059222501438,3773381483992360453135567304767,1361274370817997264504687130654354963314753,1125515574459775812213600940895481980455807484165896267,37635699906023689304141,120899075936034172304504912,22717160465124173262914251029002322,28883300214535773545686455465162835,3367337157157936372267916507220,3763488852275532122107911190613,309521760077484973330577495,2786624400043946248936208729233732599473315197837849414820493712959121871579002984,295012141214655439283828841,26713858069393739004012,28883389355891336869634971273410671,308309292032646025866492017,3621195402294605938,327668424521844,261151591571659518334744693,29856974738309073029393002677155959,538787542874233,20690543876752105810274801710053499,36602664210315654477949,281711595204945775912859776,3050424501049752422387882276993,85080734133488141592878647091749599363,34831632655246777530502,332092512811143,3437763482783197010497226002029827003803779338490550583858412948699277,10385792154261403776670171677898895,19797969280835569518417393873238162,295011698258590702987819155,3723878398533872701730648799395,230704402043743882996240450589005672244690362502225583152875278129337834289346,208709485307637860243042913879870847174,2416724952245188607386301282514,28162158444377326945432685460207367619205259846518124810179145003386157394,33208084960996975360353,35569466310229545761153,230704401976339072983611185497640181340014659109209409738603087084272321182155,230704401976339079009628851468853714622372505388569169196864313769745453562347,93180765929455458895232586910220644898006996138482,763325141053273603281215170718297205022141714430605811,696981371668339547112164735785372838672886,93547479465171850584591822789207160786547175766524,170160738060650327180903935092184529407]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 329557634774188728676993917182502472161508385175794330937212473950937355243671508124942170681608250815568935889941647052305036914609339077279328588692988273352643573848024110148719023932569536222333447340163481567183473963551214426718775782131532354175896666037402905859170246252155479949921359584436757186334607652402122683580344789206300399012983968572421048013300674765018044064500052853673386830702280417915313427817380829653374659347617241471927704715782094725923936628383770577051926475901612435849933926399210938976759601721389863767251726927724638553259460297140436667488239780203107181447681655608547889559103806763447135685261262342068404646791392035660802778179119251206013000160353653186395588254139355457354842582032579539039162676896445275259827858915255520502732327007373442110840673557688703382260682800555456851407605355602170377155446132924320057988359931440573921585999800759164447091349179223984099797722946647574158947662900886049961995540296422963328132797943366150733867731837695291480506061353504953179483340384845293630680750184752867730210538834376903018313210278933905844238605542843095748664364148160003639754736149648861714956423956239058123440252694933233054665480490318262253478336482943761605562524756521127822203588756747285495780052764522886889461674329943355871634320834593516404947240672052427912151793793056842198899728991059583001589021920813669638813247546210418239450286626888309995691712151001025134489667747337238869428137638710511710397905610815583451969298366846710975682624796892788102986164508865339685201418551436796044090755902419149201415830264255364346517283696960701880782346973045147849149044736271776153944278146839149120898238748719077259955725620701831563182788929005890859507089706656635818311405423310335083086239378899355147223122716777131453551952018374616195952924789804071085939946509503711240064665608550910223370876116005405996001751049291996764497592884202913098034145075314436316623283099702760796822029706741986410424447372234788719940155009762753354336981555553546848258372155720827911910633737824909470075686940884100764296485931694890205457478842551179459903079145804815593900400602089994311894764462925279891462422159770250474563604080676586209202152038654795519519103809306215417923314021622598927265682175175271771968523684377243088885616958969546730744985481196865823916430027902886381544187938489619229928651105707026756092707247320739920728195360503029428054901642205719396526870900564470798894776820066769431593937834140669222387377440830367496686931135250952695989963169938709422756984440684986783779638825982555865561909989391098023246161312872880960824044893728696479196827201180386483821698719878259399835177417353972759810199633943694472255814113700585890924106620362126253666781343827760540868826715418264281192715105983689550996229967182261578193776069476695726614538398769832543307299873965642446940954640917373808684841579505350592239414608933729917353479540130597712525196748196690846552956)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3437763481979654168143636176357799858783635601830177949182972389636707,1388480343036021127503721462058792428124778,253323357365080137438922435234120066269348961213216240086839291086781960043139,236971303337042981392005764,30506893262560675186602127021324933,30506893262560675186564740404755079,2476177490852416044204969441929,19797870205722820133627166364711563,464029343234700,464016995138189,36011575443127452580496,295006827147071980487457426,3909313615108520597,3909335605877947032,3909313611885722267,295010368921859365391841950,3909388382436473505,3909388382434507428,3909388385120893607,481642735680168,3909335605878340267,4017487970317318829,4017421996933462704,2720464469087763123,543190959209141,3909313615106947767,3909335605876374202,3549128999011891900,3549129003306859198,30108635455094245341888,3549129003307252418,3693384928871463620,538792912632518,538787543923400,464029343169225,309521022117658833593449162,538793987553995,4197618765568031438,4197618765567113937,3909388381899209426,3909388382436080340,3909388378676411094,32469800785501563271895,295010370038993982719671000,295010370147111172987042521,309521317409705596817259226,538793986898652,3549056431244458719,4269685152475921122,538792913156836,4269863279803906790,4269929250501573352,4269685155698981611,2416724942208124122881864776431,4197601170159844082,19797929617176841428231210399316725,4197618762345888504,253900693057180352771144441,3404994012746496764,551988125055742,309521021829358071515527935,393660598139648,2792522055609694979,3404862071351163654,26861179837974454254345,26861179837989486639885,26861179837989486836496,340889142704913,2720464469087959827,2720363298985622294,297428516934245598341315351,3188794843964259097,4629973125887441692,3404994014357371679,4629964329794419490,4629973128034925348,2900529283439541031,2900529283439999786,4630107279459367723,2900458905568557869,3332927624225504047,3332804475701967664,3188689285478366002,2436561009454662877050690353972,3333066162691521334,3333066177724300088,3333066162690603834,3332927624226421565,3441027209422125886,4629977526081436481,20284846014734398791044142944172868,3404994014357568327,3404862071351425866,2900458905568820044,4017487970315483983,2720464454055377746,3440890868369668949,4629977526083009368,4629977527155178331,4629977527156226910,4629977523933952864,4017487967631129442,543192569822051,543192570936164,551988661926758,543220756855655,3441027209423043434,222465965343991384744147819,261155133346521670568655724,261155133526670053709986669,295005647204031185825708910,295005647204097173703244655,27747218096864454392688,295005056800169633320156017,130083280787847178787715108692435880935307416845172,37783111678449780800373,309521317409705588227324790,229723652944902799149251447,309517479982482315373722488,309521907705524752689806201,309521907705524744099871610,309517775202462693835422587,309517775202445088764476284,309517775130387494726548349,37783219778036588034942,309521317301597208548686719,309521907741557939702283136,309521907741557948292217729,309513052187373504032684930,309513052259448690256657283,309513052259448694551624580,309513052259431098070612869,309512757039468324679859078,4269898481625086855,3404994011135884169,3405128185109560202,3405128180814592907,3441165773926579084,212794558642941571084336013,251482546378114711788469134,268409573888082164520532879,268409573888073368427510672,262354761052225871796812693,34831632582670418066326,30108635455098540702616,267204780931648221076175771,30108635455098540309405,552017923554206,552013628586911,552013628652448,552017921391521,285334240503034159461448610,4269929250501966755,4269929247278513061,4269929250499738535,516831403195304,4305958048057801642,4233759698275679147,4269658764196854702,4269863279804300208,4269685155697146802,4269924872050850739,4269863276582681525,4269863279802071991,4269911669321382840,4269788524017236921,4269924866682534842,286549955228758911361661885,4269828109657062334,2540322671741647808,3693261792425294785,3188794843963341763,2468265085219912645,3765220414042160071,2900529274312735690,3765255604856699853,24794892297952102759375,24794892297939217595345,24794892297952102497235,24795396701117885365205,24795396701117885103063,24795396701105000201177,281713661005989281802795996,280502669871779273676962781,309520136601859309996358622,251482546378114710714727391,280502669871783671723473888,30107626648762680130530,30107626648766975491044,280502669871783687829601253,280501489100014571170839526,268413411711666180753931239,297427631382417280946879464,297428516826132819005357033,481642737187818,3981663682461055980,3981663689977641966,3981663689977248752,3945494157615643634,481642735614963,4017692487531314165,4017692479480085495,4017692487533476857,4017692479478250491,4017692487533149181,2535564777426914143719394917374,268409573888082166668016639]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 28796492636859274849912730450617969093754476827238475882434337408024960522174662783442196016792814653428926823764732278410055055232218662113162043075345908829257049880314118917377905580578295680646532232920862430468149921122731406235248847781975575895359153088973530174277508362376353560075757956220627490745293623509446035779025761153479451977436264090522472306318005941022589531587492447433569184106136704980039091990016489648765384807193131480647645070760237284663534779998536737220479777038808043462475995511751835867962757617373386198593290314728405786383443678842322078444018176952284861577368400203160454761571541715257348825906123661649417202258496837448069926796701417467068342468114845332753589772049955951562916765801495742885596023721495059285329177192904075262137817465610491204980330299884545078010526288160525453303739695769229549058176894958803214578044715377106396759000554397040086593661681560398401129287781758099828192675410881843093803125109262475648507684276275658784374601343335205471288661732259338018926302227728357381697426938373492405774027243652723450860526728759912034951321153410908911023355115923363517021862631214138991365157952997668502959373523157476147799436304558936825089811731969119841195026241043394049163973083567383435472945323314561086632915228407510846014120520117686625255249535714766483907037208708856985372808194342626518823612007200811864881915322270722577116273803239335368157797131690637583229633618806648760335946889110923006046720015958209497169088269975048043306549073164990346440675774235659858602210420828920322646595799452588708597842188770681304189111779643090700227026986073547990869583425867117926222969890891456435624111870293831229597167921751698728728911422522978238308590763545168098019742395428844795343610170078641669850833812717844396702369635988534266014918588968500964661925953213356267030047307954794730363207976348276854563682188163548117879401548671103278279339260180298189141618707647826632850746682121087132820721898617054648902235026872377348696298572655072541654577143646339685016434862020325246084887020949350256302376662711221583814949205222967276233515197969617061785820145395413324071800626547172438113697454605062290765981702018648654669432941939838893516995802200163741601032721189689780519484823910450231262132584778813158429288647549197309258539993439695501618668812441543931533906535430126643354201315969897364908268234695091686277519999133172733505510251085737583959763495989701049339357635064378468303803929644387116713249695380474928029896309791025107135250696922770862689299948138757140668954322811936600518757470286344199860007132458293673806920646448134193509737911078595518820528657935794225504994450317848122770851591912437028446673502509435680125392929701886816838822339724526096038047417246725018256794524702002260383390859865651240732228147617206933889567673413571227364636286354373779965081189415660878599541384885620088453606183343279833747517854098482408610622280044347656168525087389863446524993318027817532293518496588190692192770532255177545216731487546146656381710817914191961003697402735185129408818274381879821409140745528219533163573966051268725824210276742637781801058142644953098176617280917409750122008995960197155441899644411380146866143108246232470399141471363922202812511603907520554887120011138508244950665361155078027923559604753455175568933842425985295832057370223177137827347930109951712893256987248088793173419518629238569746422140394214745470111039970750649586387655922220457368123990801504079442634489396316308790587066430455461078729190227314685)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [268409573779986977370618880,285334240503047360043432961,227304030166014491901705218,281713661005971689616751621,281713661005989285024021512,4143764709392563209,34386910944130993798157,214005550966207418919861264,33945342142012089973778,230931693140550125918075925,3711348761387056150,288967807336567059718847511,4215751927169661976,269622632606906276981488667,269622632606972247679155230,309520136673969689182354463,309520136673916904034286624,302267762383909433500449825,3711348761386597410,3152834207538494500,3729294959841917989,4017542958513339430,2416686261009979831313793170472,2416695927988831702742238641193,32173914026069122268204,267204780931709796948556847,228505427714204695943625780,32173914188804359371832,19797870205722967851824703669189690,30506893262559937046592414670404668,262354761052225875018038337,262351219097215336421571654,538793986374727,3981454775251778634,538793985326155,262354761052225875019611216,262354761052221473750301781,262354760872077488655481946,180149575989614603318115423,538792911584353,538783247907938,327677015374948,327677014457446,340888605834343,3981659298641624168,464033908145257,3981632903651671147,3981659301863242860,4630186457182518381,3981632903652064367,4017696910007614576,3981632896135478386,3981659311526526067,3909584125302160500,3981659315284622453,3909309213839211640,30506893262559937262784987995094138,3909335605341076605,3909388385120828544,3909388385120435331,3909388381897636998,233961733657485314798940380381366467720,3981659314748144777,4629946733313408140,4629973121592474766,4629977519638985873,4629964325499452564,4629973125888490647,4629973128035974296,3909335605339503770,3909335602118278300,3909388385118862495,4630177648204594336,3765255604858535075,3765464512067812517,3765460114021301415,4017688098882206888,3765460118317055146,3765460114019466412,26861684241140236860591,4197792511221316784,4197726519855430834,4197862859297275060,4269924863460916405,4197862857149398199,4197862859296881849,4197862853927255227,4197726517707553981,4197726519855037631,4197726514485411009,4197832090420264130,4197862857148480708,4197862859295964358,4197726517706636488,4197726519854120138,4269924875272469707,4197788097068678348,4197788104585788621,4197814501453872334,4450068862515035343,4450068853925100752,543207871757521,543207871954130,4450046872281365715,4450033669553011924,543220755545301,543220756659414,310712679785004512639499483,269622631183768794732412127,3909531339078778080,3333017807532866785,3441165780369030370,3333035376365026532,3333035391398722790,3333035376365944040,4630107283754335465,4630120480041352426,3405110588628548843,2900529283439803628,2900458903957945583,4630120473598901488,3441156977833557233,3441139385647512818,3296967002833042676,3296966987800657142,2468265085220175095,2468130931916422394,3693384924576103676,393660597943549,3224940212033043710,402469307432191,309520136673969680592420096,287759176700890805498821889,309519841453954130643533058,508035310173443,302267467199971058545212676,37783183744840985623813,2972668238117616902,3044796222642994439,3044796200899722504,2972668251002780938,3044796222643256587,3044796222644829452,3044796213784886542,2972595670350183696,288967806904151114130177298,4215751927169203475,288967807336567059718389012,252695900208876776013217047,252695900208841591641128218,3044734633616620828,3188920201175383326,3044734620731456800,3188920201174727970,3188920188288908580,3188920188289826086,3765464516362779944,3765442532841110825,3765464516363566379,3765464512065977645,3765398552374164782,4305900887143365935,3765464516360944945,4305953672291433778,4017688111767108915,4305962468384455988,3765398553447906613,4017666091199184183,4017666091201019193,4017688109082426682,4017666099254082876,4017666099254410558,4017666088514829632,4017666099252247874,3585298547746291011,3188933395314916677,3441156982128524614,3188933382428441928,3188924613448318281,3188933382429359435,3441165778221546828,3441152570391805262,3441152553748610384,3441152553747692882,3729418120178449748,4161763684406017366,4161781306925727063,35274102256442300448088,3441134978205760858,3441134961561648476,3441134961562565982,4305949251964779872,4305958076243524961,4305826106662468962,4305896475406646628,4305949273708051813,2079920626715704008259601808742,2436561007091750084027724610922,278081128469113808173677933,297427630913880183925652847,288960574339203587943447923,309521021829217317921045878,2535586537648440792181857598841,227302258882196275537263996,279293744088092273029692798,34388009956585591946624,227299897410698060177751428,227304324917506126621851015,253898044223660269723977962673650908553,295012731402221048802196876,261153657138559822728281488,309521022027578026697702802,19960169120815644304629995424497046,170155463524823686767427400600671010202,222468621639056406016048541,2139341748600753815682359770529,261155132806010540784631205,2139339328978659500904604515753,214000090081355298722168236,280502668286327467560156592,166828499292906827820227497280958905777,170160981231656687144048347234068348340,261158971134057100184599989,17526062023222714032383129681837495,1733309505859761724858858749370,261149820359863701973777854,261156904197888751336832449,2179035627817570763241108291012,2535596211121753634608466640327,1393962747637560196879402538445858148466122,6007765679159286966604687778005492590874221378154095066573,6007765679159286966604687778005492590874221378154095066575,162842437937906643575451981415041121744,295009779653006064391699922,43390466123043316122828557087554658497778978050064400920231381,2188940354106518711008780500441,5811884625070102944091337900639039053468826569955827138011,267204928253599367701544414,261146278386880552751480289,1214212565989171554516800363926843030126051,8519570756180782955523260975531289841387322852,32470161141624292916710,295010370038774063212281321,19797810808792143845019493331156460,261158969818808070590873069,170159033932141251440337205470414126576,28041321078955369512436,287757109908769475543449079,20771623968550035493797628031811065,2535603468218824695829374123514,20771663611648611601989458031820284,2709726427960032557160003243093533085320092482740139681245581401275903]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 6254207842070773865877543236057618146274336885674342482472448896308834433775131777123579755255210048156600538853579297217698661277027269969286229957856524767586362312840601914006170673077855864358399263534121040698885788578247280476620101656113738506601465104008071528285876137270054287658918698181449298484141685001608090464168646684776387806396576148683620140597462526528942492800708529927137918260947810192284796409531457662293557797291211180011977408928753602348511414914114084243328677442377272327266108468414167733994554605016404909073747230768918287969452101686829467537109781438727025373571490392767284643202999861340716173320968806173311870352895949784292195017649975140529555644339119147116753377709763701939523652864020688050376392690417071792960666147645708989326872710064957131813234007049536607230093754147090603408033513149467982522564491529930103052030744558108065285282718114607520612445833034752216787612070988195158763600792860596279455806747516949366806014181732957803326948460084646107551660803698637701777660918924015039710272792607045403088786277197997290452209510280633195022762441810640525290920375760835748312432113352164400120809719232460689787054945609571696889393015245414794435963055809582562115563319732029984972828378807586081719983427104032458597291348938657938116942342526651985990256122856884609156833733042045408417374100714117420903599585537928347567604217567721327853533525261325489753709545742144353594752129875431621101291179338522012431889621925465594792026702483953507584814988900018959258504159134934135482070106942985951867381111450796305010222012677968991632186442931612686097219500729600556471113005466913492557782808834844691563538492843325073086078840042589637832427429302693127737492266278478178063885517214981227120065099026749903847608562526059540124735424052507828907270215636488690652361040071103977231347344928264057729839807215795514751381805777818095570076520611377143420082595981009345075242296088335838518780180102299315536591004511929534513428916144248452010114440659876184281325101546630122524853297034229239881775487872529276635598811908725453296429630898948796901506686125653290566155385235151413749348657331182976913323037107554084876662807613070737848255700901130437731310446853993273084419452982106816960679422255685143977130267771938198706868701123411379029701579629548917673646852381980160800469303104878582426196717518970826912786616738679658739441026911745296657847240274335328164639080252588171134299833289096927482175835186556774691372491229875020495615984942427564229733613075357350223762946692081706041969956547987720190100280940195466244457612593418311649273070828454717481872270374386413781722574577661740120247859275865997965744151940131888584858963217388914070369670532636436904657991554053736743993080103317661150572955609373440637454888382115844851695320383991969327203786049512604654226673402455435635748276741299731981174881005523686463551449053732323752287836442381234085626632581497001326924475636507889137421317603283328881729890802930812783617428980610794709535373842526337990906841099931318485313391117666580450833848126478109285535690452377979015244943180412549323242310046380821622654989378213199406639204888862936000046535062109250179551840703876169699606677963383507359985688285508819083835529168808468291729677361782208796220449799414124896893238530241583585314540632055258165640650440176448594812551224153904771328350931368297715104655326340436707161129699787465225402730415520770675187895766306707338271064973603682677537581009081235596077477025217128876008132819775299933992418999768625363060119396386134684031250496658737008454545674444763657356857577155807000748686229156592045515365438851742340921516544102081271939409916047640846938282693732514513901322780414)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1725645590887794931201516766708437732929853007220350558731042560556545,261146573588835516111666694,193440528647535644902178315,295010368723722972020096526,32468071220708540956178,288967954964510066754928147,1393954106114065040293544507804626042174999,170161143768267149908631502665356951067,2367204931050850553443844570652,35273904049691459272221,7181498804399222298555642986110829446556466719,208704292347160039917607896424129674785,210371393944979154694848038,295010370146974803480034856,20771544684763355480449786313719344,3723985993964836054261940633138,1125555037457071106449221045326632173673062644692172361,2139382852079269301783479729741,309517774391616823043767888,2079954477524385385892320919123,3451284598551642012119601855488604657441112372583983811850412581338709,2535603468218752640433017273942,34536322565486465269336,34536232504485276040794,11419342826653051267887532238575831983011675747,297429992673586770173771366,5811872652448824060516110550791870574097408662850054536821,34977260795473318559351,390028974887520538076436288131366167281607922322028435353912098424,1290433157317732867077861960576318361452154,261147459050506075830664828,4522067079435599485,34684058707055683255937,8519837540881466072062856503897828908992183938,227316080436573298571631918611824426628,19960030464274294592935722260119178,1524572014448781904819577396587117108936332,1916577303738237712725997696316850756927117,4449939106989620878,265990098719082874792459923,20771623995146403237001125813042838,20771663582629964478425108410547864,12489457272583550074175723276909850157210287769,309521021757291681923481242,2535603467923172352289665990300,35124870803259837333152,2198842661361722366229431205540,20771604179638571621174652308569767,9946829340583293572720397065254828850918604457,309517479477901026290974382,295012729672812405223931573,309521907543375366842171062,15165454163532204073131578925150573191020297913,309517479982480116350467770,4269801719767416507,253898044223660269723977962672308731580,1125515574058329688326262593106151469727911573586722494,35273453658931121897152,309516888839801699788668611,2786616250902425889251719522988112537781928139310941486719390166602388544546029253,24351954225629182443206,20365975776477002337445484609945289,19797969277208054009418049148829388,208704292347160039917607896423324368590,2416724952243531265129094725327,32322586938345965371090,33945288105411483811540,1039986664815961096132271329015917275922134,355454698479887032943815524371597535699703608684445051678670339905,332092513107778,83085188219319142924822189584050437964,287123064924724094276169424281807765327,297428516934113639766048592,233958488471912458624851263858265833299,29856974723800044570442618959871828,281706577618392367849553749,10385831768338971542009828029906776,2535598631332954807236491755355,28558900509164714169729300489092956,85080734133488141592428278340436246372,2416744296533735573023362301798,1938474340883302670392034583190332042952553,3723878399419406515654096600938,1862244444553102835293899584075640397414254,28558900509164714133691718383452015,3367337155829680722555200913265,2535530923371389792445954539378,92082716531,36454964027177931063158,696981374021505145368362236227499430133624,355470165798097241466711564643537143236173316326507195074848636793,41180926222377927452715791815715182291830606560937578229809019,1916587937562055419904715625452750540652413,28558900489821163078004112812982142,696981374021534855929304634939154931466144,28558900489821163078004112812982186,227302996751809671010336684,3397021115976288838954561257391,133899181394575217208378531422888168472716719639758294387248384762058925031348,10385851615283155139361445472124856,3783299521305050677263940304825,85080734143412216745436443131925774267,295012730825764712262680509,1897363773656328751365454030937405756205213873119633344707430654680734753402437587,253228318989209752806616308317693296601,215211524946524076824805339,309520136601788924071296988,2265004514635143648297930482963120938237921,2436553755900015486608018259938,122302606976210525231227183333777129445,215211524946524076824608743,227304324917462142935252969,309521022045592425207644138,696978714916476474264982386881187235282923,93547078084425386124579238983620977641053162782703,3496068412215102958068530692081,85080896402660028639841881043818790900,3525789856442185996880531570678,1366659066207492733503746379583384257019896,114633654265,102822035451,297427631382437072156180477,1214212565989171578701367990889923564486655]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1101509207135133544822555360582417600637936603865900226512734882812655321200503886105868212145034537137297865834010137140058560034369318759336175043900769564714111205895334759109447719595305984007169151368450438029607068998353956796460068666075607700932350047724405372515433241456223856898952109944236295072208274063270440939911376517534483635025965756545928530712901872074004500855387496116418792650967749210748766799384498187509889577590897725305703290125836433324432621298551762912871113426268026014911203190125138505516286519686985616082991324531863197957887200946578241737951020140787260452624718956172143382143157832080192393497078062603104509776374197278309695944278044724453015979070319234735374244050378516304113835423145097442769638687105488828447105412529825657690274203369446244046788701206439944953251889501252281800812214300911404492055754769626959934873295432099049172028114636351629759652423760971244122836845785025093635314551708426731841861085315629805582189033290743800686057656857140958390514380854300896798501574352506909842612332451888214177703322225336539628448038149472657065067946022572324823476146848414678929281725949618444810246355340135027061787278342096076784562983762027744841784823981338885203628696461861945236930008118496862073670216552902483558836871430528634784219308953552765429308874213687885326801074235334555946361375659376096887807612857404652564130054555808817308380353959968729241937130666971671659022827931122717793670343595249820668111441492299585201544175105319523409025201310299041838635780745383042567319263979516511982345188538708757305627119826366375105950088510179155620407990964273048462554567159717119924398528388739831066307225687361899902333588054931147499082436398090982310959411382286865502539833415663926793464677026880561772254426534938282763222095271281131115670486169067404680409524298374118154153825239018555505306520101425816373673848913005188614342614960285393941712489082755622280707887402865328445150810733491032240306155205385735812900734923393731037084264578350280353858599025300340844500136803282046375810378419817918473094086076813031225384020429659296763187367922404084756915810093895171912359544086260650914105287981829202010290433080002155180643916780059059181485412157660063477382504838992018065627009797664566582742384507377945938222846933520008203856330958440701971146265116198683992716357151674671001722935942189717927645495480389485065808698759638903559138255081874446327490560265259638773293750472895268513798023684161346190788548747399033664487725597275414236216678865196178307468762140096888336089684780710923169247673511848490060693068824339978691020360996573083423223395087384749151668405213196680395734865929763116763733875026573099099721300652408272131741456564596635277030151201938577539379710968907332419226811616069914080306422394532270666079412049148616236954777966554151882911034990730300157886398597324671195227009966326916381091818077879596193421847459929830803260116850383783400302956974887327240564670621912792315750557282270723002320494006455758305814738659540308512223917788066769713884300785785357398965128125578050415081542784070235972340642407568920816793556504921506184088449267422370929612494219117565)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [85080409446566175342656931329540636672,696978713942881193163225410263440180166658,2476175091301586310109243392003,166173459780890634394043350048433979398,3733781915305984538622388879368,278081128271184132114956298,1290435816017202520108163290028941621215246,48258592220999225589776,1049896477030808308177187356689,2535528505667036210634339336210,20365975771641299059039754670260245,3496097432190896545068362776601,250273620558495683493511195,309521906696472113339318300,302263924560206647998693406,19482031767178800021540,1624356273226471383263620120614,297428516934219192882282535,696982703574217583364495454007518393516072,2297853678904484611162687848491,7160202336488017425745715769011747308003226323665364860983,2047282288028364849369097157541398073589820,28558900489821163023960917284536381,261155132914114527249055807,297427630913871382464184385,1862074615857860480610784919618,27155877354625513439302,33913100087572523981766689873870920,85080733846266708632088552369308713041,1862084287411306759111644627027,282921554708838226303336534,1181540140797964283257385003646131569836125,80427056746302973590760540080161865828,27747218061667197403239,30506011840789780536712614140756075,18012364437589522808855196717826157,658863765047480833564429114803056401858671,309521907597321788165472369,1677034467512700373543152785162905922912372,2436547709794907636436384301173,27586226269962689858565979925823609,29075095441968912056442,170160007675944926353579140730567704706,1007320886820101428010386696309327729016966,302267613945190943207276679,309521317193286483294437531,8251972704830270848738650541472343243308712106,5689174235052806355339772103938527711880669031341453263022,421298182894708402114291888978387494754413793352930711335214661808,421299389471537191758207921534716280451048585208277082388753170609,34643504541972847946087474830393522,275159607076763946997125635692680593590,696981374021465531286661895748396828639416,341072159919317604138189873556738921939812574484189008824003764047403125620949,20771663541514236550072381660643543,20771663597138697861373962836721883,34536322565486463107293,170161468227340440968850270882579366111,20771663597139435731136911218786528,3644784427818549212905823813857,170159196122080137613480484889288032484,3763492480676610742041685410021,1862147413749195516107245573081217633108201,103975590020780489202352365,11151712076953426178616785884384918095436234993,23192892666019692592491438561168040736940641621091983913400772321557648671425163575548,11419310161540560920952526444180803385414959358,2535598632220308038011507196159,696978715322273232442685178436080498786561,3387157494051966757516339888386,1181544793663738137769156596524914416599305,680631866995914133150873128832839021379862,696981374102783361977486432549151962480919,30830530399284500837764638854005016,268409573888082134455533849,36454765969963087642907,170160332115212391907878313500628926757,28964152526570973050110250131800358,85080896392775853499801840360631091498,2179035620733156281831045218604,25475964284228668315058910382178605,24989077542822864854470064651551023,29074789135630457389360,30507051718885703751330304679919924,17850105160760309445463618707538230,1393962748367875472442148667154574142259515,866419994673468,309521317301526822622413117,82956435775,79291638120817755065834043360287882895715547529544,309521317193427235816751433,298631539093010370434974026,170161224363048968507995225404590801227,34388009956583444463949,9946818448224076266951494919852163209087467858,85080734133479679407415410038395650387,28558900518836120690575755425923414,20771544740387521481586836091715928,1197937505223938105140222443771181164577120,28558900489821162807697973338227041,261155132914114519732601187,2139382847946568092348486041958,17526081796417994928203347501465961,2535596210234580506016970195306,5709671412660775642841675329738924394325786987,20771604173594680392864454817104240,2535586541190810320817108828529,10385851615283154761030480879698290,2535569614457565370476894110067,658570182937877378986816580942228696264553105737728376,455783925712684010339975545,1584742191379025358923307434363,20771524916418241695876078283932030,156864157677276160919544403385244991874,1393934830117289168279579051821067371823494,285335421148453955318235528,1938453072505124126963317885601132298518921,3783443383625230885503444664715,3783414369405650210799482782092,5136274677605137142605045608246739308577687568626593158613476948722092,19960030355466986186761991059456433,2535523668635592042461983687090,76536456906851589942263592389483601785915447481822236602089920,1871978128940227150820040262092,2476177510334591968354629730765,2535598623364970281461831844302,30992789678530975202189394372968911,680645826161727565198400144518654738710994,170159196122078928687156436324649288151,4103816282623949280801146951076617601673478618,170159196300359219305725800727160963550,8544942326664439542382200131965310004900473203762088963752056953861316554395939515256145642537471]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 113243100896671759288959596610167589692862930232803035262336386981548632833751787520696938302320222706277911944932571878759665812914715160968737948503832780449660497111333162284294706297144110374736474666024765733644055015973976807939288556534072820354939076617448446993618843937432265049840441145881743693833783003671871845151886040177480631278450213444005670328979113575764560384675008953541330954944810757072006268966997579315439615787555756720479630599279088372329653593113470715307567195179101773038891821514145678763445077176235293773230875006755811645391947204866539530894606903453596012307123178339385745147041815687147630292221366026576294613473095657188161142277531578541876044090196731213974373288771747562300701161642724033269191592215433655162364642195241143412482112163389362945505828262104000579792506390208502754919691314814665020961677224260561602820398248820935169388804863826240928589201901291542466665783152753024025420075010360283877272158808708358986087125314410447626513350857705406701165851571637374206657892619847536110755052980710602740459946266652231127203116909076821195106086439968009910636269835701359999321775422284033322688621728031570705867215148349691526260075271451156081108813579861444076354013501573691469444416729211926464446752958338818654748375846200598236770955972179798104750265004434043313714837022049878936327938463145287488016257782348995604671945289844717686685497602617982193737836456631880508647634816464008561259095136520036125395838656973588118891328548700166482351447514972468234449013674161315337876964124922874333099564228571025322820207260091245425545323890298504275011077336408863315063245994618419932507073411388106959159023406996528735299238710470255102694148360056909485718543723917154056100846138787473759087406131163210864886589658806847601431484069714090589843863213977057214672300695257569875811551576476015375860915576736704712149719536701496537417816766764981555419979357857279467866769640940961626985215064300065618758057289926004481581011918471085743726580470051316054926991440797843954673297673121641871172362170399548328249222994278555680910683200106801498271487795068451625901360757426229627903735722654053768746739224900618546423690558293793533069883151978443902757404032606377886723176054991761315816513433193482783615565839018935200759495774318917470950718202812940330621045881063799847212120485421741715683304840473132730263235589322997839866852212491338233539760553018493962302608857802082598828620347630174063595566418233519359721399702578691594049161453876228674385615856292618534088335185047955700799876158506776877699648111341913251105230682804406702048574564066828095417522257861112218573934965702170930397361074583739476988651586359829550444290371263374012215261620427127756228904016282943983347461008890948843758476924735136819175738167609677369593642457869906516656494249394486209486729926887686051643807913061052363253451037989116960503299441992550285354773544386801849095772476291417223324505917891309352273758846791040655960167943771174944415650597385634472571021979384137936536926146698933556192765141595701947377657903150221282089370987965162814815468993061522578144780778177764808682503301836494379882831890469627715161665848981277833420228441305189579509203422828455379718854689634)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [37782931523471180513821,208704292347160042721549028824926044702,69792323650982480267140126903090026396181043397164,1339510256959229231974047556741453926679086,680641836205882530900251905568898797683247,28188894899585663484477,4238861455466976809226530996799,253228318989209752806562236530835997381,1072658424582349537143467203701044407616249,170159196122080137612975870623984698108,2925364863080555672383310816969030203579436155642920264452814034846682,696981374021416008849682349984063517508572,33588908360961111118630487132095454,28558900489821163078034899139019743,2925364863080555645436508914057302434500444951165888241861838508540902,850137241872465030901644004835648405124406492459844588,1897358341705789629961841804664490384482941982236292931957661670378983856800154623]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 366112673780645970626480996035176099779031005743410061388670082203216939398007140865527876583382995388739566175867773201963011171688641550174167384986102130258511967644711722006736762002108046510475192663319674724552370230512681381416219738654685903135834995765888431618280054092448124486718817735732834639083025412000286588982870733199904918207008395288607962478274940550683538550254781505253900692521532549768601360029602059831740235914356117119085608582173009083384317173461792974172823587635645688961239741834895201657640220796365653334851363823831169713624816175771010211957743987510148655265392275678870457871116168246847816203703605765356788954612220989446975332691324249971671915509742823367938285845172107778046113898616407169952542995193043818645223309274486952162987953053906688655284047175742224668344973100785104714888008198172676134526115844989306169012682270642804415083265628588387368171541049723467080827926261551443848581473312616091185977173957270997237653578786696772738730336185876775294301612496745943644886166205163502121871232709784067405868129764594700049542508370475126128246498134709244197935162028432728460272441055180206372045626881519721761738887959964097148447295361900467457287139842069257228470994397717510880015092298413033645025298643749671987473850477550646283795512033079713468839205581357730268132586090752657791268738129687935128523526601450758656039012337093046188853742526870884316091265727532948418543254018531679244405306344199609427491484844948071982620481535800389150315515725829557530834234224827697453364811063247504417114421871000734983027468264960824014890301503496813089973767002034804637594849885885930709215949694609094768969618105421814754553827491792015462895823706445968364475981676621227459709849423231221594895544420036938308631458069095998207298733934709930159628405297242363616426194583411023990449427521343005910761185921331058594436817572007189518597121155542858506367473571272007426257906311838239343498881432847023464363360104734107096384928168308148873386876984015017549965758932851666316098291482926276486701561289028945854173559474731018762866130739113783644009237025768655061885278875703621815188926499089118537018463170001042779263519265440636691684185653683026817609112812403898936708924372397015396740948924120078795614519990850186091707050977782535091556904796669944648401365846274156277684097413068012773089485723195554095971383329047757916550651130419509139887501102139143920086496570682461309659037212177657014111663803263706749864865976625791349808043387870572846867723114555294688730032334816224769641648032886053001553538785310447793071757046361507954880588110668264410306866739652166552960290330836002028635818068837589883615090931676650359484994019659015061162820706915508373317058958591046641614366108174412136180071163659900117851018834082301543270501636189302163042752)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [90233571833955114300011556284185859448270401979146548802588342927823212750983805520334649457537074196,304444057178484550617939493418567649311781427811127112612664919078,138850863026542562101581905408621912157401950110764,138857374735248181462088999133360834176941590234171,940938405446855746217008317545,83565927869654366254693435583032465133173774312646450940265597,14005869892950492145409637864891792574919918722,9318309271187322912280992314935447186106627967279101297799,5709671416650406979207696902906889940396295337,46773628239739663095285784517334235913360098346161,669752800788960767915570952884723338593458,1916577303737940581727798485243998382081254,43591333375581437000531031924173559865003936288386586889307374,195413286995738877478361558439326759590582689029233854099970975491982484718853,3289468959340110905593513518484594593426679812492670886253837160957197,265995558306801545015477551,19797810808779007889715178863641907,1725642299074598121766554819584776119366598229568648347250335018272088,2074446389159606294991357841660612915414361,1725642299074598208568790903985191871377514875639553264388671185241449,19797771156016109621097509833819501,19797929651026764449570996613694833,137396409470041825716845828321281601306563267216758,696981374021534855929305049270319038743929,14136461714019108009677033354508035404578537879756667436774804853293991338,1725642299074598193603014137716745988971782188624815143111921945167279,2139398573428091102713608947121,1725642299074598148705683838911408341754584127580600779281674224944590,8519570758174624949200634784887000431807841744,2139382853850444941256790132179,115805894361244535225877489044887708874907176542644787961249687782153632761343]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1539023689853039664941563829584884037730676618646036945014019407299609851510318887912715506024267672450254839715346576485655041476143536868923911375454853809081230529230214299850567989995122916449193334448318916276792386985778600253573150997234474593780001498194467251281030414987569832411375126648025710745643710499203980702936672997632272041263249054886683548231936865278357971584356204970137748947689936581550778335392465987540019617554395344048840250433091928008326969254349664143233157146578836623746700209685832349114193543070339072244366964662127496587631520455349791497248374341760538534024573110388646521438033017357254638454832121449463144391703970494769494354593446282907106762794194018895391412928127563690758972735027945478932475786775200441142353365597605287986386245340967667129231987190899511510997211668180042752115391705387152183554434677222730011162256232119184033963725055678235974379024107666839050941586332228460027020905634640357108315646568000547995486060854618735025850971723047273038281078232463257489188443979710968863713907085894036075111239893237264721216486164108025061714867548350088902883882114065786142612205561877908933880656634102961449670222990162038557899787900069868507590744903364401252973093807346746669251839173332964292054407881707679308923576207891488851362527630126510215465268001792124335776736723176065117417662160787152523227722648169161953533597511709360153900013982503267983668709766200690961383017103127150227652050296851167322381008170742195110789883455592289894269464040350860231480111923508830032313532518205958874223789079519025477485080604117116142721694885857455631924955450002140589186481589463918458728054397538862504080273792645731205863333609899685522587714082352820476303284339428811854981667491557432142484185794349250153935373862249865484474495466501223624528006288944048614416975274248813460341731508073569170767609096627081438836019854214597421945423290319424018213042075235692492759813451628474084799991606958361271020328110580895243805158637979543722860846085747465803195883118800810375975585048761287989394881749269358894090841372332570440181038223149303730644946317729722363043195856545869861569813545737057376750991711436696831042822242672714864591244790604713672423683732168292398480482860179686637209362561512783316452641813821315276196840109190917119568607965525180713174017104962073058557959083204231261285119673125516611432363584798015447625199219440425678118142339103996149466694437940916776203877213222613014451840646624573003112054087727813997241742312836329974746985308421966291972795565066578113969199682015480829133371472191657824709737564329904086898037539573995019972973094566337177566854383133084205192616958429778455280371342488615308386723937720936007355670026895242247811794725205783186376509797057172062404223962123304385815068696404671130997948388418063456465910)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [210649694711254653535956398875094741133617947945391643949577684501,696981374021416008845697781199944704378393,19797771156017880778713777266509453,2816286168273183047788384110315594000271510081536894822488405495309950128486762157,2139382852374705366970240091950,1053669613641259913170790741251963410240296709643847474,4536569970525570968063442481139763944534112797758190929742,210649694711185810962831564024035674763257680150033770903073343321,261155132445660990427252572,295005056259517751550953355,5296855388284177784091175670857165011249405945312971605920,2139339329125873209517441566625,261158970233154638063093667,2480525743072570079845037105360410998941992455986306568841283544434654,11232003215066603519978849317850845749566147909982646304002692262489948342228751894527]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 28345038517449022226556075662603369313010035140257466894356985049201408339726376686238443921096376669631007005631541588455526910487213300856733401606666278310333826325115079397354858297685125560188216269977357780322929312739596562159147515730751750289051790580490138774965422678787208588846214090490744204137794564991341541052726904619606185946673915042625760245380271078239134547552825028116752887398495611146111178810181357010268472489321264706101546712251463507963447213369992715871178777655164497796309275275564173296155897956965068383596365716873264602328264711780980578384095012118494216963352324935589658945158324756143382321212659982933265792999842141405881242150026672684850978778265571505385112027203648144591786699435639070194606777629381021139680754457277291009879161099689313400659577019821426864156368681804077961951788228764248747240047565630891370335584409302868335641665285141199336888510722832891563205477532172304191884174938018593993275023219437513517411855434238877610493897389223383262583466562733041651467725513493063805277604557455110667168558299085307825938680423678658634570909538597533713798534940787396942699241123656749731238391284946182904901591404061696521687549724941759912803479910493882162382860768293041051719360335158521726864610321424933252955392631164132633188135819760674988363464578977568192900881581365506844796100440117318478469053462392713372127057439436183091142488427934183797943292745419224465767146315702960199352357208150485712434279973848392195917654269168868197909381663349925143006367436867124385571365982919832856807853200243181144531957678700790866224537890174591277055560033366547917200787041862731646811377325374209954220425048898360234257022177996469189270174106523019153305310806417093532385531253844662936113103080175220890142525566428299325710876864031145480187987254651286848953130397774877897031911325796800678344327959473571609403481509775674802566807800693690698012192846805880667517141678377462329114844314888605278373588774559528508584057928736434042453176779322544613437189493569190127943395667031249831134873270313338350509795002588654553785680062027341032464819640880566916912313828374846248288307708534557306237092080667355283143489721236142043622733738157781417172621090601442007153010370674700332240169264314357941881367013977529466996967240228334991788622998005124128046066170922459494717311401335335689096044792768750410096283536526081999209672693757677626084753245714041956433575273382170689490808048262550570363794251658203058461378280794776593282799927936949252329547219489523698477106579391025916099330147421586168053093274478370875149477686889217519349646196234406954169203542497453715421100910102965997561761967879503907422395134053287846430785495729454944044679090782215580477878045310505328723234985641)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [25714074061420760721900907884742832858564412621777554219878503,2535567196014909728527961311437,20771366353693719840076122569885913,25714073977612410830797610943270729811281879142627758475462955,5661799449795462798320368228529099846862939110311953429036944264153410,309521021757291680311757123,309521021180690184077527364,196317912746810491838363356132457754195928065449424021863374204133397714323795,1808404685000984566059733700230547033662401731814675109604234744583940505547983190,42388365009856058952984241292279078079973869373783,5174360963117194696409209141979780315047676249,20320466887245471922297674503781229813659038058096833114049634612369836427,127327862899640301169650377576527822761655198877678841977795712208642939271438819372976540,20771326816993160454655685795006893,15542714821254585550637566726140145826948279240852405988097011562882052960437951416783,1897304055328928900224312246347978445156128463464301043765029563401960197233986047]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 32306814801877520336697059752856014558030086361166164109049264306229668435406763457118747423696363408838332843358509044226757584564914518210055322128928467477277102917723275543323238303650078740083973844226932565985325996450263725709145591248237144234063840688470943102814648509953544453934935734285898885596471479918170074230473148585816063589748068661635719089601934188303006669979647406425176979773160555053158001291293315731717742984729094136815926320102438310913536265364240871150947571138672643475911621850971673855714980408431825890257123002928544112870264686540046272215578230732794859177631584125509894061184120522606420698551710742714956005281211090585652245122467620056879482073820188061346569968987959130020808127047311684363393426659519772203336397070325304994320254474741104097239113766638178367067364557525437772620409386391133286933358695444354043768653092163618921540914496087046985864942680330326332659549326180613319029469260085346574273517417554295338224240743221159835872028689199801623576864305050594964428197137512999549354157046095721913289764130347402090637379854654148209823859089697419816106495367295442344205305371489715179371887627589981961749843834160945778315520714268841896824521914309060948046033759574138488622491912834230715221447906778692571707106066890101260807587651316494432011033067542317019067487165940526342807481166640615597987801627958975412571210955213316802295443209609496929180433309909800898150352802188812431190515791019076166478993369087832002304913533347900296391084769005091536526053163547612401037351267207973034541887209775674932299473151452226945528058800917180423131604556733575369020579994453871840731918480265351733950674240120654675928545885536991458525419345736200828297314596245290930019272771204123256372446693339414523577438191555742047523483121217064362416808392095814691000500788553189490627918900322444971403933118956149189081599678776176358968312192808370012635046144834504890180857633175177265505092436419300020960971827361270145200709554183974396547303032620378183882839788768454415679076946255978497642978690734234955468679528273595841476598118741401470452259108867839215671525220595211813257156441278763055094657660510294541541873092616435606047298704512279486293545462875346936570316958384044089382088628482315127822416037993046105409831899872861498125534725893397091661236033748197470873887308064691650955221878264411873084769142947083591245422619822114037741605649551042485301265253985851748108469115617115097666772407489975231979301641595346406347995708580542148090620429224694786580374033182708250328784732264372226617025149772806157422531146069861693917859164638046725814434489418260458708730652877463589000605023263879099370736496516392986928338480572992982087774443273563343536345511414233377930661285535066757796)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1951196625802976387225718540806,2535523660517745601351355517460,277818063226809448945831058095985019418,83086648552810605845092713786143033971,25714073986591876890558678472714169423490722015393808019507932,36962713943013469987307263807331964413023148135617414571248354,696981373372428423970251398235828385762021,467349008353113326146757645041478803228262196814162159618197179110,4745306079366098334934340360216014324959274974546436310322500271360851,70710570802779470904683174745814589644014770289551534071761755,210649693803921511641206033246330383845397964286107319394032307087,696982703573979869861404734593938008066962,357100203012652385160279827023299999992228338193011159956491488178,2480525743071662782621006594039049693821321663505227976440763317111769,2535598632220019807642335726554,220752524269650804588852928281418463496582154381219987848736497053763430403063,127325980524121352063016839399039997571954337615402899024747821792969403480474564321233919]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1175956296847360417200285658055372286402620940124923736031300869756250224216476965686332531017471075978506337450521309663239072824965681851071138525572573755096027297023135994136742088909646558115789229553252403658778565521709730604607761244581534500427453673417506956850161634931807647147221641664121020585455190592704396498065418869409631794519696997258105799296646753366775037523203497249108713011475451549775749398769270220374235760992395168818037365467361616294769576094387130459088107395057524296996897002081253842323395312267996123458914780910763047049318716579115064613409127257471164384724976158715882352465817513097048679763730924759231844435504260573678122477091288968454550733228164887407018770599247190912210610915520224695936550208274400588276925530535355567758671267470072353710068219597865828555081438840621474850935141640231495244299725586190323576143535973780344388803926208927090195023888846745769036177411184619595398842292923683884429471604501185503291889420047687654076554397530977067064897029517433634018195076860638548479712825527327868438317451876354428557389295270754616266687629383335647336253825676887081020622816184062030736690003713963858620495550676355676151103113715370331099138092508087309352271065120147758712804434054395871244934540284944859185025470017447065807004365671774145104483369428795269627369612811562191737290826598754262190944340991356654242419051992582991816502138988834207723015725244076562668551591281549414996723685997294806945212890199094509232022021047642872809399470715297176614695730657458261711231189572514394927059587073538623496932782451801184282300994180829890131443000522769866607366035547683921358795477762491705531692106116078718862701538027074057031361858053425763867245187086411367615661432519102102611188379201582222974299461942059345016022000983419731455330020584393589732623493009838283699457422468064653342606174453393737787850519307438248650982243423434418336863168265978559029807738318790955523593036453417200872280735376407258112721251997863205216027749139708494691599328320986577454218250435063714262444717851574407398064811021339124403460460173987272876696291655462692599331403949878365237616623741591121455151949595182605884244455763041256786972225374032841396159677568161177345888361179490193896100480025631423943473764057432855470158325306548022221544926633226301582518572787601178630727544006408987723497128566806584937677337451429308719440326908115476667476633021712337948737198529352735156282305175888832487954243414642364116143129035199935098768035998130965592781697504152016820672628343688554448139360544393513328460158197012658985657520229908042133645376970172341456596716874926610817260592147717894365648076483233497667230782520523226676024116771433281942036108535628909009761793123954782369745792401605525125684365274706512)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [261145687928841642823142433,309521316328595364503637124,3763492480676610742041685412997,469073844055673703655165239,8631661474948665881919332286806226122509584748166645566804,3138925035499288909472313866120582661768917752133060021651,34977260815278487686549,658573469889313682806670181192347412894697571190885800,2535567191292615268062612573613,9679220394874853754292838518669411318502313401,3549230175824268730,2179028370720229602599917735360,183033650995297454275202366713296199698436487284432356637832351993986592711130864838659531,12982128803609296297551719360384462,49017397430244399458362390012383888445695937871324066058227164,1630548940558164049837476998239655059864613408220343134462084369435965096617987571,27610301862150828084115177917416206525884315883622766378930600979818630655]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 990110782635726797892341961632639820420091143578644025641140774171481582632209160178302550426801109669413371950622512257927505615995331916513109975302699052047481728737855405807758591236862991032840878924192800367507518861745203652358034245997008508212951820998892394958757671766172547855071676532203256396245551806998607859635471661593142662176969452551912345020080010864793200895594635060633050150547039264298468023428781051325969571086511661492180045787798962377565318919193553532782450624241123337077804664549967427091660309462978386074739888843283876024683140220650773299109032402981334064169360098674005815163039175737727979237996013007959015963244375894739763937883913574336851675559540237271269286497376135300005979689246753704545750435026145655185788304796971088305447741210617226468474850454067414155602355020357085095196057178749629052185019943449820324084541008261376592294733692515218502016640273262678732580804225540292049859433797415479026074096297710531757517459823383974901813662511861955592557830775779647671530930967542498183037284323304501836312052596174483088554749036899733165389981210966749746176714294871754917552725960851027218869350166613176837569939986351828712816313748176188470972308564237925517812110406176021163105601623414995615901989774857659527880115217129469258871533925696811059679016769689612153370811367437825265905621033791139465614323607050039201666766593233201719653958298695742740042828248251842112772905313194743978325104936142322642755086065727945699714149262374669865202948769706565018253780939365766161546746346844614618050317278006018470368638398734864829657474527660135938160736139950626585879911192443975985538690637261248074281280783145154115921630758161509647151219439858182360453295005080266591703184782182664292424670931457163858362288537427342668773771588861434478660580885493061059933963641452545746885767361654784971874725947340730084443252731547318941435944825501275394932319065860259795564861108591431291062629848265823638508845402635503487775667208207559713735607057322319301758582385690361368626236822781976365395903036875853632488977342748679601294031920706090944098974380368398189626105251969453893703843021079163768227300502013210545813591816631371171372383344917421379226931761254312403226564216816390665271245625218270716730999949461731742682876127245687108915416945852968684780443121543223646186630217047419911632789059896328990817447787227127312860314122003411348774558734656139055278521001571391994395822729958405927724701737942548997275068936592484990594818448432289238158427362083509613833163508130631493653176977542108943595325898158266927652110573305760883737661895850053237975838375663685846666803220471840560579220577480286956105603937972503241620074003874944993009955599698748251063350611595956824885766213800832081247179841646681482991392)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2178996933336257329013024509500,10151909010954544653615274533096889232087169127141971250765,70711110351969757193464474875387720846989822945612118304247491,170161468227340441263691931287271001797,144231623334843022827551643220410388220,2535528505667036179848013303549,23965343841799105663760902994301427071780289077635838198435864811137290003,196324096752026508552404378057358089799511591954394736866103618692964894003014,550786627831498386305336411756399472129993444193750882,1254924580598491636983786674826908297325485457481689957450333900926817089227652120416423923603,5174322843515676861567346148466867138154090390,2535603466890064579184571404186,69792323498517370451021814860710646759127622504358,1546368697395332417187813665117891214331816,3981925754140611843256457142021204181908816209040263315605530876570537601192933979410744673166298783265738686,50311039157474365392931470009025433200133098351065680698586010164161495781808666481141603210969370623]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 28883323756886028529656679899558303102617604764944980492660287861556197850789109287743530346014715596195501509595515035935599768773968095188650973055497941877758287131530743006630804974609674658655870045223914769970462886064190282477464198400880444991794246514636575256060812314143508399015503253430562041055612893350449445888633887358584407486859973494923118144618313396679205474312542299137288475088228098608786301295532137407547660377548802115502519623578057701670931562241347130680869880439320633888335758976513027784204310932252842488950951878478154308978927185754090795618477460453256000792620568545770284732957497145675333656681560050587240721250418489767341211530313878474559072955527749663392393382782145828922344919111838721251078363534928206649991958709135733640902271932293968853959073560736712862010093495317901943019943451050930858685723093802446709029782272394968640826553937542415836599797527987742363429496500291557216285547966091111828528493551961092042828746715762713460811338081170926407629703995548903053694645691185583207623256183418562310423371353244762820540240061063161809149102881667792039174468058421053259349006070360123433339898417080922528870840181920789557402167760649059630365919073363513623120947087124880780516124198981802656775941949566835117675033139520945601012297958870326587675834549751963420701887055702256468756402631557433070068270330035277429973822332131255335647180742137134561767441645369049707586336971958261630733335713685923762581864150941001915058248879254829956729445596708174837456781735867984098989406978127019988364261848683943076598845968631868887091444477837651354708939631112153156851300235826416827676363515360997874862156036560649592572543587788303947914522445756829873150260486491446608168801419623875742203138662220019744456746861283363183771786007857880316781867853034632028223741508204411591358357934952627629897754770734896118624772012734077184715578088894285285406649337237217462531971076866909187640348014246491234122196767283427377703186664428864445899963700341542625266334157959051791012271389787206293444209640983922996592841549879569721273754247358374746344283784912395063526337525749561363094776109474581363211779998800447612811085374218530263720639277458542708776223989062085752326349288685744421888001948550608425974695953953697680355822707103641020325921512541413998913268616636843942548235257658672658369000845012200727004714414563537609866804110215835912857970023737588656058286332134181132879709326480655838259204565493524534163009712124842256717964493564341120167836107311437981656121410287630661036274722013251951963838980884338068201078498118632187452420350315835794586055250618771898694772385258279579253655756708184722263378479506731081678300338239100345241155271394289084510395016200165458883501294364518139412789016378)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [15497563588263930024928101527310388,117877021572578181025999169875580870239147852714107813942799938468290723761282794492678205,166172729059495779901203433767468191812,231608474333928836350131051585692868562408627619011540027465086708086995570876,6277835138839203726278978996409780940882912530005119094976,127328105318217696739396624351232824512846963746038146316679163265876067036783454521282756,652577296544666476773467933829741529648101934502564039,691494980519578966802372186125661133754573,5174322840856977451371709639765039052998987984,1248234944433847843519226348236185547711002528199627003,85080409585220295445897991634620666133,2925457011938367357667816000108112960020608436680103751111539620729209,1363683448863316865251285668318078126084024797795642777819236791659899481185735051,15542714821254806096468112311056059075643619750822089486893873237772494713911415034325,107930313595734981271507287349801304985179136905552923637624575146399356583188549928899071]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 41644365841155424896279279145751363365475595846716310469100047206600628743572280695087753126634685392611106290855814645088259400639581087607535507063572067133221655817956740559898081864799977659070391516445179756065727666749844400596505819642111367140241641261871075396890566258604876604203239079241494413429101812725884124832551539204252132662926046690177632117777588645409077083327825109167530798892035030523094867783218802602630868157896444292443961991273294725422152024008370225575882302525173518221422756198978925921188196856353900616911903376350250279289206850642290642601772799506422898150999574620362432948121573138696519863842206125093329694541025224426262353476931034649083962285457910323073196136061644101779851735825921423129709214386380718133790577613704333491312242454586526526526523421344086579830853072967013992933673202354104280531213437743022528104224175217728396478294468825417131353102838053663852109580264401752235029317970166511149158822826484832512115789168840000475967740898893542740206305225407616177631388908836723480336602898910855444796133050920849580553771911771628817137448656699053852865133637658259946211170207836802209396590962084186601133360657385589946151439922353139414563489893966227376701211784329071461110131549193786173518360472807261203138113262111925765104001891956481841361586654545437711485532113516541430900022758437967810954970744612332434363741353736153383691256457031038142722605639128914520130726232629588955160912383978565971894303132045291560327841163786518960539388068078415212340028175221829330231951648604130503188145433909697754893598471031240224043060348528399146068293344356856138354014917053241979777009914068624624438959673998684303820019238725630252564848175863966598090410309885695920029047523863144858751706001305448703620648785809116093923345480214072481908272709919287168625198840096701459052715380070282853780660912484805709033583869326889429986394894891156250648401449313936335023109349849686573561228236225124228781238895696013976482619087926993064462950868732045206926595379839846647987211387146267562120700468996827777131046683467355740480829663879793081075897138562555773596058654593957048535208343729375785261847090711422577450373877048105482901704742224717341919900086619116916760994200237646913000959144800158508737987464848270730092348143216750609746090371390530198743830688642657169932352211229148931095161305927849269701862221709142647096639267260863547702128000612099944509127395268542271565394704867224733498733320918552778424026182715001316831339379525745438186916131171338888982164324825003437437239437501743087393787285125800323585152476064377677846122050044175406806741196685262750690040254214999131167963795011812929919068964613423122914111289958061290814249412921351758793084736166418534139382170041185295082431477707648811616)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2925457011938367390592524885898693901313220348112527617920387948892677,107930313595736789970748431052869337730311186720364453754075635590895448484068470676673041,51428148107908266657115887330741099263267910493723018694283860,6277850114117916709369285306512331933640334888129493652055,2925457011938490100982542227393862098877814256756279214498107013616254,146889105433998333223252986406489182862,23965343841794083491941094402040068111408279524043973267970269334739505863,51428000662048423869508275923213549414223577615193983731258056,2925457011938367426510389124942964019086978796947899108984586125071081,696982703006072400959157512361247574577899,24795396738501280453356,481944785591243121728041039018267126032045492983452509,170156112542091316681658199807118725992,28272478493466087640663488698867477736635912113569904272063919583954097021,4605757377689911298488672196057488962611848387616364888545666857804897156587868013462677163202605875796005801,46773449817455156116816543194929392386851092190125,295012730663685696769381297,383170293290853106454927814451625277517083975541478324,23965397853842102300326361173144751263929263475006963666302115928446096324,401540879542464403159889216803895475908885800129751893145350591437,226183371891001883527958608773680688924962445037747343116768484831756341400548,160448284013666383314093746159306395215165372642585689179960996296202059532496122050348739577614456503985512050229955584990794751]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1495382552217741541755922536780062566864436264205702303016088366275377273507034893145689276528219691337874964278357487800581866541926233865481901711188995674906275092548027411657745190325417130176325656160786524319369880061484620694830739271497652827627036082426737406128275849743902761208667613711911884631171887279995212925162666249386345034945631688571862141687816311034200682143741749598090480307371500497648041341914856656561931922259375643281300922623433081741352591053006948688743481434905483603770309980417392396101375192458222158643139239982141770966513481575533904215733995315664836406443073239570854709119440944663408096960172628995279795786237354716371261118489642301742759171052381105836606813546245497511858093295678534117033720299095617867548613223608302839131852286499332358082893196559162998656623629058793120036582245274793528389978294609578328099392341970292399537307828355158762612810009692331911225373446753351187723905993834148224333558633198625749888536392765977606306375409703892810364416081032614568412944860459812359738926929538713490742191225412376053002164684698453962228290113092784150218635696003373337149864537138213350549656537939042178571772596558120818638365471361970814414928654884693151862312958920709797527663694984575533221843927421214270471852472133430776203965132294520072728965504869175877915007785204295368324752148520188375323609456996171344826563353849572876355188665593980736311625767451104910310945016672729834426536597058011453954820250281932404979501137328422695392133254735309004046616671093902410760614630495314837004476539640390607082941098529132889913099583316185357888707597551893178576272899486399967868777325184809152495993385218818222645342231089340412977048354434937781683274483746063649653542012242079436568941348560327832119589769862104598057637919356634946668889009234875027240226069294978105787473860812101890029547149806087528983003597796125903063415935419621877445118577407122097875660316678295902870067665772238642671903508425945724064997894896469572945911923802994702071816366752318967526027878254203870750881960895729669303296613570605960210807517682002907795874937212752012456563089071191551612765811807080216775967543265354650243989637310700905170150369673508733651346592912776657952018409888822210060339414551130605196273547164971308970437581258988082010088633673004410792480740548265693603295111549355979843942464166643919829831390708835621512299247973311098333693863415171150841551090032166783102783823251599886375760459204421014765913407941619362160017225822010918862099349047487377139058440895060714166003699216373787773907214138593321257049051800339452511492873753992787152879335041387587459665355015169988639432631456658632223163301209263026309541252379725766140553142464937964251416921024616962968277148566116638139544171678962289661724966925822549)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [357111451652632730801841672458676847855544743489764565315528053873,1862084285050087471287615640690,278081128415299336834929789,162183422479377574523268365508885369994,34536232504480978457740,5397422868256819770357688302587926526751823009,10571228424747354662625285058721382733783389348,4103816282623949518489261861678327824063550630,24296304147086253102354258818514267378117508041350422339443410782506505430,138256263751080854946814046342690133209,2925364862276473556247363455864700014932107125912091522539198578316639,20771366446794585816978292242797927,44196117424809316108058162411682325675753464734622476489512336,730409567712768916040561104438254665990005277121861023,5983569058787383071969188845670426263829824788212698633646,85080409535697858171204295729114797488,3195112441031886794154960844714262528024329150486145905328129275909569,196321446481421106021034942383066176194253045435288494425940221279092206884334,32468539656637070857713,170159033842985382125251057384955500025,20771663601974991489778396503758330,231611788668638296144155470363696642295380694585699102666151810577157130606079]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 30665873362755726818810331031464670217426859628138237736775200743185709741162868134935320941465060320220367036775359718044942031202131020352319622741424099041783904747433475596561304931701419596541513339268539887314677251349840116483379285631610372549945619540239933929497465960891037040181789284507644121239932195208917811017460822996565938916348408786290719602765694579981682147078523256040128115359441473413207805114702404786438458604567977367423204735410359604161408226256448384255278570499266536738650130875555240291482154244775141456076072739926785822377069036080744679295227929188832757764074223587122893686778767360863078658191784562251873584949709523179731205912818526457773256765866957865713947477848111085454642147822808632175792719999291086087334133985239930495135281798149173664365824892406828122214091591499736780697664154590426361356854697766321269583391188037765316496232270218636272009598598791925460029145233069823658816643353122492154567404036436456431840822261386415507379770454708347954420272344184815652321783415777913653698629710039241208337598622875588517868731554947847705864115938038627625928166299040569477921060460518582867705708745229734177696371088164617498408736373638625690589694869363071086161869521720581181030031836798066290470748071187868630108539194473082810174607121393383913753684484156416978733420661730428753361272559718440733943508307245584851341284219453202512706813467529889029665368530580448019976670324921841551673987674915793594319120254137895250587278219195837280216070025479087224133620373253533648869292353307824085063143510984078499131341473271354846810654488620055120044041342702551934370636360062304669610118940638478846425680602363314879638011635642234069364094249644957757280065030673841593448916622418395703348619988395221281171784197496722709528251994031437365064084045442183997302922328746736635161176445386372721003437005624650391076346071337826826699798396192251330318160639252695489797990991738983123726658459421389607744522080199240982501240319577474342420784949041301679418712461812329573746496868205688938870915893705710723606586793418581672063911365985310765112753459109641056840400070506306667394117850466842432833470301752808809269120989838630360536358950883738240650858167192917816847647388281249867196903401537164086392786370863726005353144054837775074797336345139975947876022843946798476346097527038792695982043643764237321573547993173714654273837491142221343032914008293957490632318878986517681097963413239985153496684723103931888677543321017536296048743060016426224757558695964731674202379561153436020209629451608613207186214130743442572844605104737114161211266214339152900033659131447586732491190798932395205691317606610741842708742732228742555597663544342339401277014798746380823698130731684)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [28272923414879403580785625787375730762698808050440509800474171653265085954,309520136421534974927132163,357100202914512806706957822877860646797820438855912156112064239310,85080409535697858466352200908467623632,15254035992299359008612283017778897,302266581756288517379806930,79292173491172949206238295129131173023652789540568,357100202914572670544862940088365790254608550441411856136740951984,249914092160051262300564501499555370929,766339124098629149746686905576521884358236611384334259,2925364863281422859064707752948399225307038752841077522193493889800189,2535603468216824822683088672767]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 24388825401980200112167207257149842866603888727170510964137547300510595057324951674638635380155826948770874857426222749983215601156038919812627384999099980254358078509264982235772453974667362596142738941117730150434187945873644738654226034971046450656931078447196184900532214951623472835108637587936772470860854215120056274702544562190747057342477159479001062628106358111972044080323019474921398395130401393545044051162668133244433056784212879295218061798681643899664912515090097281081787115757811055893193912064957269603418020739645316854423144037838805596849738326660832029255945569502820112960279557506704802946817292589579677695337652793186665864705089538370737982177847174981085190492915941934817828060541978717167845217749777866224814356045180111585544691740615039904340405104771642925876138321312467535250189729751375019441148326499277913975137311727580195607819882075291290578085445209633257254903310822898543760018725266729226844556120378772406935585152417493173242298996295451829519141703484274234267878003976991415935629130163398352863430864292441269844522743466692534152893525027578873161073784520950268776125229866806263691335674337488566105602048883270318175564327950326590960535424767900392239575140340780672770993024856230072603503404601745768094529388416273163193640964942493892709144927916965388207233669284743714109442206402693979117539559995184895650347587245841014321888566829349762053816256649605510518092273040212709224826742925115808533759944103895741236319693314249760553678781252300006473821568810988070968463064865848382691674360005286875162509879022578270659601734991210639799936325427141387661328592184892262297774278598751395845162932044753700553386933017495653073482974395004614544881125583074180268416040683585324038624154462071268804011169705636859525985762992833367418953672612711092437282696239712505104344318929650013210330300387707678586239536178869633551881683171643951499992706559090547049526206654382109893044532318175607296020647061152914184970763799542379700682901003506455488326970004719724711498658993529556006992697894554920661362822392781304029919493900210793744355358646642561228919615172500798166876819602004997762861580016072087979355068091615601684148851267530554109347631579475812170945857780528343898570540370601717009589283095744045078290148610473585427572467019237157103997391093473229372817532227822069730903725716880550128415050185854723215613563959765735056097298113354296282447162784357060776789887814881606814954202576878198724565552232037443622390607702103825091358475886291463202764638379821859018720024166360980644124511830032350860472950813647077880032774182181368277393802280376349375632031665858374370063424157773333919816495482105140246000605712811157263343063815470234657873324190130295038802730401763142957328431220)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [20771604178434959040322799882229815,85080409377230651776776980209253406843,43591333363587989099970437362695570026464734627088989325514921,10385792179650617452506596967995562,261155132878006552507340978,2416720112407803767952223394054,210649895578414404207596680139733366563706316263775102575829211478,210649895578414404207596680137074829422684983472975962412971088266,93547256359714550323128355225456792172783081380253,19797969265108021131307258585831841,646588792515158420909242744852110924803678658984958373,1862084279737208899713297308070,2535528505666423584736448108967,1043086765506825352701886122640792467858263678844030181538698929619686307291999745241634331076,11630806088763834664626310706806414700119730166161459944226387495650589175906021688079861986410476969539222381512749299945010003974707702,231611788668556004643883790591206747441691042440439918346402910695736805317119]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3141928906624478399439100175789475690768580171332807160003518626477986681271326768909156428259363169532309610609450820122203732415220182507306160312045574463902305261090026203488423718433284700079652012705357397290529698486426354270110305632412742451486386865522912276616497775746012287899465348882036839597937759484269575483527382859059448401942293899588116917439873871630922158846522924171406545592085845005414482502705914873856848739680593013910843733731250664710688655933072731607730094352958662937856293992061194442571947890547310755326342207957153411689216837243670652425571286125871368221430943737012426540408247673083365897746890162684524530167293789738620441466173796742670343993970946659309296314051872586316991508736366977000527091130096420221134521505630479625421692391987342252123177073003917305188526386035205698546016681772046601942076534836805931488055343169202382113469555991071671772714292069371961465325292448124699502448758494364087263514904780633359714920589004884636203985703213035237768709288299909269877529480765631487197496525819857161896809841771473211618297273529809736199452122873656007173633565780946611766223596294986422293676729708514260028122898282286783506229308693884726178410532518875188188362453438065364252331903531075990054060967285157403646424745912298919314117595517489735767939944773460344961324795796810881176006519913729553029263400551188325021204025611191980809170754725028742295070476823549164441485191694685097299451366328217782876454681499661907175162190364655411393233671899469970467936830733904896621674420869522858524310075240790567193433736214217714373762813460541786396278683947709186767521941171646250457141726442315015806309992554871757917462400158413683541109396775908386769505727801437285568841289684103276824340069095575526859231749801757092952678676160760590270412008293668666398874868514119967098466950273001935559525815408814574934915828820046066492073324670966396014275874869294392249897755145175431260739529862663677535624960649376293248786973055929313567315693627090560531920827648592351959403730549885288974588424076277244887486698138790830426123680958329237326603348014152321785079795366632874870279361638108670021695305485223246700319650875208883191891146072385076851161469844872628887826147135781350560995848523621206918545529774685376255810420135262139831108594041502973797834094064787083318530832334682244289253328317123995553441919736467024153613551558102398975873635668839212681633351821091420149009587304019634973597075096563338696563623278169267254103250343720522422043143054406997891222838895318750326698566310780923439567401537695097682095820303042933906221148627297559953888611906005784677293139133720858229332001547912496944951448599381573044783441185400844826563750781907165494323397770608997149265657735468378309656038042752832376)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [23854161018453370819657139246981611687520834857233461703691854797703895724,696978715159984231752573828543125293914802,25714098581349414576122641618295267263511350521603509157518014,2139382853850444941243904973505,309521021829408666232445668,170158709324407545182366215014141844199,210648890408459168107630927463826333426290211207510765699569441648,20771534851374907582130056791612294,170160169955086836293912956040779619228,11419310148911515955226479741719239709822770079,210648890629138525992318923067428305335934733648609199294008155078,1808387495346160941564990238779245083064242231393584456938590493961214675225304013,143572607945603528713495913032230296530,173312020319075392510452076292301260058516778873918887952228479921707563719213197300817386281511254483285427455383535222960577535]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 758209940011231536504282527975772710621898325597248375111700666434304066116547640229946186955524886637754745949874738630132809226643085008251485916922626351468271754911224401745787927388038116936927443952693541851880491089501435030884196782483156066706341298253074282698534722197771104885744209651195792693622352637309716124171421305405216298346633954349910477392814782060760987268693156473877296452819413475611297328232718351157021809445689296297550438586378736924631949343326232941145450466317368097255295984397939884346519404916132588925048860121151452620364751876797910731918435076782510108487507327984240732122520501704053506573861889008093679222976859461736033599388340980006087174397865300733698121257726030618671802310060295880691785082771879550414076421638882041992787595344868881038459892822471455773899725971890624607628985364325505962182566532798789331510747395278531746553713138917878260618822335568816630716719309177927545768473956260080152842739637878030656221482974419786555618064887325495765190258002803204200532070599716517414260657834131231984994037817853776214121513908868193094587368988039119314932788244241892248526157272035035224231885099741338971096602647587516153881353872954963353480678751477232280833574131136240857626029822294125735260345177512893439293073658873603741779322583425314870763848386387918329237549180054336109653933601937075744988945728229925512042682735823682136638390180656705406811562641531929688987986138310888866819414580426020381023098880570830269633716249385396742614712976331172873258626325925279406397883062110553041142851933724107959610037569980979602581176416042734274094912270351604276057420299181417332197624920012332851981092461826455229095401565547085840198100292267698906192913252353604605877784465316558324005200382580718113964777142800185829988189261810328157636295853371421807361962316029959412650101164075295090123848072505558134090682731440832415080648247857716656270976618493125785480824914506181676780593394962154296244522334347646063388700460474296577291364585066190158324894157179139384645025757786577555526260329872596481086251435650601216050659159472924703147384242270478904641457727353179640768831464925876470254637126027033726398389499145710311903327870972549402387102272353812615285566963996131300114670155235996400302302359130069795474041680498061355252627855352841347445171833259908821234692671532739762061629499917449341262537825373491215723582182237498178459568004560598390923868218632273827245537445760796042825683984543827680461658753206881657930159403574897592266842797228641900137509516614388773546632782201004692568327727508967388711997269647045180042919086292522779465099801298421574363194908876490585606752474900114634638985513226547089427593655222834947895905451902085017840092771235514210412165)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [25713975811095559329510260257050075545423222626185602557959262,696978715322243508581787191930305257692257,4100168640143597696259904134242,261146277720231247856032867,2535528504486444453575875583088,17526081815759922472238680201911477,25713975870959397234627473420730673354867598925025790092795133,261151591103100416586177796,30108635492477640695079,309521022099644417903320383,366991712130562022427377075989940957680029866998036908246768704837,115805452541638555769316616851682293737385309798277630332296489931541357944148,210648890629207369296283801348121429373356386867780805531087035751,25475964284228668315065503156460904,210648890629210362451637055037297910519893789815405060880935050697,210648891021553166156130632290446598642672164402796318958721326563,362036716586572206535566891906155615528005593409803659924962958833,379282792492595698833602026443519526435401091029558621868708332578974125723397296920297205622519693568123909160984059,421299389275186195102707523872631774167760461300679057360734805503]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 24375975641758430034004025059015537414863895802302833680800447138714621076121772273960601652238566408456764154733284509629569904644173421777483377076640307866995523301986582202537217296142483708474703781598827270744923953159922686152042659699863539042953301279141419043662672414692570578963499585460242707494709481433065123426773081830674915416880930409131928680401502917289047263638767666790462615971433670427245673825593295131526009559516227339994158052456370114921271983483986198196056190578283336065554172739458104005324318561501280825317682718720483142437102719302517025541126421060489664078634526617365951188306882897631178697011427604463905861855996111630305939047890073694395576732533522658633255614065880587285735964047340945676064684989614467469772694279657718365249520342001358730711714287795370983533172116420906536786376917625378824258618843783963797063173407744285581708705363184160870054650990695425404255011914891138704304945856853216006482868897587377279298646732718460753931417442853530874804786600902068050629482534539785999481251248294771876587194741965901694065851910510485546631108771423683811450240121191925333238276844782353179382162514380948305415765089360893564966848840806258360450056030538328188082322943944358827516927373541370517457510524912116255329527610570113901869683037289504303891286145670949455669992402776265906378895861074646379828390165299195299366034107079151643558236799747476904577756979149898684726130038796941998373621306020295966727250393800956480954387768553010040190675868886662803020140947372599507751968713645225153470176007961189132198709273774840785859342758286220491185855975286957405571805108518239331901091157421416293415593074504514929258963545054602798904039419190233650737710932594853915895416041160667339489223965051325002953819734810838241839744468573220487873987345288525648971685617804447371085600297374902095304098125857909133527371501990620124089046495221670771209040433382348190232103700821245218631984350062497133630022967888445487930776178144663627712345159940901252821401762834005465667799627042923932090445755009333178812761203421312738079143515845647644237871962353625865155275549566608714935256176644538727553753561974102080412252640840962850232019335377254414395602983981591172586096254121415188313355704551352413643969752789573757192208952599745956140290297462032550327966575500965639590614120371761307821118435933902259833697955366098291098479382617528294526440958001291755924952642207415622746915409048644027333451370080953835597658025228445148518220224196485456603980424198708428496722481391162361656180790494730461937234627117202385755223279826834620721454879994533888937642626277859152698599712529110600204619070260122198673580146656897917517220448966787731823376793578279015464818718657169353215858372544)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2139382853850480939254598360611,3138913062877875894715607941534433049978420730733667966519,1630548029748488661799890693220085273077421346911164180827184018599374463443557959,92083707464,25713362872743050879084130081919813231194151429376916651925162,210641457756040124197323692229813400237828596791422440266264895177,4326823743913851750138608859152325692061540067,1393962748367845812662584252497439267774183,27720594813064710867752199494360627831794925219818606842177008673604656960,9679220398865458933566659759228213423667961694,24295872722110757635909081835305601997774137151043743210333892103704567750,20771604159077386513540159051194318,15543159560587322901146519598164401357675858128381282437081221729750390465274210312148,2965804780469099977004153667849714645892401034012378416203589944238059,479170747667531012628397372091110835773424,15542981606228077899230021043595059307553541699471898115761803365983599362886039134207]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 27874075866708052225710847364507013034172976034838955718857789606389623922624164662386485161355537653672432161757202393265686097586052517271482419858035823273897397544938660894072578677764531737801782564242250012890025323615194858983458718761389280101198926767026907418912232016682541013807978693289472351876493602866958883990761144369599521328367897567325826125633613252134178991004825999402320197738199514525582231843390843885776452657451661737570556314113549570758463928213894707205944198104280309645520818207135983256810640662658872410279775552986646117053826149161689964346097979073825156413785745536364223860779895959655510600167221130001944903932808862435261820042851459812601508430799446311091042267536409401994726557418888743791096295371770181821527922652625702698119244152977131563548956011056082841067741241232683573449119403175579705632530790023806665052618421976875241438123965950877215273438177471675922815767500760004187877306339858651034741624992502351951102334979117954924764737585600607701139598685268994506483386654013661462575201568948386646362764985237368418747438262623034120366033838892382709632381529116546179826140452602870889441131861342126606715189542664145371732959024874095771331332139182707218954442272140642894837626153322668381655023870211664532074025957062948153722991660564892031090305099682951569162151639030324840961733522197587797612431458970167328610313896966965787991373357025769414927861236616630872832495463843311972630762259292710281106953011196452292346525136612271719129464016548820701549910670952505249558775367794592882484873029059134271767935299861179725471385996004283796294562832250752969094715785909786207460891683791416018971406521480939214407940463392551285139334305949230703802983744990614960409457167968036335986628625210076442766834082927555847652950221376372167735048563676212690453082729550784936910874651867002751064085771834209654011686513035999059702980751866892537680629305259238771925102423093902245894034876728251022264413591934612967236411254468579014032721079493882405980788810520369519119146522640781607028914806721030437604561381036003489297479754526593529687649366595253935656683616171258464761367066788036017105243822348122268475818149480918467220193388984537310254046220945534700768717689512784728041620533411659258841989289400064436572366264631797172688477149621557879005031471433041200414246143212758221604842019701414777525346440214552107154669641297125086716931464537822252210205061089182514957535219561403185124629648432721786771082193517600829955490884681828064396433951204738275795679869683475210100627798171560912075623691849385635410763349839710612982753222757915717033045821147761817127067243274334498787391546652688042010613364359255234715150708758888948782280656592485888565801287419886464133537363639745920343850151544)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3397018697829501700118812450975,94768062641,143572607906006375960495949711672107192,17526022453877025374696974108614843,3138802316129805508216078139112549140916323282789291417967,10884032354509186571883305230816346892091711858,2965951233589264210862193929399430974237833041063086987503751894819226,2925364860468668256455999395879990002511158176741822355393393780482492,2925364860467883612752034425030727064683937107270154014879782900490715,79291816635674355295421831829036709690804839801309,122355844977847306807455688996259476088047875016036729221003873259482213560623300474200575]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 38742831729498477978427479546101576403373023006924834465125535737615217837224687856574491681163360685053737905559351153543318507357361898767674781295659005974092962189782310341594460050366460936557441527398706099718501828728102504589697265578050984064203912790812466009198642106814718160600086479781535785438272117539648872229989309448216087035157589955902668480010063265895915792741057141137595452497510163616679656906814325602255302993897368407079898298127497878181873245389969902876298411993091449957678290770689681554224604772073756266334078907935867310709757387783008997467534750042235093441158983643469268824630982458485836753294187841404381566130054345432886120814577335292472563706534083946189951985699448184751242618754011367627131176101411185689289270069247182099447316429584885944846333017796647606872550883658316412886188362853423811618856036217896128953455950147054203625031916631215022886868945391346390962367481265699419934887162672241409843128166205650309531659884766324842242380088368264889560678834133181060990162725128995483677248709822551665059297959532512162964982486323703411263594073432244036148682638950302480343821216105934362209086529586957185105592268665627394811182817559515881674774645627857473497404184801046545958502463743676843861564394550289261057376126074407131733142213075226916107448244957474493116972483759212016804079596858942555603942150813017955257159786082060149472098902209010103051870028534814670647158554505365659835413622722535680459406504003545732957502836261083157626895267193285976386563913025397445062081684806528217985567529653788512067835947150566012553054316280116628656264810569137407121132965253154034734488506242565757709862670577995177979951814325520876966793984220147807672279074493652898938803225028780120766527358132181618091341623619290889242399701395355165532150809378176720938947556163021119191987824872932066737208130370718035976258670230967843239646094884854378586015010518274327752755082459514588606623875070178477662404824611347138326748243473012242180297930086220204248836178652993144282818456235420865362092909176468832596843147440646103327814341874109584818019522651551663731416871798226986269780231136917400525951011244913029451668317489153337164500132838220813957297809978648927566991256605019881346642961516623387408064888469060288132153713903559298116403071861867296741412956901624083583869568807193084745222541142638036117358634790467695543559538479499784624850318733193237815169045315695622470362852717203048713747560267678488517656506178784136793540991803748834637587694315547527365155774006122752559792858720961026197352720873546233187718639983524164966642684679308916620280642148634533391251199675039582906053676965722647559787150486998664216748539759629825142890553097516444842546692036694665045451795600)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [25713755131737674641514656655078165900900781527752008119247483,1328619892881912108783016750123855933530751,44193934959574524477794963112377627330389913152609567585493642,11171294789566256719345681054597910114258297049853210379933520978304022932808393974463,357100201516870886395631430268925471575605960949276853464885257027,5664868455827717409306514654503225129658278726,34536322565478410052427,20771623931068611458121400266482509,24297072597714722286102852975840367730026725344454755377995516594746713055,10790031326780350932785453662921353139268745951615324319180762526927881192767765083756180548135229447015933421820694360264940987520610503365285536767]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 787642666703531726980373219024641235533238385337597378872220377609268630543962117473595449791892784297506130934254038002285051939640448230516113458296907208841252305341068401619614811829819795850474896511326731823316410336857671608329360426393585886723939797389252566200395630580646802450769435543580640833130904183121659092616184601556145486725297232539180152397316719941763489482448315546363749177588630216299719814495090798742727496727687707028063977604725192585998798543062710643028444018117807430812282430118500445495471127132201432822763678295293096778521685819790618225825603610945573322588095648735098616668907654049421817598664913381602761226516443810046762221629642873205253872949286143492746502800905026409899641128779150141185416262433578373016639997423016502546221868443310864760040698390904410036109457001266384891982649999564970184426211144979022435266893018172285895210902595272181078311803203808970619023235772220613524558021574491065759769991638798619454282978242239719659920018529636440739581917881429603039820827487218343627125800119079618054738519625166714267084497292191091545665444789851825646836163003595103095894013689547468725755521064501250100862501676057007561246045409223196355434886749383880458380130716612518470030963210050672237226326104517138963505065586859620391793738274292954830422443557649925789218482274247031848940045731108047884685601430494673067971096166728756098885115852251977230062347267275215765799441999812803289868429121148532211445611907167537996536690148025399294495997293824946882409770010366058056304143617002525768211512662745413789110559977742845300501106450638332607303600090127679094129993053396066579014878293414111718210551366105694459929226515256123901266778597767586457314991693404541805929953558395711137038878434156735257606162083091351073323565188965302533346308972479856267285019980137770696432749565953813425673747736776833685471689767043211599960432351855231770927219758067402610478456170989622590927527793703363939067812559618477037529692935316218926778725261948349573770852475618215794653051797350165543013527082513706691177040592241426678468090303838836913229623497046267789669603604927199312390852216406934930290681015603536970540094809675983470308339431200461957810632292990211606328739441211990347135912116912624793513929261185519944977347750667265111993269714119501833838322873571499198158375842347991281072648445026940444351596839509234812083484109174100676337215573544942464017552418734483423391616288204918016506022929530456640650178837651402893774411935817027087884724008268781704400394069406331869570829460081649577915424314890890200514099105252364458143876027645599771220410429375574733511879371333543711492785210698186654120800876773300555132366076875268379900139930998470508)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [170161143213603510025399855116448654555,383147272008288621948597956361662560612795950586815898,302267762383839047575397787,696978713618273499355357021874203723982236,85080896432359708217188662077546980768,16771488995222497312867021495400051543255082406,2139341745502133229442694800813,838177044918550883725201525393435269756381395627435442,85080409565402373894641550811883791796,236630168396481928782963299904695985596,4340533261757804347915958766114208175348266256965988410813,4340551220689923870051017652993432593034011789065076499902,4634649662850456196297590332587356230416328956047362778562,4340410536542314397336111366291435323630539708998489630147,4634649684773069970133622750115349185034186679425538876871,4340410519004205535492787378846031224759138228725942216136,4634649662850456196298919885101694804715959546263663699401,362053187873165369070468149680740539505120297422819621760445867466,401550519797607965076196905423240676836134572129958864520349115851,32469494366986883982796,362038524563511505784203829276647926396372282320501353775823742413,14758908595999746713043,36012007788691680159188,17710892081741086614997,295006827147074182463677910,3723878399419478584238955849175,411052636684676875802011096,2561484574323299119990627256650539704207262436078783590553832458184157,411052636774753270959334878,3451235228192005753576025624616749452774831839988642729452963046516194,265981981647278481251657192,297431761831604795537122793,411049685295701477432813034,309521317301383885305701867,2480604727894045971729043885450889887354657772665379355310470671525356,261149819783396355015108077,2480525742871482085090940727804848971746790149430793013271467827553774,309517478252862543549982191,222465965307826231103481328,3723985993964926137249604330993,3723985993964836027870440351218,3525804364289945213765622588915,3723985993964836091648558130676,2139411868069124898237791004149,10385851615283154797068074528695798,2436527156283483226676721903095,30830530399284500927801447028811256,2535598628087192530390775522809,3723878398533908750318340204026,3723985993964836065257055872507,30993413601516601205983038420936188,3367459261470054914375728948733,28558900526092036881618754051827198,3367459261469784698387616654847]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 186362889841068313753416994421019376646092818387186174266346378373140196592656293829659496487199259977143413368862370121566932730496371542234244329604845529115173695141691157655292699956217190615717683063864373341723163127102421390756077890814922732160606422691923870764974784895074616185194060604130342721189638644130204597933097324549750202039820643943566247895354704153175522313305108458450300826719539908192645910696373642773028765930845158563981975869560111249293482507494868201879068779483100108732986648964982226507463999155940553408726600445763562574306983266919611923609734981340480450379328013929723805952939332187771887275892162228975869007306934782488148532551840580833182224644373152326330192787521615247903390412267992075052739235349724752702734760325421566962448823653452436574084315768511406604049759518875117002577953844024430665485989677558713261361959304350422100230094258290156772381164905685851510379282746283675621077533222334393020641487422318512400150894919385345230627888386662263150086101073658526070421578568090511576118594212305450049568508715991008240475062098218638465839517526994550276824496203677517967605670332245123283518441488831844139994428209888314972718647711316401523568126202709674147882892370399375597606636243670724660335792674784236265917697864950892351792283272822778783314701233967975203244008150879004314903034896932907316616991474362833724047693719488719092920093387635429006587469512651447977474251308792581160623708229514434225788000739234222555636987612808957756075357381100508326533902611016112028320594402037312043180466967783822576540804987792952342609192349748601651369283723808716891892525145055233864872546237947863572770625687196686686496788489963924212067067217288131526980564060556390761452250559929459317474591933086243283972957697800433556022505350513384330504325490698178427547014527536573854832750922685237059573560198142204318818258084974059065006245766888843085713771995141678464821154911573016977965548548372639675892065215878493140119109295053781246109925238986141393183244378242687104170058618024912581002720871928585493828474286066461398062803904185124906219082397524969849823900754988278716312751546721216920693401259928835377768335600892036017401683312741291731515940983340167053261840847603920233914727878715454463253404981685119980701679945505832814963004304201103350250165384737323430810218343179584117787026789413590005055682174919447596260459031433898097374672024739161550659787418263780854667118298382877786208564681401316736725452990227226392473949655097610479611843908338179472794388034945828754368711595820891926699006521761489914466200930225973550741048207531713652165576442830336547574360906677484854371818380243864244815518490873063037123730861808543003839427697186296096840555416258899579529078877283334857000315336305795571933625999622028755648386122645734138966520489390657455935137904754617428421671948277802117069495880930494361175343313350694324000172350298316509396375272017481961788)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2139414281789306021509197719040,28559781940611000341638938524411393,23123214749892437849155330336515586,1040019230171691080839697337026793098077699,186104982232517322365671068919325681156,30911660032861337989466492813600261,4745241893438545873956572743234002783399162587036792183156806827533830,17525953113526168670173089349002759,10385792185695836846416494389257736,16770857370669050137290785313487732704216409609,80425758533430589018134332803845350922,148219307371725046228104183661603022347,249922448552422044208484159472370607628,8519570758174300638623321105017345285594867213,12489457272583550074175723276909861154205787662,11419310151569972006240404144317350303599650319,128621779008942860494481291656733814726587713349136,28271710042837416289998371382946419208946294775003221063028103882333382192,855424878405170,111947933235,33950195517559212003929163715389836731687500679753393565492789,287996243194291525489367548516405148021182886406117097810849850936,303472260372298475667940922,285339111073832814094214716,309517478252838351339841086,10385831803405642486952454503818815,1267796893830773849479407363649,10385792179650617488535393986963010,17606389428134829904078548920493636,186766919199930102154062224684907030085,658855788137775564083296878710604113176134,85080409585234803293675187727137531463,10385792185696870026214208710010441,10385792160306032874743317551572555,2535598632218290407786259179084,28558900509164714133658722028545613,309521317301386068491069027,265991426019929860462765713,295005647204031172940555951,15542959417569419523773404767054086855405347900468379182714954737501082202530476615414,2535528504485291532071268738887,3387157493904302706545837008716,210647082823898598466164055573238102125810294736796287984696977296,170161143659307871615044882826491815825,5664890217281822131377335323658647695065245588,20771604154251276929176833787717528,282920816586862700989278105,3289357053780812884610520251343942612093251225058213318399597348284337,28271278678751415771915591356395635519861133068467558226182426762460686305,85080734133479674389252428869017593827,3451083823290835931865119469817427502532286421019530411352533288511463,680625883198045713339514285656419336611821,696982703574168042792595524353001270568943,33832327020620519832999479015532530,28272478401317229608289859170052996884542827445698293305118299264450455551]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 7168476004681682186482229463595310938788417608885198015189809851000320799325394114723265214440513708256243936746113933545396476218006923181532256799046380171865884200403654774561971949059028794954913330812791266863242935356754247496014393964600569394672625228224398404024372429806665120198378450732092049789277117094209574767220357254405311814362289190561019872567957829820365772434890018768850483859190118356253007096694408561342435348050789087554837284348819922056681082554047626683944865351182624814900393869481180475178154245546586197955256934018255171239732788694216983903858319465297453654050855815448214043185850330500482290531956187864536505077017192097927606159259526628520583122055181186666758217062000219917937529704513383457168664141817023213036634638606235911511014656025350771223307939065546118527189720167039234821929927967161548223725110006597959777495161529318269887368188237319792779189012434783844159698111474979409979634836955163798219282986059257529933774064152880976889351234492293336517616848484184641903980005498495736249461822488451284152613475650433934598490389977095173548585776300808633150054142370315643682937835771906746633847359966099803790624850986893010393298428437592465429097503174195703526642100346795877230394496965289978989755344110633593327385889857543398357094418802217205145799837139201046814980391732288364397319790214693417903530651547216114401436350530036590126983392855753579843415973189602828877436348201717066127763128560939695186837604830074647352070179690544522519784415637936014298337410045970149315558943581926950463750462551496562020345782084175283152934248830725292318944132699437041334384131738941316372828871621421557668055457877533884558261323126506615190230739514569638646622274311763414949518300658638841207466841665608738528201088462825753912040240467470245367050204315263583338638778265344543589107931016141309931346294943728032040278082956510855434221596554493901121608948222468217910432940337163415514677170337791204036907355283842535057274127861330579452587965779582982397265279642073301525324961441876282249340868185874590503641520295749835150256510675925379761953980473844595854814407206030688817450611600404967844211625805154838466260844890339645064588415142894926437800782571362379034208051696448204093300996930746692365576398684539566683418301978641749115119136884897493730984190357549301003543275257165053181305207325215336475256840898461234221628297831539964225800198564465211090299686510915122689365737910601214909473634596261259353082362246197622796045247492806288887671375487148583198681827613953131827373130643093431127783073634549615473546333761038241096180488363759634555985648717227830014571130811677356389946756590493167177160065944988893169199350528366895646568313954318926378547593763854314309959375045582542520763704041607460508638512403294939666029301114533383303295325575476807509251002538601728876187934507019159286896653139642651078930962296727131469725008358148347033409910197568044281930940034061113884870054)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [421298181423500688339011796362965396801319549594610597797520894054,33945450215193973844082,25713755191601512546631869818758763704299348082846340747782277,26946952216417461743885919587201189921103695769255677201663005493537204384,1393326223597749707871631772948161522663717957939013796972341961141418654238664875,46773628245200134136136698945033886367440333858994,421274879742802482158395416849455876419158055103584464595061205300,210644671632128642177874754375261742186643049436064069043351775541,5082160591430116214211644355754750772622049494931177971897691938384244,3451228637936306413535519377438733453676075577037854973411476856269175,49618552527035790075030077518236094157862080538792039144647144,421274880748179420804323625143036669686548991142977028772180945393,1043084776214020533020860417400884304843968989643769235755708423871222036858894324464800819706,401528826109484552648975789983745358924531202836546116257263184383]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1448637512425015416736984343518149362253514439388012399536420914977616022578711357931547882893987580532563842121799835070137487261058874728290409711028961984326228392084809554843601136567088601347821751991831222734841916699551618434357157111173172468665680802273552186624769711147164749964830757430656706681739643401074655537806411056228290355291681106188504459303080103683424520963551718414023437202548008987951035554816449197172287195464056239735514212978790328702571125809873191601989038621044408297735389149143531278343510256937380250513068442273531423203422420699057055326343457836822133898902425347971358812308340019112900839440437125034022923306384500452564917374655887919348448755760912418948308272425698449930283243404401033649943536230809265865745133444316433897466568179604472434625866320179322765581804373649461213707080067043835104331727076927624524181700835480620208256981600858682365526236051209685032261784931531946518416179632597345595793519715443242186112736136339307300194530429584304382727447077108132399357548877040006121124452302564474039384593187216019633659646211595217572936918052502575250731986801392692214915273739558994246224450732157940064384817363878781717706474666622965901735755753864274836612283873291358323406306143899863622411007032048330436804596845394685882049527691849502904849239023684361185515618861466468069375608480375230914966881940471698626614378580402648256865728337469092072027031414643317640282916912878271425706411132444340460944564778945742692202425754617258807821940108342516894016359395052970572524308591187258926747158110617897867430308151984980351318936131739793012933526566237625791870143052298287868273541858243254916182142413403319737343189312324206150965527913005824224287648309840318288793817036070950261421129079691562109631829372197701608997132086746485268503691375690782916772842694547074805011245879513852848264919766649720354379707054710878557846390704381007310394973758911978573268901898145102887600757015095791155428984517110547870922052288322999138871766452403969828435408340749416958242222663494072507991771787034988420108228853262825019752651651132748578363868033630191434296062099084188873877158934276930847241783630041099396463546282587627292713563270488640433121653382318331030596691674922606393706534954908526758497216004348132471419606123267434730023518743928956029889564563764918556325893423229459613612659766365799568070326493185125956361885547577953788856908440734499112988833645337132608163401928348967947568748618115992889571624797518058557155393332183110450917321428135853660609911419754992771992672968065997423478059472121403914449563545216599743562345869674620770209310149221653804297322143065639388551103588111268184339489325466049156053060648463706984260325793316179509373327651971142848518616124579877830491659454193774433400392850)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [210648689467643849772283819520022670618770178983416590519335545570,3138802316129805508216078139112543095106579536934385118051,19913816167778623060702076928118670673314341482267841696496613324164474415147326532455,2372738613152379081846049742176946480637391805274696916433900373699434,85080896432399603212011845812118023019,25714098410738828600618931583349388585444893180709685197958112,210649694098160655487456694051133013058251281731161484998377630703,438398428359488880400335799384136936480416670024853276072649778745176977839034097670229849097762717748599253293755391]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 863983335166638842751212958146472544464167797494239462515105353069872979185717096448040722477283535924521258094734366461303148162040115687858857051892112235810469297488185844599600356474127835092755125576663151343737520348527979608905373569984231363455794989282225393192855373022022487153795160685426812408500238439472438815448081760000453951813072397136146015423124673100087046677336075388004889308560464969806181486688320387059888182291369490101510313449515344068360738371767992400358196889710402490369545652467471697598024018318685100198328730727637680589118063443691876350852721366310771734849029504254988302127648752721680738663365707386838601748114012457575456473075026868388141668639901596639686565072078764658470367974851580857883340311899080795906535177863161105808031538825819984042639501948802445967507590775803504106092979375403817028271321563684300804891913816642774724096837511346112614750596432857071450625177372453484899403619409583166665756791248149798268286883193013995277659951506015566008307117323527126171961965218333734496998140245286818032751130629492180601048841347463643843210761951861006421826007369113908138319722312009048583334476812607908586215986825392478584351774516986027879793159496292226607231027878997579017526522068642020607872547421592561769677568312889171447871762533867123148470429048054901531255182296415889450927807001156473427146670739203386107210914201334763850071001516905995225260052235258296878286990577631519205083005847377332749563465945602299810482014358392814535740086481000874210449956135864270058755303048927685537932118055190214254624474337762158290545467693805154444350476774940889688698325188101384158381966564315052761946099443851142829354536039480683709356010788971094884374250664489547034437173539750142796993535209915850327570712760973657228413287503349157557774295843021850902411369829087245114117911596276932921801914687183343779217082928013975515768589011086755293874325489947371520448532764825588708998112673373133486213635895474788800787837960478833647421399455077819673393536091408037789459976974278260087546068684899797621962560157350396179552712233295298413001485132651175722445754630433189784489343614961062893833610591328331265329330320115094537317958622293992872715858282471530330977264534481142783994290479715208716956030805140252432014256156574856334548449594330356154474647820641557012619523413769339420604221082820284866446499604849925884992156905696738364440013916988941144503195925499088413130380185180008070514683575182101234180289589707489094999022151198137634766045600302431889912957424756371584525970375691019495879069202242324195473467920973799765245340429972605321641462523862181801556405604021195214231940573466301732800068439847522925897703986223656477671436595005634855321301428892844760676594908827348156129813)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [261155132878085723250519086,3763492480676610689263248239670,28640030157249989430477396732701863,4129916686052077215054167698601,23123214749892438353622262155472046,309521022099574049157311666,383147272008288621948597956355616750869050095680515436,164170043321144034932062507691821133172,20771465466279922465205423906450806,426769706041932910147038583,25714073986591876890558678473038697883087314664448421582499262,210649694711254664131932483396629867111513045604705019607839567322,210649894965476051699146254006899699160364708592035405673135500763,210649895676664741101091383304414836810656846859497194764844297704,1531958485008390361028874431630851740286738804683254950570791858409681956600750156054442438121,3853516240882503895834020643349859278990245545541611448232571781968772129498240749527407868268569250851366623405805039090,386678484971081471263821067772588879310138643986602735556954261906241678103268397055163330957995556594991709179768319]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1016244668082114400651310749831338500089981719527834275740479155427141876991286787902732715721178023389862068085636974253027231877830297039848963889018189820846810978287122957875394601206053884957158933633388640612432353518556922092981900069393404526707489591287815316237474408968021781312325090259771518624059731712826015716272613685748417403855496591449827860787079276501115045676264365730113165184076760963618632617819982562033111121216999181095328161754683009829485459952908331308208440653294915067499829142997205119021957167394290745872352376723102926307546502350637817213025073669872054740914843305011230297081620782816535995290235789352653877512408989477792580888036450008075099601342826936987697710527026945845727712689951048281306717436825365494902363927556737278327433496286350772583775334288548306931610675241838410508798649966783120870122569884618391234805160803281983661946932405993758887928984993681562795298199388310635302730114001159237672632411489793391870351971489804246552621587938799085761298504996246708591995740982752121911437153522082271430200160160932723561924712301632855833483722990954620430842827477063915409894189969711147255468258608056311721452456460483097327980618719680365544558862727730170861425313558163432847969332261330411592339363707044187591719659511700139556385774041608569689343699209393477215040541611737295080166442108890136460552112735606752732200269683884018622627933652366592126297978568635104631165730872530045019837362226816624360128970149288083473988471218554255918839454221508308537713720866907331381687126816068717682896369669026339350528413937808279838757752189028797642659319869916833955392707241032454925410108606556158531570611618317699714180362628969233231034788890133294045587838717371196339651035118992619878163162001057194614169303949776377853674777196270634776641580544695219809717318771192792129897333388197282584380616871217519075274661713892607518933619993100259485692515408254709820584251779042574827178810720574055270461598456034821339880273517834073374926330190061531489245193656421355065818474134894765928706112921087877993227549753238512352672369767609109792611988820634505432615996224542765902894354919066051906762764845836547248784594497539958440196940493995243443608804833772777802030162341631897350198495130296149489216826054848440240306595175826914713588792977013879578861282986448698538298299500441976376172375585549279296621401600051190690767399975957455077034267306785966509659304430368817207279879856547757990504982819946920623394221891650514584721082431722361187842852298806078598475878879308288917100472570104686170007975773401761583226413306983056102843601669952748150229712655566007789658402726545079413817989010346620786768906970824770499000134050764942602006459161590407820311677544453671978738078439240309908457771827907018223653428)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [3138925047191391221992026180751241383965443392533271310072,227305209928726561501769466,93547077964642003823870119361052698744842958040905,4512050031273287400148634560517530621330706412059322904456,3451182553966107747123833699082305250842245863194583537069949089902475,1043055926365995059978379392168389654176347947071432529975717983235785621611558232748582137745,1897333914602652335231926954472171369880666083390836490439133541395009531929849757,3138838244590020637007731038848893073947127722645729472437,3138886136171798924032731925846255145646328072985247117279,127326162886474006124120658072661593368132000191851937936892861412293371545994450526695408,57421866632657040212220593754582831864012066506581326712183290028091197741434924411963571336980697590239903248383]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1276796428910209679597735454000604912064858653049448489211914251346153553606535608118390724696419237251854999097476220702478483153888575215983488436858490227450027158901422072989313357587268046772138249043022033945194203163527584175780763600974333037025815107900303913469381808275812513033783802834216291838743870505187686196075022240032445909364156946853526389862508380656277982611779308707412680774741792571697436706946668051891263542354180827628960616343125505582145769748638658171561391971484246077304928201511274021477242433964759042840985940350768570899894439712949026396782682603781054920416720680890341225056392927556902369296064004792772316698189190011635083721312962310435515260798215239712469774727433946851086008333941171385393047304267656603459378115184073592177632722231200062329942056783045952090922339449701785448041722182403620414393153107725059246115351714472049264916965825246354069222189278649312800267968309384590544953600421628908476640161214059473687931600533836126937880789146167948212820570389512256603675937283768091810491641463430992870574366292028091675443586126162239821087384120998175192592751567018344156488898986482870931845604553761663813247191854246694424789258669909568136063946425236880094862285341786873489594728905489011264143617063245355642411065340102959302092983357438915567915621631596590661774009217425358817500928685295122693589500383942399691211610919840765995065245224095148812527752287545751628700439314931182329536224135639241567843156872266558077917358086730873989918647088985206095695197083592019366897363199264211323908215489559774781816350432649064882214778535518693853007326969146191801724705062784686647710992716712626731936748796128847584639878714002020178880316011898987005815031704556810178748738970456219973406803752483841532193075061911077262797525130294593469915628729266831674986464660312791242383795364494275736518914403911591737911510276444729510743551670121555996919152903330430139264437886247878827742349068163213390835471151567974571472337258491663187107954684819586666874793351012279470417457108723877010260750909412963398606776516738637364231972850024245458126938343702446108367052676626737028678526382365226548769889045266777934009069366439123196392335678017375155454833133380892991670085345643797276158468294570409947169811738547180947431830117208933672478107505479950187255892010100908918844131098669866406558840230538850284243475004470417959064542592322633419809603712144822144667430938026464580713219578319372119082849600033050776171284329871498018434500237709023364324402152772318955009023681620925095295932979268029564359936658477544674648399315996378379042665283170101269116720051991540949737151381207742735907237159797484005957380921152832461068759901989747660701342160397319048550561869795102385916176)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [383158964110601141660912587020384757138436350798098502,696982703330798934589404045295049543512135,28271278678748402959242034980462768210806412863827404598767689466372321400,314317084546943676087588251266778571963213684676363129210702033025,210649693313516951522619671038122466513985143964919678312951214266,1181545458359034043003007769203844200558781,1363683448752996789817378167417597374827447390661341660452386745948696589969551566,22829086912069007607144918969770923506305178791227353608700535755699117660874039521548,51425156341344014593798097124336727552298938013314753579348423,421274880748179420804323625145031160727245665781452322987091325404,3451136479838551880006158715345122221017245827575664400532666443002354,11348474170329207460122682212059909682233403535786993245614022903466033101545813223896364488225277,126289641866972753220153079084757053951]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2402314196891028118452587862057377879261445594557405731133596019284210348109832887958289319745919952656320801019889854478326120606867629095240680065797973944890210864093397272741282830633994037150176090942736786899125750655390505027052485166019850328965389932627878471096009817093416503795373817866122567078307977888754028514196123436090852400499171958145760192452656919426855152480390436970633066462953932131159123843505493113373899053870573098615211197163995089756530434923609288573909576670809936973224726279028947666953224006066309651064651543386408292153438427428811227391237803557891111236547538827493389275387660680691018457369530378475796602762089944018091630453039332470053958546605854970721372289076682104114964403299746942300031908345565069401415209994374489508025573434564727453103101095821011120510354302807104763862944323750163766938770224282048723444691638315831184232384966582480712204197960352119416661716415148870500844904262480811424565945921221175995339556862619512514064803182757841217367893718810248869256888811922231186694284598033526183664372360850448605159847595092565955064680694700904423794973130156387898778989798148304223198216240683246503743920053097747386831310506983397888198180386024738459477939743706197974311340149088833623605107631691008063169431157850044757488470596702815545847481660300135276499146311086878599427001483044579975447612793956551066415223290359499790291297708796630299254168870476039470253040808164436783282313560374380299619350411465749141019245963824533966184867069548990961930560535747856215340671733158137021199436407628598046559389618636363673614503463748519233963643475997016723183154886745713701678928106650566260993781206818448652795454876561766653084829858206499834185074177864829762778962909051150185896759813475059627034152596365381586308791907518942243742671762598596922311410930179344603799433516972620082659814178367135171716316081538160675979140600731019628955505883674903880127348857437421713065803375877321210501763600597068206108687040891452430611946697249985166315605527040018592732511434585845992674647354905144682664077129515325661775563996038510035462254101755921240572524054297026411934161705016997821595341130729311738157496646479164586361058379446658721982748560418656670230533676962535342763589761656051882612678529327857709986223128184426254000299811085949504116680549621645977714132340502257991037283197119843764649361897769519097258016654352382243199075004622059418354497168604674790160036022462150374310299022474840901050834674709761395986196126872867259540276567626451266430114700120357341276452066156994181592746003872805726103102543231268487628268886802963161446277807169682507741474456146912370310951117210006019842763660189653191795231341869029195078730247498403131107036606714115467351925)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [295005056475738919154774728,8631745294992175737517791309404942638489174910020394709915,25713951291166905475288529182034782155763265781751756548895678,383169559997471790707069563735421950190328856309036016,3138928039250618247683025473245015162375855383141169918968,220754844442758072377270560292608322834464958442573504642877611315608079332351]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 222555291091010483683514517555851946929627768769202342734772786610259402969810696937015726527574312519997057822379346990367266300857451448868433502160638513402102837616519242193216649771100832889026961024755334367608316272340499608744225423623534748141553634985851139051618922247584792510022717047211501586069956481495783093160698219454686278588955665791145882334330686418138919040538354889356017565884340250733322430867578946899906580733889283970488340670018352686649292975180589223400984236802153344062856099106205467229036732108358619844731110835486048526875451845119378401806562468097014419615237516316494217063550497566396373107449850590329422224787611149100127991663240361841276925126393100753838604446015703113630866595504249969412160349237087816059809119064980571578725156349608310831633116274710657829251682093300547572487606837215339944670633618479250247990826304447764401232275290106397123913634054406896350260178699765514839495219852625612474077417558993442578085166461366209575757280617598847682618953393696326703067707057853137489192968293459707228931615097541406291077414106804676401923780135697184261497982556531057602166440706337601671892921163242560448133343045114408507281383391915438669854064136544990263252528360500664359461409834360675637134631066190826477014848872825940897024881913695558925819758456453095082386030836415441355522071598794043744519596915635465057440885792461834708577754872904312306621086963969235321525155285274675033231102883460273442628082197522163573586957606747700329022545075928238379880531958186947170894075846107763682262722352007710848802680968192855674193447273978095401594776537075378504117336132988679790005340537277207362439286543364162753671035533065613108935745692008276865937205937323902836208284138550528205134945690418213780281989627438675956320121954225168946772693492610825373826412928410004897584967576791620568476408576684204037430900474356451537165408788028448160963971182578219970965712389195700254332522118168440869120888773213896282109465379316779843584143477134149830070364398251229039763977588582739126828876537276598026332304736094851107735033988498921539143044597602420231786808016710731856172559765450181714200910065847049898673614646429745012641209131804395593370120010032232121935966378355100169110607716852898938022257660141841909264029658203588251263113828783110089157537746614848939517152100730487375171240332338961943028339350123555928996271623438011148694400195262492577895780334839642279717378215260762073189185806441532235043410083731943099194195759271847526319201006379740524244923551950439560615554822391886344650078987452826614297012569065633679691539140645645218913922087187685187074511445119686821334885555789269755112770737066123053363143246817108794189157528880744388705890813167607515628471138781152)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [28272087574249055756480109796557418741104487177943805284528268120574031259,383168098495834459804151360050589233907309200376493502,1725640653369198124820630639511795197706480129863011794365711108175328,383169925372881123432799114656630129261083770292172274,1043053935130373116102677284066059029250862773763124566701975299329609082949642103328998847999]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 639957892790497210863249741915576410007369984749471818858186631700872487898951069147424802930331330194092217261164059958169572230478346269370221522793139051834420585684492128345213171638280835348438235974295394324823363676983484944890081932803117977332494273203870679843486224031493004834737627978407018564344821761492008300409643332092724564973932716933449673435702584802113252304049189782155120580806754237287869221524112322221132227810578040024076811653721254907737766756859642274345075551560832854169107129106320763776655325414275866961516103359214573270974015773544178822509753591154494702039327519742842730175257439950280128084556144822404925466689052326130550533244416529165443487712157377940722547412675537437220652049390673003947461727364829028091052668597531099286957163220966458900609699453389967818405048602297995045467320823181799520859892599474437352744608673270835837403142892379837121324234143550736415730325294006188759544210156961791455013276595313660210003862799970782841074601305036917512500388141313478009575869101153595784158511113457972985729081827384832206714528573633594546046184842449444753843733180221467196819804972511883416655383170358685975392487844957091613661327240466563183164395478762222382800261488920771929227858849818134541578149883557344699787865348758486516259030389703474498937892407218745933666786254768074690127765891198644674167271244766180964692265599136169253832351120158929805741705227806056522304758700105518929594474239018770592423512395891072234024337983164317007899745158507911425986209855991609342192440968790682840007109084988037740190309952725722230631017407696398120008884922254266911984468232738145453754111581978874799791341824817183381479503378670575267996775217204025449595689226891871805077474366342695225202853127023828606338469755783092445268418601737760164737732879887639754493791986281595391249367071893791930311992612411652182166748223106929258310013659063354025991305651946929110096216161945800358386739566015731284982462616300800298680190689262225030211786844368302014862384275496701967693028245449505101736893334261114015060058873708407115153958469077990887013333016783346194614612232426593251194890516996190023546463913929391422333645160249300455748810301679100211064580012328709167016097686599217920674474485192075295536586992429380374589751540020101445490167012012999903727229179763671503250851384872223546997637747400766737080145066372896564223112404324902787031698576671889468239210060842045620236388968783468058995654529194640045499181073106385523262490412151602834055072942136009783764882488035258998960197621445130736243536244103316694523307718121828336727366541999019144383862104172733916673985467938713049529907349792034272496283134003710830315412272693963049590623082999443812843633)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [46770907227574294671459711469191497908817712543282]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 51 s51 30208 (Replay.Compact.unpack 51 30208 29597404509321983235767292957111756445106302441186834924969047826831516486551670065175241280315472929306059606909345184661296022050808412224273131294356510672923347039352035906684493868255824391139178313237501457421038436542501859515364940694349807981847195195146749179711225)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340282366920938463487658439939358724096 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30258
  rw [show get s52 30258 = 340282366920938463487658439939358724096 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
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
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (340282366920938463487658439939358724096 : Nat).testBit i → i=12 ∨ i=18 ∨ i=29 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=64 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340282366920938463487658439939358724096 : Nat) < 2^k := lt_of_lt_of_le (show (340282366920938463487658439939358724096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340282366920938463487658439939358724096 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=29 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=64 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
