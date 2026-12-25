import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def a0 : List Nat := [39464374273,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,433247582588943,433251877556240,332092513292305,340888606314514,393665164447763,464033908625428,340889143185429,393665701318678,464034445496343,464035519238168,46981746713,49129230362,62014132251,49129426972,62014328861,62014591006,389272487235616,406864673280033,371679226531874,406866820894755,389272486318116,406864672362533,512422084644902,512417788629031,103365636231208,244104199245865,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,120959970021427,406868431835188,420063108370485,406868430917686,543208410681399,420062570451000,55572860986,58794086459,63089053756,58794151997,63089512510,178141555494976,239715280654401,239714206650434,459650896138307,486040249208900,521224621297733,459650894303302,486039175204935,521223547293768,450852653797449,521227842523210,486039173369931,521223545458764,208928955142221,244113327231054,208928418009167,244117085327440,459651433074769,490438295785554,525622667874387,490437758652500,525622130741333,455251237245014,525626425970775,490437756817496,208932176760921,204533591281754,208931637792859,490441517404252,552014168559709,486042931925086,552014705430623,490440978436192,230925093015649,226525972762722,525629111111779,543221297156196,512434433658981,508035313406054,525628573192295,543220759236712,244120844341353,235322064867434,525630184984683,521231601340524,521231599505517,525629647851630,525629646016623,516831405510768,31947657329,33021399154,31409672307,31408623732,33021464693,31946543222,31945494647,33020285048,33019236473,22281818234,3664450022650534889795930886267,66311590012,67385331837,65774129278,65773604991,65772556416,67385397377,66311000194,66310475907,66309427332,67384742021,67384217734,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113223659661,266113222611086,274909316681871,274909315633296,257308539654289,556419732115602,547622564827283,547622564302996,547622563254421,556418657849494,556418657325207,556418656276632,538822176313497,538822175264922,538817880297627,279308438048924,266113760596125,266113759547550,279307900129439,560817778692256,547623101763745,547623101239458,547623100190883,560817241297060,560817240772773,560817239724198,543220759761063,543216463745192,279309511921833,274910928015530,274910927491243,274910926442668,279308974526637,279308972953774,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,295011697808224143180173502,398064284766404,398065358508234,19797929666750622442888318721102030,305892473645230301950415057,468440545136855,454574999821002989960433881,468433028944095,3723878398533656513547049144544,27585315141255268490995351576252641,36011917996005155180773,345287726633195,111413072108,25475914766627096899847914417197293,112484978926,696956778759917285346620280948422588240113,113558720754,468434102685944,111950074105,102285480186,32470161148251430588669,295005647095979992025796862,297431763849446150641553663,3723878398533872666546276143360,3723878398533872686337485443329,249909873983393047769216939650610630915,19797820673622551787526058064613636,2416739461273719718727813075205,101210689798,33207976841616005435657,2828570663971066122,112486027531,101211738380,28558900489821163078034899139006733,28558900489821163059899554081837326,110875087119,94768959760,3496085338062165424393195032849,696976719776319439693567222224401157886228,27747505070471363116819264557584662,3763492480381300689674971222295,16949764273098238051742470418896503136633884959,32470107067667943395617,3909597323735077154,3050483746679072898637832458531,3909592900726427941,111412285734,309521907741522755330183463,309521907741452369405120808,85080571636512317136627024050283909418,2972668251002507564,2468265072334999854,3855294611787321647,301055737060873274921718065,2828570663970148658,3109858921414632362678894268725,19797493850193754778274345730052409,2179001770663443881926211047739,295012731510465797989470524,2179001770368223919152820293950,295005647204097169408266562,20528185524821359583308699024494956,33207976830610420044143,3783299521305122741461758972273,567352831906165,39195906425,319167042423477278177628538,29517817253581004345723,29517817271173190390140,30108185121534821667197,30108185147923100733822,39846372388271364215168,3711313577287061890,3711348761659150724,3711348765417247110,336089347386791491111817607,336094070185619924984598920,336094070185633119124132233,26861305980577678692746,31584104822205959606667,31584104822205691007372,340930363327552033328271757,340930363831955191593767310,340930363831959589640278415,32173968282603196322192,32174472690159777059217,32174472690159508328850,353021097515452191935173011,26566410312165588341140,33649960036470056161685,4143711926126645655,3351060798986621337,4215751927441756571,4215778315720823197,4215778316257694111,120960507810208,129756600832417,402469848453538,411265941475747,398071264022948,411266478346661,402469310534054,411265403556263,27452034198080779260328,391706724319651455163306409,31289353326164871090602,33650536567599693697451,33650680691583862575532,48110946184425621393838,3855534333513404848,4143764709665116594,4143782303461773748,48701314078768254816694,4215848693592887736,191337842971065,472847183614394,481643276636603,468448598135228,481643813507517,472846644646334,481642737668543,32174977212080062009792,52243088967314674127298,508035851194819,516831944217028,516832481087941,4215875087778288071,20771713134087215073809799312282058,4486062474086584779,30992789678531565876379095108882892,38223563444901229498831,295012731618618168333963728,295012141214655424519868881,295011255230437562432754130,899405343494611,27747505070471363116819277444059605,2416732202847186065095292228057,730407739898835038467831190429813006160428070138286567,101211410920,111411237353,102284431850,5709469936918560072515004891551619684361605611,5709469946223156062821293514314445933764678126,104429883887,609134273761777,101557443197612856434627058,162183666115897754114334028953422008822,401547308005922918167147098406102243237808199904187993047098724862,3260969004758602239]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 26116441734244017715532169968817028126684583697111327481067476852289356568671425375639917807804784301618726661982228737335113393758566446328492249045417610916587178920159560269100698153641382783431061070748097775860682538451799351562351742020436737452114628433948546732576941612624735150794848212059569804417179799674219853445073690516802453834864997397359208925475050432965119025588342891614170908652759655565236080715862437107006762278657808669294159224390144330542700427762740877279207741999993214938382240087736592496568554084595420626535548034982333101556050223241042167279118879992887126873550371870131797771524347690023843026309931197268322174859733549106405141089078212912554618786815070287645425714170249123513992558476437670766610686813462353056334836140964289270229124284544741418125312112480904183608316478366109443745921292888340219415561466149139195265065065266846916014333882112187182200529822159151862545877656307724020059206235306584871436959454071978282125570721512505653321446384744182728500942449241933776961893830267590363959742440562530991804499796001247849847336365552206102844541449202588918473651572022042509098738233382710773745188529690823056673033750202504237974233717864715905688586879216993357143050119456623326978858131246404020853844064022079203484571011320086085605946302217323030666430519608006409483526097484174214065633591023864580065067466145983488453315131280357597569245344395171185200119628796935798550350765720528625350778074981737515707915899316870931804446688199358527632131868036671748794836447122629868939867008369962430889122086622839138590629821431181538657215408960686074824224103032307623182547576100841002930525602653279431296514333557150603881071792803876124121946056438777201900018068626769869063740437078876863041544943465739726825560075175186364422925132746320004210951211332622797353661905484981548634831447647219640406360666475860344222777218130248089814883846785317151605164097871777981471568149657815871781444094015766079744934744381851903405013492944213226185960425984996179543283832199995039159104515624601258057200965910805007899263944161974199429852529173409631167230243294885451836259130020446340128307823367967458541145801394901934876973678017360092757199083944128847820672284691104525176888831821460771045391451802067938423529601906003197797717552728557750075092451478963119353022820238178176595237359748421440574810875444652895224497008193230450593746677592761387003369559808202446905364171720605270304421504347243918349559540239981853351201576962809903443545742916930125380700688623665159752255767853297262044695539720339253774478162030586933373429440917244591403711632961695379341578635459423353757193758905206445166669288452973173590914934801340115387431437811747064577361014466774921525824113394613384415404266333508947658644145420576127657436763270516290440480751737692568354596716021080324944237657494810380409433408853228009920040163959694584566300551396853633891161318693260889409930974202604652210027291346805719252828797461259980448118911652076801279410171584639635562243348371690444152612412378126125227009480596996891769288513474700062387545338091306025191912893707459113757451567140704616998536633755811574202168356592180322736449436665454843272612008468142341451128946838276071608541591782144266968632172010032965346158371216403786221019984033316678864668657918378126432756350355122184987866770571901483118821904601276611945400439807713683504984075482863545261035722921777576464212054048710124576718056022091652164117183701710038138514525352267551620140197450808464081065004370606900199545930851399145038171147582977067877595037086376150836309890098444025882919908785517190141898240767542306611176803979150819000411000141757520203757220085169467404550648497808503701497375380798602218794846861755636775274819641105120158508745221968570447597862804636409849496342312091997009595942934897158511321567142778503345063493113587249820402635772097239170370938405004883782655065635969851177034441480323450273431839378296735240559369076135437021041546263644735109902375495997259028860674065233589829634)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4060585995976298829747195679248,19798018802064361204413032713818643,4035508973682332180,37635699906033354150422,92082573848,2466271571725857736330663039638,32027385062549857800860,2466271571725911845520245133981,3050424501049752422387882791655,301058541002038669656855274,459410703171527897864082156,3763492480381300654490598871789,393640733709080,547623098323775,3603196387286094657,3981650504696468305,275160580959274943604685319674409390931,295005647258146966304592761,251482546378110312668205946,2535609513437948295185249833851,113023685500,3496097431305398786334775841661,2416716486811801317281138250625,2416686261453242209024809800578,2846466286233031556,94766928773,36750256177291491480454,309522645467146318597034891,102821303180,3793203032468739777818262508429,696982703330798930958641621352487905661838,1709724840527343379986451813412339565073301,102823269271,101553901350693110162789290,3723878398533872666537954481067,4219006047621419924979259282348,3109856503562993133419739550637,297428516934245611226207152,295010370129103360006689714,309521907705489559727772596,110339330997,101210493878,110874170295,20690533973234595540424794495194040,4110115682525797128192438309817,2386957563523451315283724342203,2535609509748563508814213518268,86178108349,696979375635865440794415236090391373353918,102284235711,2337513710559841927693408277442,301054999245190919690523587,114634298308,309522350427347328759075781,20284846161032871924516318848422854,115168023495,101209379784,114632463305,4228957926297193634582754235338,309517775202462680950510539,2535609512109710710468713059277,37783526058004213339087,112486945744,3733781919438559667069225145298,3486308759976618446889656783827,3387146614605051960193750602708,20771693319789193640304440762831831,2535592584787088904005767173080,261155133526665655663465433,2535592583753909079911220319194,113021457371,102284039132,309522350427347328489657309,3783299521305122741461758972894,3783298311640982981925327016927,2416724951801295813707712205794,2900663432448316388,233964330687431858985564340726730331112,77831965416836973018696510740358208034293240370155,2466273990020326953752115188717,298635670749404501880968174,20771653708129330552812377542398959,268413411711560619584590834,1916613864160979947011366254238125171446775,302259202013680962824377336,308312096280054001072411643,4575870552166601724,33650194232446772450301,2139403405146746744934171710463]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1381864762376665639072112831197711498831189464842776406147940352505374366153194172052331709810035244022615126637379281454710059227542355361792960736400270075066831752165081722969297417093860092454288814563484028988575035266755061040888738659090274988551899228178633356267693790155333346170767882161884940027060390857349238601753642041467655726039708324424969207618697313354121351825931990398344099865729256755325140387139663826189782974266344431539773277135534814995482925955880649612691193433247120414073492309116957538748895879541134955152018530241002949741694284531189815801840466743130125681575797821949406435990768439907192770962502448498280091940124545235364016569233517583253966879082983259509511219473885728337560947546459550090149584351569464137006625726191163076270748423354845061215648513280226381634439700007182912279456963249742005512667475951143732465637171438888992939069541521462895242458786524566343104275433363537847755655055895256608211971068340626830547644780739460373518697446919713896490888744610813261812606603523705126744970215401427722404547136587702780583839288620404157339688837267932531662910470309000841040365893558220326863825892442880769055652403461174312098534052001719467099726872977228195264256287898005443506845652250585508736108140357671265680733630762635254482919380915663439076044101137431442726136586608581120184299807530141424068713717120938386189155211664628690121133884253250590205485069523278953599941034449043260258984263736932224172100234695330727050622222829166620959386676617592820548861812446315086981342630159241670191764059642632669232459502304806079749358809626892845597877126568325335917698070864229623445522012406543132116566358754482990891569412385472378879554354009217576142685747322938458755875608947420735995803284791648040328880991223329862837594659296465399275179983972275547702558671143909988608324827970381687214394207659621476465263067306949735302695447750329911361302539684974688783040898025040505002216410320965392521357016187235260956538348291501405783000882443263931143679662361678535973164456247468746060956864800774670657986903062682204741590064643076152150874669091444064295956722191256386791220367839577306066194647344167081613548402992054142620586298915370458367099884175221657841362764966548166362345896643547712428206002162915219315592796986983430576040282256133615077556968815266220820535336774799361205624867576357218868664007853045646811670417114818591283808555220188087543117878881273630011081553654720974230676239124364589363025037324988816859886073461688244558737058617612210735254338418309234414900581073949725309597656067954663872481631665713078385364847407554908253970253597471721626729218652169050354249477491421825539497848734110003703746373566450289859289715702016335960557949109815961412754838231300117008778525209474049054316378813879513441990704582410830815453236606314180993096677281799081311370725767377241597080511632080025578226962201200625517799750988148825477103079982149715784456746831331354954821481612420448983527360018368862468387733713728704819532140280553370561388579085159962540246915297193029420193184778509653495670130226089104581890583173239573699381241)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3289488712828334049208834997239720298369584904501136937258313312703496,15659872391154834393684226482410514,31732021037371931005972,36750112053307322602518,295011697808224134318658583,30506001942105612290022095569294360,110876398617,82955899930,631625222361371146222838969051248666743836,92084540454,113022506034,91545834547,309522645737434884141356103,3397062224620361095051585000520,3377211657200935615718815568969,3909566521305732174,4159589762029295949455062078543,4149686241715012907255869084752,79295429557859628966097119335723319337217660687446,86177125552,3909566521306518705,13738353512688271525866665707454544426954265783,94768895160,309522350517476503427224761,3477185772704634042,4558164037853516987,2535607095586705378292838962364,353934872533978294441132592318209526731969,3397047716182198003410454320322,601682327697342531140574321470814820171656700036256984,4119943040070686553389336106201,86177912026,115169989851,91546621148,3060328025496574568637892531421,631622565933907760608991022519300987163870,353934872533978300488418363833534709896427,111948764412,101211346173,144237546432354804448836842632457622795,265995560126506514535552268,309521021829358088429114657,265995560072399538472228130,194577753913262774195010894963626840125569646423348617,2709777444828832029030260565108950610275306080823934090833436374078877,2139403403818473021456029717923,37164880838583079652306748933268352626583803806110924912596404,111946929589,2149306924869202491183758710211,3060299007143878265344639768004,3060266366442401038075685770695,353934872533978300488418363833534709896648,57051597453529971747167512186538551062875570247408789836142047,2812787166335804414872466626016,279293744178296237845059042,2505885650621626557101383456228,2505882025614262411804075496933,168167626293081769127302088390088332777,228895150258443864507496392881466963496005801168574624856339240262384207926781,4100324591574327983423441212927]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 73139860131865927538079952204678634788097259865806698925257037184595998864609562901020849205928541753043570797493925045632061384733639781813265764409598817299185204168298438806815610861068934961207335238244810064366870292291076104422753780640060651515199176188582172214553817502974827200499350087654485386224866673314634992172621441257411620566147431331936422617150124320190138526364343350639239102389652724346690425045753440644660905028393436794240958435150383397405206588137621132511801653328198551363563763891246658995277908945933745046651281924421185871484000138854379768497148829625034305024576083482097414380976096625999046392916418584811653902913549041728057989580666090231216875922079039259252001958338933662672787292483124084683790900259836407274237301574688720495888174061603478532307642767354996617354578529047137726586264048254415381131164185387253309698607175018216673501022887311258393086371764887846017755583314036784944396393377193708159445686321202657932754350729804693303012913879521968130350913108628544474086595475453201702243705244832114910181386329077043846450569576845928485037754611814306609134536673485713633716354901532002770726221613518305288525044004091693354879903290660074325897923909120010621304789346782003025517352724009290780538045666701427000485313863241480952024818030749765290358100051608248532417255892275071998607323242001542007929339657432152721531891696449845742362889249184265250328574702158999746256742026287218194562815768870267157275511316734434952507041459287968262340288452315997962241135025868979715372085704737648064537874373422943723053654255264019617609048605871092202745694121223738350122428461928344005562982431672535808894968952313500626228301346080121450984272987905644407313962893803509453706137549027561109108732602679086431928029348282936686694466017626629826957350118184598193040207813895737090642548536416132754981450338758587917628852791720264187958880572238745850636581956728322195509134329240888777299717822934550742913512132605272185891019617343152462556057397309075382268780765748181590877132868488336312632868982828494281718930897230351219282297527147132092260676117765559994961059223183382171104410815904554864040696258348107047497531510291485754995534548787440358135631957440640807968003446624187756053538976620371585595652545867715472298216219351627800296393067518658375944442654487045544393094983613979319935366443394016054343686727139584686145756899806625690153061797927285061284845557109129293414294309417066513993343534118403778624938664283918235766843074865844606071907113106589927320264545908799955917217860660091083020282760678843484342846757407105935710038352012000700302312128452284655262217657492919414422201787271476113684957655569934129915284216812672912971708373964883455591143005185118592694222841885281105940916728496395584248170043094698529510571299707775695694986341003269092623966367690939655486525375887539797889066)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5296846404433568493204323799737378996062195587129178199564,631607277945756658586032075470479326582300,111947716125,115708040734,116243076639,4288379048182891887775764715040,2505891695250724603868640056868,680641835962463888170527536750125757371942,3441099793833465384,543216461878825,268413411801764561581708842,268413411711560621195204139,305890702523649436389348908,305891440393412384771413549,413470488450011326327756336,3783299521305050677269577537073,538817878431282,2139417920077911419181570364981,2139414284149948771611616122422,680629206267975747251247172039073990055480,1911605516941763354196465292859,261159414072083252744459836,309522645665377284733539901,2912019825740554068706831653769828015890016069532215953535901232404036,301054999245184305975662149,538809288496710,680641836124752875560683749268301346641479,301056917436268435808065097,1377628528437742168822289988157660675053133,1845466298722999859836414514743790462398474026417606319892191251150471376541193822,2822658050524519784743469717089,696981374102783336583550101968687838140002,3367343204000553657863777162852,2179007815440115920856705537638,4053725690921358951,101210297960,696978715159825763332973810843096483239530,80426164181598482944800659010314966636,4053699314453059181,2228553228355968312710704109168,3377255187533966189574521362034,1225163413347464398971616966073839002457723,2139419128709628192471013135998,3733769825604958437173826885247,3367337156567550485514051786369,2505891693922505007149987010179,2466237717226872897385677887111,642530211840993306454961979872010243282570,143573906237714960561152654918059431564,646595003361893743310037553986512477655511028644583055,22499584807069003193023616844247645601533400793940867695155045,152878096391655033524834200723002759015,309522350517476507723241320,528174731574254470410785986085841357117295,2828601454055200624,2079929089491877701312470161267,2047364698541441415170121905175157940033397,16772011605798784251467474087245308204904224630,205375542995765538274715654144714741629,13738402495404286789200062148796603257789749118,26043881727981985266321210938627973,3060342529211794655077980968838,393664624465799,3367337155829644656380692010888,833110269578391772929954159675546270046100,528174731168527041710248818772874065483670,103776251332241759998686127121452082000767243130780,372358007887384040822151070,5296942208058281919599348197485288689828912557129212499874,5272242668160573834357374906145227497886296181971435788199,14685979973012611029743461213050795,411048357058066173695498157,541817028067575086579138669138916268945337995070150579,2047372673909416101696358834950747172673462,3387150240349438969606266394552,4630195248981481401,516220180421524912612186070,188757839645142328804581019277699979223,3923646592198681103364877382502036542309415006625721620461,2525703573944166763373861181422,696978715159825763333564160703247787104239,2786739301421824973796288255962502754802133194615923798747310786778458989380540415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1528572390527170248047632842798165660332432308518335459509298254110024947804064862171215481627751596092856516172717642897132782496580659716318972819149545518173822471108642730230572288269416508923797499761247789872646856662932810919374394163730472745693684674328913921966799757218067594280409667201640786207001833322871566339278159805750776127687576779515930075107281368555209972150874958051643008218099224208936757599749737541235942889698512241303622648703752015663913900398009986893485804032389630109011457927138212504435912150876456469187737215716159657853555289942625242147790942616739954513122060440016497124725928756208950777993069918825809465464548090428217709846028173725878641636131865241375039186409226919034885660542129833023197376400771925613715173408875605436888246792455114112315071462515110843381418756637972491840465550977134090880457008952358329663978892453427505214403789755150234433132486837400446724938249165630539367716142135923886704897573585748628095509368923513836253637551296916565012554374638190182607819865683390639498189755805359354555521167246604521119757928475748540026758057990191365265028019082835318827103531316145059661984354717408273139918986263951970827718685178459356936071807242464182736099870283032488908381280818701368897080611214084163664025947064458448286462673333226968072686761533603169345506544553361384645131935801551806070524524308821840312674561765557842715888840195668138694318057795232168842205099307132080489030413984960428419780548387785820219815089550763446434666319980306533988491125275389697339054480972259205894699241742618391715474503859914482914196440007081185592884598507031143618164291539123996164175300454346649566976800471716077704947538404022945111694502711050058516506791611299294116150805301125283463454176529233398769625210646687144407168698754609394914943234420123068678011031376965798725044256188547984295116094222584519552009100808629684721760866816294832057152404152912114817408939536958272118656727021260571742055350631724010283788041790782939328111674751462900271302777014539197528374909993739077264858973938366363304455023344169169884284987027367281685930043952888637886890859388022898359731951176197672694867333058078335070580530522193311876742373934183000350527004045535205340772683658526471737941215974688489455903077959054941380820533179587189140902235685566375345987851382213941864471483336786016853439072705542871554399306204362622316269939124502689578339761963405242198896150491213730256641623984661490542527558506735545403987653847897385538422343570671091894522651840005263288428353479681652772209770483385499851260991243457428521950805478484099989190492275210030441535522047958415345349761651325896649117802473038468246810029237057423147146887202019299137476481309256487233386356381859626052856153530650175143042611881378044313095559430809804335133258049227845791482096809810796747029524968095356405750540351503031164412806642093126133780255875214876280596236994802428664363007505840305873761126703447941)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1578658706054136996029419895606106241883338130468261859936959711955656334612142091,42789262097150500119826791773051450573668925233111096250210321,2170527499036589814467901999703596968978680904408765010178634190034970,696962762638974782824964164994150900832285,138424297637252608826082340920605526623883940981831664390520133628620171417864,2812866946585407775224814246153,27585225974511820179247453560248586,9817835170175732827109433073604876,115170384141,44214617548532536998367958494418294905372731021592,3981650504697387290,3723869932510838033847187839260,43204940494870398008804077117526120736,15744968640374217482894302666854972003862583595,84567300396,116241897773,4053699299419363639,195422674570613210536868808888359857923061295336973417285954801392654553061704,110873254217,77050321226,511825890785323432706120571497694991096141,43391765781041312338456198232527255566855439065396048174913889,305885389230775280165591395,137396408299465830804906770114369660721789988542823,297872083170281622079989796100977014552342254978005014142578366849,3733781915305984538622387296642,5296942208059664631142525230886770244399592139269375760785,18554916981897254793004451798469615983517800850,18376511022304555741844574881851185563831671189,23855266412467221066725335581225770402451730353213777226279176359222057370,23855266412467221066704376551486385559986884653704614259629108646539303332,309521760131528172884662693,2466271568035752169513573980583,3377255183991795019451439520168,85078462236196931347891602451451222444,11285532906956231637428958987756595660571417009,104448869186225084233251180307718301917404178006641371034242309124552244758460760936716761,104448869186225084233251180307718301917410024013190694645915133767403424191595982369462762,297868467510630207595201967325590928917828596715615112770848430591]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 18851511209740472779740463487767260314322059025366876809273658217717291890159472868026846202045492216946089679763059560762074780619637623004705059361421485999473849907285492702365005333031080270179625666106734642500668773795254829584036256960068188158350156781162193636390486788770775274283657551382095027897652325313602614602645043175470108766954675402967907997202611185236039486967984408259100647320264151121854126118844332189516306487450066787044145371954090403129542067029983569845961971760118236213781090904346521489025294681989351027244375028044542279432004677461755801812281070215859177105111194959292529485769593061586903439136166400086469653136953108857148987912174292148513008890239684655901610002223797145768599827273861802350877094782720495204684234427673992221107269107473608267562592053084383170557907858790154459787992976297505316778717449492233787429673152142426056714993263979339228536859312280080716819848693247578640866341381698692827354115950256913593682205904889526074408255693335495511959879472160897074902089807942992366496213458755844964551789432677508857514273617909983879586530477075946996200222212994650795825840705417102721382335992642427846911762629445228710546496376493967246279898764963417444502583795114527923625581062048353226264990356977542954744419991987384508235205492415668685611547669637582575690473359617305703160856948906794169016037607482033217385044991123188617003124070279380161976435576137252502562822869339070808275180045630944658786025048482300063968792671414184465328252802389791772753745800704673666056068653301200312640921790773261595056809374240010513885347986792801554480046907858772318854055860746046144010281327982473937185461513361152918052730128213390268875683178350068312918874073424575128729241356925150201255826376360603430626859525413912781142847585227359911361705147626906206939413819232293869087764543948801843448877089965780756885853484327363059446603635070883594707141062997811508801342212758580176013924534011339139379484844464062402846329774740062794922262053150965104618334664184373467784560373608540395783788478974709066513447277257686948439670005523354472340728580983267204887990514910470126107006210021353428426509000256114852514186629171029918352035587026884233745455086274469748699514627362573112874727729078430810085190505883811586471319449766658561727225236116269508136181441035241394587197240493835743249558668268607008511904737208785019842362604287436739363527570710000363485530239334267698740645431002897839795879077818974342570437083716438790949827660173680632814456569743465562075436331152030579633474833384223382395814021208036008238217628079149522311927935376503775206112376384593283616439835592917220256442115082964718749413466744122697510981229389628135664707572782522143806453514006147360747597113582250533472063245099632402410914263045428434515041189423918597173432292732)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30735436627801708185168860906752792347163100652774622190803545,2386991418316611182935186610795,4159745713460026236618599176812,4149842193145743194419406183021,39881383658228796870685496806610442863,128624811605354984672544481781511967047814637558385,11106990824445363494671626174796391288413035132,33588541916203553834712629387074177,9655298583894582734454872869575300,547622561389189,305894982708713084797328006,85078462236202976420017857306657692295,1990840929468521906697839024777,43204940494870398008804077117526121099,24849198876511748559964139370089557074563813396057569424043364180115987093,409776839759383295147562892951980947859595489009585423777603394205,245199664832196066754181695159491762881184303370013496367290653355,30505942512520507606339600282032812,20203716492392019095966614821051057,355472175770160893738597717560395428358516398698006232947147545276,4053730104537193149,18256308063624138000538945099700928,388074043542374220093332164,82219102192493999659364072259911539739536486701778,9635081746327066922024047902713458559727835868,64474454488311732681366376610561137376,1990840929468521906697839024866,6106150742760051676470359891590722543124451744311033338596,916773624223379566569970769128086159859745200865175404205298612072098048753625592334681250637,3289468965166634491901171447592962405625600937380770193495984922041174,2525703575124884535462131931991,13600283149938443165700289700037708256871843376453925695859036654698986687977727859573,36601799413621196594039,5397308512775579376821839516798633331923753850,28162482013108698515685057685670631496924643889659468424120655506194275204,261159709220025824889740165,295009779743183624014011270,20203419385573664785086009856531335,102285089672,85080734143383198393100473984323558285,309522645737434879845342094,4659349222482405841878995555032263821485009273547380890520,116241767321,3377206820907361338047855205275,21315086806888127017609948770119680407275337612100526949885332793785195422,646600121517064335081754271276288642151486507694726066,403192009143312752469834671657701283640490081079063312031265233850,2601937661976731841905482716230656862932180210473370483516296262982613,36678933057970212844806864451634594765116668388459892907409201766779057825776313247106261104921316908451051740147,1808404688204500367027385661031991933981278998900537728385663326708079213697965055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 82667467765683020540137033381333370072234713288207862051219654211335086875811812644207792444289469714939407900319982342118728263239248110428791211493236284884723650230780695057726380721851427431248272318250326256415004162000360311278246595325229658959869447280538216984664349848941449046010875744427628913610648420322173112873538443136515110728298147535352094126880871650023374634379938290064732754824539479715614518312074950879822030844263444568948431050015544514817316085593911322625404381315724787815156882707225144752870282322257819478016895880410886389297709301218958267996812754058266839998544524493036243180829575094851968917347107470153696284417453237540135757229793175153248648949874564880355675355160430929163755119704892274773160622683467316063316656307397266348613982781680276526113156290095789652997693407417674984310010242023476929787955479842939110135692476409213568864350869291345640571566415515092007907696657274103466424176090499836879304074374724913012303223424590175917777430049932779081070278290776854063665216200328227491503460130697332206260977266432378652068260397603712162242026814360371500683963079043937070145504109767120874021848641280692146126910462122417530973519498313334908028393728677476389625625284937850492767968682774489734493968990418227340384524311802488374023669371133493950403464373078221888578656852397363388994548349979142035575867740780975325323855359999904076565016526424461936439231916909465620267015582500931403422834754359190121107654955545380188410351550867464728025459146455067234252836173066389140471807628073986639392925802641989988352247937751063797499129967197832763312555321333279204928733498223242303042451916387024215673413370610679913054553911802980667632504573647876005415974098779883856706191121593052953130278160102502202971876589722452769821961541447439410036095282567129055811746951860205902807422134521625809784876470881890550826783638810712054134665741927573161686329889814590770376615023989644535210808016309867034923368052581323071650652705082492148009316482380922051402039510091635875728933455522875916328443045083481901003472053739630705675788649330451753587905649143811562898836235322554910066880135021196677887730519599902501017392611046004204601418756469517022589336218274585353307622842183796377698007412096254096932188334697336758848222972946336367895868117717066938615321539729863544904236181940420168453617008885545248258369676996440930146444083795756070933950365472179248630057824621586636336913443185122803327236670371501580973856736628989691833759736294722459993765331108351659905373693630541221282957521984485474951236298692158566139050355133440927181764446699484074206726466044319395367152846543815416432170155444643819820482319966827520790894456067278842958675034471368721040219203579054921532939603133418683639092696357887641189322896196761401215284992515015402362131686434749649188026907123712596786941)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [13114608503522656593273227126945943159823629645715551228647245700614556464347915623474,308309292032646041167404084,393664624663608,2079920626715974224237244030011,305885979526585640750292028,13660991552820497266566389552453694431179767975170279096287763998767990319093203213409,20771713123204816301605542233119842,1393962083753946938481796895512651570551907,17526111601279579430322238547598460,2139420336601042834547575659646,7209832271674580346489691377572677954187767914782840813853138426019186654074755260128504385412406,3963647210972452315808707099174189097499137251237911281694182678172265369113306446385783999628185374101478883,202660011499202901884875182325767804043076344781623127781847645571113326091764,24849198876512150735881815122968227532139671014519683518692376018602827263]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 67337043415115108896437511991046153202189635556597074072534468285200704128525272525393692922407240360741042456787489383946449156973040604157164653822745422687118618223979094291254135930325264003220159984053493916240750485921393022422840689613830484997746201021441196863919990115737930135504626002412176479883804965201750447511892249062250687907548856457358453569224791231567537696630948813691614018864482756682011978673757628558994305681773273084432059759334711516073648342382358021408788313271017781471837920593317392917712909294119247097838624873653098980510712445770766598598722201624896148108804518489689211126773044281614807522140278974837538415882088934345250422013260927083877298251188654647686803425725738712739339519370375353160388416935169841623874546804994651660494758511396110764003391422233843396871071590894153657271061161127565564181931511753357890199655334823777815032734808750739954166643302344191094756873932807290671454941878328540657542337971071540517116829918982296142768943712141459585326472460292155033747665790539739100741264062145168837683978945454329967335318689729089082421381261422890753603003089182219115118392692172910151319099324110753048245097264011818622579745299444748535646882854915523217702177315080744831711682226125211632250564450083700068614425255892916107535663335344597691435543646487401859153010938937342474261370939548963220850580861379769022299661454947928481386545086412791222680974551856244830608225404991214634005823900766265541122181477797526108693905677885079883244544593180896342552261507890612163079763752026592894520978669116310578278516586968398372415796379218909565484482067627891401982119472823978121323071940286831482684174813961922340358812164588411050650279654383364251581046192040288600283745091752688401270227895421438959885915044862168328485555297383316014814388899188153498637188285446856326076353246325420434331778969913509980429084096800366479687247376570408207948212966548104576983659679931460672282680700983668566098888591062134603572929447774459273749848607682735444428998339223209001448413520343073742643891610075963007346954518792190731171080321790043787050860989737346002603026735814565257639193678265760890671407278593760262600404992482520381836279335849175280211423502324168553889701687750173918174144676075642336252761807509548653633983088962344962698942370215251091917240510402934879503402571060724105344607359263087508412162451228421932076907601189545105317591551727375686131958927941346655832755484964042997573677432933334960442695692064487974062878503843628044475954741437193617767990044785691469623078045766019503791063401852294256895948408307059931966543654170862498354297780420159084909755691893412231280199623236488374290948707637943033517083704264587622514690813484253915737464402169874135978921661433592)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [85075865770822368599975559560033869355,85078462236198140273711217080625929772,89160878097989621955873722949993244981464033009268,4110115690790947402684741459574,268405146561409287078223580,327668424646366,9991888167155748817361935656452318792168120036,556420265090789,85080409288095339661941498308821917414,5149762755124696458109863408378320013276704518056945524459,353813612658920503650150214874952483427659428385749776694828506872,4053730089504808697,10385792148216774822712206363860734,15255065550300759433314986623613685945437200132,111409929993,80425352865410923026498103261363052300,102681597018764892668892988883378876855114051231520,83083808856980755362601536536185282337,82219102154352463607275593171070841758973279477544,309522350427347328490184489,1225160094902656701037130306925262658477871,305885979526554850129714992,203564637182889454096506513596184399856542192232543606862864616456636563070793,2812866964737057993547611250506,646599387956014178607503746195984622635181654176833355,730408836828167566109301967579933023911963176477007696,30505982130228542017157719531495251,3783299521305176830838654836564,673538884848477163268113016315054440083053513666076538,58492928645972421558100986090490568571,2535602259293131199588933607292,1667601506366074039126439433590794457009589840692591911224806725634492707013009304,111910721280103900196823476602257513065237418690577752582950689891209938008337259115618225,1667599697114612306194418930920259077110642649342252528717735344392993838643585023]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2510554893924664406198435042030086510812761825500540925191865339866701248562939407510352257389721253184503932489377846758424712610441693498141995470440454560191410588598780742983493338342216202285869243354966349950481339708295154731484632158639590363317359026976688210444955267596590858451370731891677001858551499054924708874609346503017939360043814955744882130914096254175839876121864631044569182775545007799242683335740979646997304313068881728877075708535489716629629397417235625496332910188771181105148411660780042036131842744105971192795344996440404038376167985058302599963684959571401825021704168356589647434810333261498636509145134081058451541273498996719656725227668936623146738067245008318028272219573185562730456138949158116153401013958142098020408435931844265223288757751259827815424416195839680240020963013996496345065461716134065815812100798030480577979365483761144778485495564661590057889206747516322461443257467735981889202445255336133256963561132363059174660683424496791159914248601489258626780541204974778922593321832878743710897151610773504534624708653322622395665536552924149921981129370280434084576462967858546144240722406610393469115135097116758981977516586804117772004541196269783050092917622842843107330991378721313164450520492661090157632160636780505065751090261270466986753713338533905149993090409556819232559882667113566982957410715875008112002083287872848156293641499009281345612632943578329509647516242920801699612465578062645439596249070987541784954286732021320356300844354945434971653190925032174233575385539180917201816680718439877431337317342154379358510216332038021546629772253264733490450113108086499194757213315425640207716966923345764035587758834955979700314099832684265239645683140463228944981762107603350690625954316704513848222511868168542333814704011238216088447893485760797177300391086270291661997329781518469651520962997459276649380411752899197375220131299190249374781074303155131678651563099918453541251154436904155756327647990867721716982289287966358191216342100247612523930404681799710872046745346173733256396254337982132564453949164617491771501681211751148598858151050257298988892515339635367280480155124261470450149604783810387171311452460947885690200815355018320226818914147835206928566864926589829586847573439270927605318666724170210214255117678365393792124322686539242658777779700577298010295128125282995330497087380956382524442317146009789507943582251994972402032840546144772882402810409262621151071670149572635091198548879590617244429369927864742339810851924242266658213842224349437507443472398952407072144719215767629165901435867584755306706121602404252594083406893317911202864560192017319770489836877853988604133689325558078061907745794520313462005943227733964819374842116825480259240905909852113093255901888181277294927453901618568831377620189735159908474122736187132685766065851771874362164539431933521492782572258140)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [13660976718762904012338095252104721123721243472048314436399980125095518726380306341892,455773889440793453876879365,309522350427347330101256198,3050424504443899282153278152711,658851136975565636971691910924628455464979,23043313114142156444537213973569560,116242685977,670522342837325863494088473302210593328801719765311520,2466237715898202841750119161890,113020543022,195421348626461922471651724448322289069201185098368776560554494677488218022019,2911930968896046067171200636431224181556445275646695196523947167490301,2505892906979944852955986403582,81851094935836490208416775610438162247860232003839,15659604967093457588579049094684929,854888341061520011152530276493108466819335,528176061775805916302382170417901932781833,229719520333741153487626506,2505856629907692962595205685515,2178993308330280545306609066252,124235712914115832343592183207896148540692441473296,7003277990314707720658174286629980752826736928,3496049064678757844438171132193,64474616915991932551652431732943757616,628619994813569410913279474578122854447455074192597298,2783002856490740222604595634484,166173702545806718897714114393339371842,308313424553731295431008580,18256308063624137442074996703797583,696978715159706898119611463301403809292631,61149356139072222536005628371969384792,35274264416836689207641,409775835177882398937414225710051823543652133237741787215038914920,165506411576917374084186690055894606188,2505891698054791874441326797165,115168158062,3763492480381408725488492257648,2535602259293131225977212674417,2466273990020489103136084238706,5517624559100597844890418671166643060465605483472284688760,13660880339036502206249502024980796007727182659644791663449815114561211481757690765766,46772379218331478655041950381587725221692344508874,12533715764336686881367288169425427923537895888,15118215543705755845422954424783191635036457557695448162667710806228290625781438489049,5709518945555007773949687925516261290496369114,11107099720120176975757126215014334220005679586,8311326890764898800528036141799636150920902314351870438890661464420429967949047651875251147907566,3356881996473694212878874903126163405182336733357170638053098662797823]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 195769209496712239415734573324385478947942431634669332367532007516406121534675026502942019734163961916892013990958322717997138719652357697933841071779342554414502318221993957507048411254189315825828329400654102789854147858472886816292489896109892811936310636266561182461215997235389022388775904597413099706649678661483597085709313551804806027729313767420761277107735109227266331187115373387367537233702239994919984288847167291361497457884045572578124968111367006557523616205400425944561021705849143852719734795173498344965668987143891083186158333511850838531583088979191539473513178226737770292896586343740234593219169909665947229223646673088624162809653660893494761392379719211508261272880650349617519226335617624066941390039772402138348944484486785654831775400072304706164759100081975524587464925752276575727477975427314542948182087152219034404550369270586730061739246243301608904165836408440086606524056959345234493235216506678171724039672908615973807955124849781405063017301092740877813420199774687814109068146863196645302278145731418915540324145691090646827800663507133968158860727938689132855666881218153745275181152960164189881742495859387777079078211099757316289720340268577065720241332599415006135709006511803613243242901466400994172961880771168296849035426163965073088501791797133212774114444237021304666253401860671187699492206238887901713711616795496071252923252400804159377958408035572747801299603874393302206962385571874970739746924269470778743606412591572827974313801531739673005478522506671999445100922791211623367811673096797839252655786771381137338603370567046637519033535041960400588582761215328377991078618328558235541656203244056225319808763603993242968751633925278146628339430448262150727132164057702317653294802743946630436958729037530464267017497698164596874556354270586374992185301029344857578112453790843117539037736286863673444051059844700590891429122311309451263993434891626418543207181536639857476525655713812864944025691524209410559580985989734061411041884483686497323055617079273387585422327740101925518222561978701723482342206047337531404460822632864169259966726187210017654242333498756135196768419837922449611316285715555875152573999714039526197243279098937815878897855991437171457608766314355673464444720937709778100928427594493459167452189149557399627864473965185468520096810762313507012062496500264292995088183481119483582236697153346320617777632714007777325891288007407901564936815041517585906761385735901508547461737279800914665703051522224896937431885154749326723685071135682908930894685205870672639953067457341117407882387210853355910167422587692383473054092489663852124426142731551394119480492430784505179104773446156623161960662295807278254076577133594450588207143312357766570688492054023730553923334620907487908944190286981172767289490326571755546966796828187300400202872278591846658811137628907662931457813515584140113985524134025595894808551786070564045681419972007251767492293)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [696978715159736631650144885105955707691570,5397411966592114127473592854693651684113654323,2783000438343953083767235945034,224372021893881589261453677409097783870098304120039696964906095739931059692179,696978713618332922894503631139159767917214,295010370147111160102134444,1355834504271156998068271116059508834050738,1355848462382493110697730643467762588066487,2505891698350282099383929152184,50021243533829708996895459078256014497271934237011756953772762,35569466286038946718428,3773371812585659403318149391071,3356868829422804477766378747293859575070989473394436547684821837161193,30132834861204586831840625122124856371217274530106074877567925,1156205738727786875539467710047066256782061775089121018177029694266197091075630058,640579460347642477525288420674654010163522758941058028,355471171433991003732768931180861717139505051794173551403720123391]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1893849852463867902202923351592385738726201981624748835343916002185486388493574996985297530475335676933030872414973854171500736004356801407775006003531621235547907360921602322424310878996724018243116280619924805665458238702453752930951999844164928039718776168187042215431257775944727541389389501431737410708502959643534570456803567552225514025448278878940005737954660678010768202747583861913757804605325032462586111524749106671301560033230082473723268370498437148431807466861888720201499786564609909085744337007645862619689053273224301659969509500703480265378463943617576313783088980930813451128753843697258605363596310864032218220764573769710001837510860639874522231405617169650500329221149685290436343970204600407165162913656055497646128639323132947680397119708778433269561189331519455720203398022793465665701108033641696726816580423982143697132864600938657510874619555874233107800573391456604967327510706865977694855171124651742168567555146375511970568648444644590629073288221294817236351862846077977446026173005624524756598885727715826224199758674505854109989652279028391003702639568103864497664526649379804721556302049460863368918304687241972223759132237522893572292090397354300666910564711671583982470106120529839004578541100259204925544168778076853807998320506021802114796347602526904571547684996722695198279207227490492488503842363753138344453811341686661128860511804554490983847503516086909888498816651143904753990945372930284038667864182928755586894142721564607962659203253703763883496255594813135038470613283331417559563705353079084422151699038150237286672788256916496183057551128518704495920361948186312629190082655282632280747368968315736682389366896529375932415263904429475635379520073387889537625419714873724628607055786924783365641542767313764732740791816832854683728802972450489976426402508165946621718249366236503506222911034460101298651666460294468993087738563604682362958085998231665928968553524499272532239392914878187501546759622283418451623955603702109957208468909274807881195679651837181856824136469212299785898755012300447434123660778258674619596937910020918430731204765927324267298063913899547458491946426253197326210531820668729082570423603432536594962346604374554201279993987713531138080255585003379242056917845633309285066110360044921065533969357776039550916915153334610022606429801370545907542490571878623878435544745648390427311176843347802877353833510686892897868377430422837425670975782191699164537570714546538334053664566175515360300970055172108847426610469591131482498682147024566879839915457545300396490832949214326300582059626385189396482097769438971656447631051191134871374565529705802311638131294613282057432334805672631344116276507035995168218895997588413749120030255516723485273887563361833695071043585213043678348597020758718335628314941949)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2746531348519165428835890728057573925968396678709215667259,12668217218895977696164887063205692574668301377,246855415556812377859345996966392757104676124563807045338611983465,2822658041669001642297349121130,5272233687963763423402454316694467913367372061165629088877,28558900526089675608296515823445122,28558890615315806407566541582214275,5223298595843566909157872245292767410844890266669100180612,153468778915926692635164436993195413394882715591832,2535573241236033216411201971353,2228558066273594718585722774682,4070614040667678711781740520605,104450083465459414244252608600304461043062067526169774686914971752903275183186326810141910,37783417958417406108888,301054408679120595897033947,45198099753389030289984308064023094651805883592846432541222127,646599390632103571194320622234747802113519118306387191,189993594551315677722098630410683007998262571731115986576637101931976762729751,696978715159825771800767841024046118479128,1203380024952541197647945583918601238226205,1148890979368570627246405889747279896257828,42186513199007738012716960768879830610330741637820003434243367,2912005018008201776932253202190203620848258255045207551033461784749382,19658330649767849610195000781481285019622334354791263547312040068925138251,80426164181598483535150519161618834764,42185973751597887160077751101282834089289264968882945262232909,225275653739574183996221209437897664920928432164701919660378834625900554364252,3356868829422804483754516063217167806980610824285564702571181246129516,6106135773692274974727086013014491223401948472205699065205,3356868831231688735238457480320697163241145911187006631604207821137287,1489690574455090806964499556429915987285322895169497873204485606395527850572948979,68085655643600961191338534291326568089467261363246601174080804865676036623921675589493245749368333823]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1762560843349092259187182539783544848741316672196329719862754174203786572013417829890895463330066109361802477833799457182676774594934081675298404190392368560857848548203498253409896254165041217754580917904113647593944614890285777377545307983654078682812078837004979068532667096912976721793399638633438450513446861780396426843230563387137577105701912134779552160526969058851426781998327343699325163331345964440241504032413508569049966599643467829704163531829114027513441682673103147856764833785419476342773294622020256149967759767294559757022451838461466676138873939156687442787579838828646120717567840634869702681714909061516071971065828623855376533458459026739469049705726589331398840906194573233740385320617258927002463676416115834200622725928123032299844125442266340221628337828718506638645975221571376867686200584123588296302732643186429759218000326712483407794198688233693759156771722484263376948919601097497549145864073550537035767479605138926872833913165956004284256889781443607953809355696829605883822578591721835299168226473596513825709314171258098616558933533368490107114919936473085416093936685108793454782559855218438487317039286169106313178346167224505945046732727398650001388694535410227196012386292878190170446868871195209465449885946919282793109407880295932674562417511519106682287165666684407457531744690804983720145768675449940419797657339407623396450569751558503894294057394717638525767908328897488997336671013336560896405082136545141657481210389397503994028718108428531089994696996051450622021747809744973179875875960802384433638755202065848375120294013869581871428318294665769100445849877704743886903749545411624401276144212805017261124638073930978031104125759846209658042073311276262253029228857038904306262430359128146254132764941392351321906475725050828076342166506347182673340154905306055779800976018801320370956249152956840258439417654159491106213096133398513869981918490350677201316904884108635210254697233120580369480614060081835075371086066522493772890429092624745669789742767138317131869959214947669700404844958585182245480503494784849474778393429418986348032187471589761341877412633108901116702125789280598331847122085580175045721015076070068686276244390260720338135432495005248515631247496269293069325009112753947540309993688226324495370604937658439468412737681384017789159086839128098198747454745492747092729453454768995657890467551269770808042969106090158932897654421640355444322419169230008000709683954784772729152390956377540408178366363871111962691917353227037107150486918187674278533689855789841035076032691288765703287263687454943736855516274778338667769677606328682933405890413461383183571610396714855250145145913117640924913428802006315574297481691460986625643492284394468416519413237910729432316719809853355112539592896276007679245697005877576605672335164197435286183339141352388560553657402718)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3531204996095012710593768744246702199624709744960838215292,20771544739177414800245473228105343,7847227307572777156875972429367208156514688460437712152209,2466248598445738116050577991315,4630248034129553044,2466248599036051936410014197397,20431339713999105425174209945233851235573410199279953342708675198300071575,3855518929074497178,1176158104351267937225403544191090550908585,101209515690,61523636462724291399048676950074767680685030525205632023645711747391364441204576306458816569976170186,107434569318802482839145308342963117006419727966989349620315545383466403577207383367493336,11106778446367742500895771396593903706864756442,43392476921829632833875131566439075205292442763277118508508893,409775835202420286524904670726090240152731905670543562418062632680,43391079190109909200448365144219631495850685183772228564952823,140245480879952466342168472090707633912,5517346150706395695378388786807257365204095881446802466553,4125695326173931258,50021243390157886799173428704618992546269777805203960433616643,3367302095947641991225313732356,2466237713389445674113899210502,2466248598445702087253022091016,4100212171067032228439365920521,370281917996879651430370842960261426566619325737771203353735997211,2535573240645593200704199010076,128285431239443295781565647435125499695,18256308055159443653868521228511026,9220516915199102320636307003103454759391935595938707187519,3723878398533872664338930378560,22717170371062338806881139238250305,4017683700299802485,2139420337929748923379275769720,3260977809439729531,78433863750121253229365445259921336188,80427868003075456252084547428352141181,658865094681134689895133317838673648691072,54446333413431761558496597556983573950013584844680,2139420337929586730020476233609,2912005017003767404584511465746439825025117688528622822641837021734828,309521760131561166825891758,3138904102412898656251250532858979309158784762307140003759,115708176304,2822658050524411645567264466865,261158970269176840963729330,170161387157154585189711884206973069235,2278068411781136887206225061814,50021243533840305374469639371576068481329743455169931779647424,409775834343965333179997508055831266021909879668640411374290610130,1355828523638107132124878572594401634297812,2060181287704392399250813888471,225276647793320125447653879143659773011773713969692754072995371432868206749692,3377211657200935615718815574015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 149734339150439927742714641151289737064520574123905452585002219962440476822081183338400755223731634632250176917958841453814017371674285988527352746799089594186707589863343230553126003640465709015194449806438642075144834486523460989878085384024929985407488594520674175228798904463385921267690203766202921441895744872805533547510800731883396199730827865941011532198214978931273306261676024856352245301343036145002313860352073270361425710440304786764505836712161898251980492081042704485117593100241720785135899463698864415213547507539273202479537058124685421927938435128967133290822346523375847492051170485888152222596785230982721412298041767846466565786076906140277872854556872794438119883696514378149038879419251442384211361142686658921514239911885095633245290666480458715391806398804477232076715208625482846173206903597071586613925404355378744704740587259699522217025610858879220681846579071943553673621202447774494198238283495080642411848309065941985722529755095731290973731632010390388990976581212918396502940039094568167825182172800845255022937603248292828559620851121813738481434102106659066831632484451692966687655026770928118173713113150943915526929772711778821739196396708000756558546479563143875756599820967454226111903278042375468647181426251828499192656951512976898797485551305667347034000902496087725123934762266232748535587822213812727563100046483602686603059373189221396950905187642858301237022330436394630272821707251013868147050535240065718722226758451691874099894181759361808102447891452315534592217982836856562038604317872258796884974530091449868277876479782448563124261994699315130187720351156003658454595703931712023029167015246267488130760045802091722949310820151034559051392733710893656182168197870076782460199741462628714055392404803715635868469927497957821855754330759715600388192758458553446517045048658115815591483827224141785752572357650686119133985264869344385442213530287277538095274261359249768568497134475466511849487497290398370191394270925909770835369433654063247436580626817810326769492909898953584044620124339611664932833573793172439830355597683339090722523498138996983540006748039280445624544342956092595727454890211767473396290861929840951480489594205836473339509303963688686449795986664529444168489525169956035597126782798742382056724755293162965925867289942656470021170507143436003575330240492345242681369612840013064995142348566085735713499437728821332209816557571072307195382907559801364850547290483779897408863333850754029444375214449885982707599327834256133748393970670110893388340108456165199823976214821340608347549455766036650516499418305711361898999380711936490078662367233716547151233085808678497811152247043305655418721821353456903631489861331278832610577697299776647166621822560110277748806182856341453174504364774520990863408543360084925747380752745452147044230320050413621178861391962363963358578425873315267330671773117382740250679842255072698861676736570122029967371407793593341)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [23855145099294862578356314638480933167309463190738747312901573979977066576,3763492480381354750471275685969,2535573240645719407059767666770,18256308055154573695497837899458645,696959437215928667055878524734971201333338,2228553230421985696149980948575,696981374102783336584288512231770889922657,3724005336778040008708385941670,2466248598445701970702373595307,203564637007569168826786387330734454053169380077112977598928220956369497663987,5296933206669608390130338323956056114736908967441739426293,75732252283899285723341941308254287511036461013630961521666559]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3385422964693568729734713451974566585148269210597823008734697749452507937006359011250634345105683661250870171063681316139920698170701903191953162627416597554405937866193972438401554374791185416592112245757810580131473115541467435157966218972098114462079183104765095041778008691500226697833532884385044634518126314584258128094302257404794128066469455799017495691781992024861579340853710098931932693684664875361416875912576886584987575622802797096328542113687937854611213503316118160895084441187166099547728771670429694453205705987052526713333958279103684999228378681242940035609997952107406462541033806215765189249114515142288493233480269546432811586322169156203311237166610046915321044068013996356055762309597987881646531676658169814569945053789314939284218526405368454940871566212925296052462417074573601344623889502882486156602792650175149362476263787522046892820753212456989149954853723887615784855349949738115103906026141092630248280917877848662803664855646176337255469263608725421110896681925534316921495389168089586735160043509285219644736991779483134504721039829760079287406237768054605952457265560247435272690972028259016192804084375430975547145435590881277178261633465552249309029468302067519841203870433339898822907744943971148606860061652497977713045142260399912356096666133697067948735889918514445919305612008225527864313289147975690420603730127069461751682204668080673138969022999026681213382981330863125131253926834272325425135482756364597680502035062132137494466312235005342342390296735916438925955773376781469664343840695801607927130652818582568174702054546925546336130737519069241889770013874757287111570946400376987930635454964625515634031436482811430024519618799569227014489438328687745219514608187612288864257348955338210812797466304095816476362943812256408347104531452690881559453273160714870924168891281095731746486208554041543258553540627251935925162458805759692805701166011968937704726656963168710960371967773426513004223999815182326776432208884289496503713374108542292030819101111451004925332240278368966111208158603522304505415615843535458526733932647161905989356616203562798825647232130127988577775464484275451809130127941229753930270563629360733179396111327313834419902808505382529703613653006984930708262063950194368577179847958724259885265883591921062766734140061351147140070081945782581044404825109184919345503406733964983195315032363312703325571734154157069398287997431374488766236250258041547020997921222438099558641325872904766762302789268746499507136404527915022542888048818474843516940738836330371042319884110179120816209674851889261884388131767206639789621688740678878054430900236075097831987494885877325037324141909563033950237759574149617861567540772238233639228647268172614524189053581406634336185181458967907007189080578713913878092797411880071616206763497840942400042433894948027625286878650037)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [76513323528,538817876077065,628620725876609398846064231455205559959739484718377570,4305911890047117926,64474616915991933142380636037341391467,4630261234711538284,3405119383649790573,14686049306118177408229581032958575,3050432971794649077610860653168,13114141580963763209153923126739790149806294735181393259425286293079492333098999393160,43391079178132535944630369985499549291187430384534212367920022,2911926031981497924709146637834732867823700394732945701291699831450552,195421238238963584431006998608500354782079553013041709332918360768295624551382,13114571406627097714996834267630342375814114616240956418000460419297620246493816728565,107434568926017620761058517688683892204578578831939244601337909474015199505530060844346367]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 16114807268432052866255312111436379204396137849937452593135770011387935553156625824565789317621095952867538968453794416390489119616180164912880574305540959142995971968486207143716435240053890485986664076904570026294920495678876695178116957201296039429120653722543931673896681021785843365085863187727484141365398394652773763215944995036272830332561189929797715597317528069056236208161191710671042239812005038641605436610930759672788636829377327420772492654564260263263503330778714933495038886818010653865148736750941569650420655553851998596504839917625484679884807253798266470561966349900270926888678891073386212117307111234091975693580209496911589540075944897687919620563474450324303860383071564420745704378350371934798494576346251867944228203158261459973388139824376066763819173015868337861215236523508532164433929498045646991895514600034650345028667288983833296638444562422366505496816004819825878979776224660128552582638149267396375255694586619450867687161036222968784946785866184531339689014773374982899870820541272834291756892181364326611932476552022922196333217050596827483379949082749196253500825835492838676628994145534712776778251863240006426024434288236039978513418557147239164546337085852905306986258587803472740530560164435578930214937027432856099007225747606102999848924886227567557021285135799369119240858339249821783333103603896023679647399644803403033192276603319462148445846608207089963086963482181234782727299466041074253699216241859120630279682870069375055852163215754498780365211517391585633664994829322833242374912798214157783651754155909052236977140700394822562647070115283035304303691931744996659661189193578809081421640838066441456599923455634530109481671463075658457830342509405015738175485528353033931184930219156613355396866121621780778188341093952886543660635700157114758319850716403081309819705206639621805553462390673976246520191248993303015586147907046693698583977032201420621390112227119495373287391760394960961905663120959267931366970848229823346440043234057103775825077366956905319204584571499628092455828595914016057603548333368772065142047799200698531945888723008137576501982222383717447691580770793891855217147505844665140005822470782932114585506584951651627964526122979865455563381552015790212391563730475076693689307057945250534451378057960994090623217864436907898337329317951955493464765392210984664488738630098273799215944884958625902603442081313351395581290891508797625655010407378275352667725969931816851575780286839688769615642831767462872137159717750546582904883279554397844853075056386954972495709944440150433854247705708151762459482119475699180544882944550767631179554757157980107181122247829158622273257738584865424733672060001733167414546845188131113171001243847294614589881117939915352376227110786749809206445788069395998015324389241945350903502457418076392684188081547300238803759023864)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5296639859172516675422584519523858379153497213716347923627,696978712888096815043700384670390925536514,297872083170281622079989796140854016853530033827351099873142549799,4486062470865825064,551988664085802,4928840929364703349416581233007784175084999824392283401669,309522350535479910310227399,305886717450398385488670153,9679356526429921723877484075679481488378047968,368636613938844415808341247779514143861402159752429435446505123327]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18900321634289045345330134166791633672155123270491582082518040111260454195518972857983152160231573193138364226095550776373653634370474076403796107500116053867370953281699922959387008220455372877922905674657415057637475180468607547819866712648816683077096636788898355352334125731412934825875236560292491995297083989651574479792952975122647436886012327633026814652778274032836544855645119266841253118192485611029778396674488820897449760640696915509259641355672764480757351704601130704570067390929323849698857861760861377583602447676309541092776201795747207618796748363356134606327799492409977237399427833821513997533911714541057042262485951753561496953287335978330637585689974352559770962686151404899357564717391480222414527260534747776208895398451651090643537755118261092462649777099426558510912239642577571587125754575575131117431740224482776840981518190676408731600049262276975431383205135435829960668496907458395541418388023797633421800316865794290337422509955314293962864556300214896517973452932065747471533116432434345231716053775703938668918578268776848293830882086140849054646964778714205165556211926514947355003996783720187321320692749075770678197774911126490694868853792156206731462597569561405724395676666147121164154714879402245405347668591642590661771108540815640214249193371407594737711382427613614720054578641720896523752878490752200196945845262022981987213740990653875343787493440136624781800645582751215637923602397121282330119013830532965019521015464017234829640919781307837788194995797078956915990625953247477474094400709133288518305763532915225932067965188205924177496895246056029288022597542119046409046374317499522240369579030128548062997560260050246804685101214657695791424770635128826265299799807635200694012722945004261716933506287478650352390843219685083893344163860832962578073988379418001163374599089602015094182191408756570780261231634818513050497863661709930202463446925204775493368101405972505680380154846480219311329460253665583405500102915363140771492611397783659097127850746137132988234130940698862457045891238825786701344080871327601655610453786751796476802988788445844148797421530095187102580276301567104699475376681016596457691557794001725155952479911350710035788769251016118993148022926196490743328313738157437556337478347628854061754908306452671040698859287111970789373075782555656781441993955854342677188666752236063781807077239209520224647502668165497041605672511620036661448698423994696087351854229921578311820743069864906638779599348847307702998760338318644822635020410972005336040108620738180633461593217351355816047680039575289086888716342362979519862077123430487044822040387041570424815040435210276053046671770284166478307912942126653938217063556733413928051369125675582709198871109324476833766063092470616650557055148769210428902197429860)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20771713123205406849617474164928013,9220166701406193881372265095791792052451241024975831576091,3405132584231775772,335269940004780936137193692389840567134807449818803920,272040189260608449105833681,272040189170404508719328978,301054408372735060392062688,2047364698541441415170712255066095569481442,205376111140952779020607747143664021224,43391079190109909200622589716083151989143932982757500532207351,35274390528624593088248,2535609512109908829257280139004,85080409565408419409273415886410100477,3723878398533872664343494799102,85080409565408419114035370538346458879,3763604910925408868345191477011,2535592584787124932802786144020,4129922732009773215860739911446,3773395996563116707419159277335,276875892503038181134446361,261149819783343572013723424,195420465243364511543771605662149763646475367892380500907195760296178741325731,85080409585204574687299987454724550580,85080409585204574687299987454724550585,370281917432846443411709653352695685804585948926680481894853390315,111910842696947662670113090406767562739149598342931067086170509852517369650724940613562361,298640689741153570307321850,272040188053505202720518143]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 139631792611143525337255987082448933518000722270080074023163833147000653348510462026526280808228366109944954671790314217156294395319362031822272155656663933934077042919239361254708907990452707016125705110569377649581479710433164212202832375324647610616997625333552632457005162026530827905209272419796512013246297157298402421427174400265483348104645204620406899284688958872958212747195779350483352394035434158832616441663253577367667755505403192523041763415971041870726694865581629519798638042167485761156473490871964647159655031880005452966597129172649093504794606506803603245528351169685000673506726413363059572886526037859705261348933891490059861104206595190786763575883739807212515046070226970804730874401051687483028237223288835102297662555433178649104969386221029510668773744519938497062969130411150303851026982427010421997413983147943010118567936583480488142116685505282570421449449817494625953891788246189965400917699114003892438468965031172005796418596155584003143821054745058245135912596668293424911099550626883701974905955128843881468893953581544725466473562193357349678446917357018843263311662071479365587842830933982918482912353066574953652071441582636424406885644099156160580158078675212628026585104234011127599127221518944345944097629168133320462355124824806484373677604271008500350138445472594397200136867659123996094714146322851738368113999160712644187051099599371609386198018354194916051462356547919283793974448036230130473817464719825886178309705452524768117535780778738614929595142661374024998123695717480148878758970463273946779778371945551482722310568138123401290691476301308236857662038311304825385123963724038148389264694112593739299772097110548920696601705658217734767226159804662155031019705651939992032524252405422336381205704295387467358811545347525226696316029732685532711589733852526703165967289352533530744619240083404155811994306706587331455368816776806280820317998249359729916110940945948376636010591975370223268222139312518655560038261637517367921823367501997028822469636592878368982231457573669825347036844523930669123188754630386657071858443371581115501874096631976280800734374910050046220669422879328411893558017601991856260530227921165310776625896788536726405532413041776379343603512674367201514805688724757052193859165926204603397323532676667294035075272674027191521743028118721022037143791499733713738445790009666361162616576414469900483707697473872952857682066012915554407760275715068165887553089055123138212773210867006842457569644312369136588734374410707984323653157639144820926633571783314543453284518929636222764959097804662492077543373073072234716669782520767113171946530266380965576715259838383586240328441561851501800653178312307593578514823703138654649368009718214882368456684141591549347402441944402585602623074872659101832618389729231950415079127065467159312067292996816089376601716959747069)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [76512669697,500940842727612975655387475453718418337795,261158970233148043407831175,464033369698453,3405119387944759593,4129922732009881355036944904491,23855333891324536746637619201542240848542141438633270001314406052238078261,32470161110855148253494,27585275527173273471049207911166263,3367343204000643734258934493496,23854498049050693969344450146237089448770777213807792863387091739693199842,103776251315868329384338292603204359471398482751972,6106108829813286129246451903668719293266917748903699427838,409775835202420289083246176244381535125250163261071400530972520959]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 18329331736664446559899373826607779536201705071033000432503594923427772113576613480126757973170262152759484613487237053165626173234120384870468150093975413255885619829091023192875274743657604417899026947754855629562440500008951140494306201823167369519158248385731975195081053862670976466452591011423858914247603615629613796760266486544849588060484761526176484688630899786735056783134264482468146044898584744318219788840943988924941742817963914232161026562392298651281782996974222247040182331822635998307982190261478526178810943659794470480824838192739684884849375158215931687839104258814504112592137024310831351204195981280691026121299313901143955835999468195346848043814046074898660290640070777167612337913586934388651931318394980604544621308978137070193753929104002809492160459542584387798378232075946832241864567790922037182048180081893857389390940107496788835656138476319238638429223994709535470501268380501348793690059889660941921641435291186692756924980068782709851629045790691760321520383945333885827374362170541047151555342003861487649798900182997598252621353237656777770634646024534027857044682085800778840562111978641404272681707133994645665578664376184232370896737044300320929674735820015543017982890538296855246197478548299524239284217301400788152443790424311692811970742928994035053734470241098802769906152494672048838137730809655299123969907193335257480218843694237824698987614890492559627084811772667604761543756093891331164728577216216572327505637537949262261699886151594228101984233000770268629398893097801037006927738209968016853863632321398015485669926821572348919896935837873057620375991581569411207867573248516016481463134175707310766554430195313441712991961711663196810457853119402347645575228197654554040614461739009642847132363893120851047798946862163515734702360323878439395653427530426079075325889501815851656917092602620750722893048719856357675860995395318285806029297814436132919968779072904695571705665627467080510582208435496769870089539633616117171431113810235362658228870602133863504682895352640105570346871291385318927061090300127933807575000146532307904289042337878440184635119850605738798346406254869048964442409182154717100449568067722780718455935417406697157190661430596523477207296857195427361944278384258723145178704596513075441605526944585567180187077358720267715956545898904783951722241235253856842167154583452687224959766502228894335681346760052338539154885194661460468186774990176801521578640036367761851061424671452572359178301799058059560309807805847093438800109701104194679815281915255482914637302491720298212769594816353420229793669218177331981151881731312322689141182503349877170887948217513297265138740780466206951144274411325675599433021189651766768763592258635408074131637210785036132458459211720454499419767392140334512172009832679793841648646887582)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1509921582297623007810172510864587192491056129182705516271333464519182,3783299521305050677263940039183,305894982708768070848754238,253902021312825652406760005,3763492480380868238557358764615,17931789507548154728430298143437385,464033369764433,261150115777978264850510419,227301668694507496554771097,16949922188047217948074878024024687517584208605,252578308395567444243251493329087115999,2911926031378037825891205249309950201791703705700490828550071260459888,2062681122715649620041873212802649525236915933785334137639179309462391,2228558066273594718585722778493,305890112173789270858412936,253902021276796855387796361,13363290848967825196051603330753955440189746931233848254298049596818109327,224371027395357405041825099218508218637506348909707330203583481918091797115877,43392550568412713529972286512999469178407096253504772339545077,1600902550082018502603154619055968030053674963662562718399198402975033015518016511]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 27474815005881945454113289356570684108478465902923617365117210089026121516632282828547371693641915972875264885558802377743668652798844701510927127278671186849734798914908312853515396295332935774841722347371885457907286355479929515934519790730729317439547254247295720716374454392547269275929832768537452963365656213942092826090941700653499938464555873201890533772133846183794749913016414681930460393080692989178175768526664805624349134723223539980585984310562772255246213127272157985605086583457053796511789270486469295990048148844016237828810206222772380251503871366564469639992843387045599075344506357987181442714694763573783306389628500934659569949224216708668334603323123297732343100608913673864725027184148945659301717980165242833931930449615635970169394274250446636386504332955201469498871084242876961975775452354555083705452184817347355020837870547677102886063217543709180599825209498876692156067339769347428594353559087929666694422263402691546242488985313716231806372506688899910799725750397000959140881142747055482190812570443201670750417481038217562545585828215299346122595781493325274955910339493268239076721802881702059436591422881377555021436678925168004182745647655401822673876281385397628929552190009878341021371646662225440915377490620844275554162309869217832974291175877079880877686213472221131052694341815037024546548288747700824639120502439012497038481332886896965527458625609664562996732203552407378733268277335023278607657657373672559293997506570199997062806006995885332023615699140347267289598701433293047040831767944390957716863433974427739336644943719295525532406190168482666068321190367836704605579314365850111734225561724340073411212786080069035914890058011450598752398904611339336643565666354366069115513593206549525389881554416814409069639341118682101828039787328640282698588005465440766957456770620269296669339317900398297434244576059907289384796969679197272570136143933257370104763681528933399073968233298935677767377071391952684050124298484107349702005793999751001085429124743362727268477028511890765305423370170763835737914290982876463984413535008604047843286021949280664095066073164442288539592774775689122235984050058999842224772602020466625473309719508656836993013484601704924187529477585751948616318548904089757701676212815275936347439714030967180030946103159607744082232366304409876432908753549076077346555640213889840094165024937838199280437990793473626694430950843025715382583341193509978141054000448265583262652869191716585062580034519550383863842395152602135063356712848333545645274303998844078825167828210305137780441952928026915833794849445555917841379802023220468598184846599972646383476702961884622126292307185690857262551452151875784265109890610292746891664940633452841723568130928406083063216694490186416310576542771716552360149008046799732699834773586706550050137123173008885815812)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [27389041430089706232599509314323157493446858907486132675590009516462355475,5174273840196140618331341941049137205503996964,25962742186043669686324902279263269,224371027395357412474207888841155797797939476013486423126351102246163048477783,2228553227175755047148752352345,20528215254728656816774550814504041,1875112693064150273497473662490781716487517925901168202607308190151505965052474479,261159413819881673613489265,224371027395357405041825090237945943423676459678960604927972920713714136692033,2047288275071379202564536148503400390866256,1667601507360518648347811434186339981862300512586621459943953918040463703859541356,19797899951347481998407795560461679,168165922382542031209002784850960856432,224372022096074607045177652128511190281015928786908738494915353766854148666870,2268139497825436967144715761147,18645677096797790986502051203989530845358208511]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 92722778516429911766844560208075975314352042483895417175372295022117962661888750331738499295150739824266781444113544597925007717487615107344635000845694366739739896625687520857739855777968006915525248679765412738194679007542798004122984871531679048213456271963995613480991187072851128309778113155649209774273123490680678722901352961701464351851757859856970642230415065824499308875144731378701635116224194495920299114315313786943133419599760732317177093896314519671882353029359893233254177484785684294559149419137410666144628605132414747631592706918358115326677560748400604300175830939607300339021196932805567474311164565405297844564197262642821122876892690858996107684405787031044624888826675984645417752271577733551887841209090145900959573599534711515317072378724206720145165885357481819961877870323982553137610924246754639038564888676439192045098669688280825178115573688976492260539962673260361178861968355375533831947840854426637604812168664340873799084200286819330701599574766480029789512819860770020793999185469720472133531508639098250634904526407098220970611128176443149466024836302625222759580215319746600502327395096532335796447772197949666004187282690215271317144907630633483367006593882863859580230898156966553741994865216346360232485547569366831509937969864198628520499012228758369337290109104018681188649208045013070684026982219826294095303593162542590755152466941433099450585245220481002253756609989942087506148326320700140976899399200412084534039008862260870196435379791814323949217878306196792313482745780167652096209600677349716717820828351558364924597255194270431751931019488004803131501507281597547307437616541762669791477939909794081126434720289236271200540967568093943919266908674486842137003154114519632656438845116822419758734766736951045486499952309912793437410194087853537853406360739597852737554485004147286360577602879234009152243369629817800657315633412662209301298241609564358925812796586842853013733584653430123730123579277428990805253582976401408232078635227946908379075620594932662449053985044162763186059862319848743693704804198803447740993491964614430303665899393455187593310166156523119077863818085014886514333016684702104934525165987558764083375829047579978414450054381933334877203169438318375392699143973805864586502103540165142482535585649365454981214213974394656646912871683245685999943333830782481281732427404972904036909491695565489503062166553153061191950680267213012804702628463329360187277833615417997253601636990097992035409798356180445917459607703588852753654016258539188448632035319572239172745804379873453355851055163323532455974123557176979750930702942134277665284403404349974246879071882533129070163240551126269433622791723470659518418484738587245868500584296003804605167814732726756846227420733756228327402165789680831276525356285907156607568234207323166628003932)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [213350911158652800849216742856032138756,631625224633317973171051116414000811095634,3343388846446497342845523529302727497992874531342877897561912822118181,4630248007016658726,2911926032181506848020700387080931247962285006961592325441467678111605,43204940494870398008804077117526128505,165506411458017094789034281427580106620,30992789678532008598214867193673597,2912005017203727288040218963372675046957105479544244234166304828995567,29517763210385475909616,27499846914578169524446018803478856771446675787686855251503152724483651579,691161936005055263426014749596623260570211683712990434540135004159]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18584791038297854902495382040435686469218489254392586974897036256562714157552052713046286823878149708699910970770004944773189288618670130915735402255974982267645762686942395533336234721718679106760914844114687832106778294477406411282997501503181480265483185702370732116819071586657723097100767808015252639155045539024339426360791800532216544633024098707275717501916603534234028848807675520626245440583581570320444299761433954645939706068306239435829733716946276207695625985667272494475540196584177499607685601936464855675373134032809256059191888547261890269095795973916636226650671889198975353911210689733030497437112026034218206465011970431442414016837421345309525004258772867948468136020537414653571360526521221054948628083054868140042739384039421469540266613360945881383124280287973099668588859772912020243547487390814303800098368559801495658166694962811098823426211662575669227696393417005287032611430658878029133995745229868783148562165477672143529469604477566639043630208284332250284136682483936899761596405844564654238498625382472065190426067794619318236774091470586960518088760372643448523240034399114876915578332850014394017167357264982437793878663504917093563045528283446527315606543642689717130355947081328163268585861905313294464831566803867378293191131536695485071293571670052200151808059649251253466732711175224842197994245103062259412178968215547403173827569465966263828361135349353783284612789927160921347704090883547146404734041460215500541604586242171626343361285674854294058261386282707878915574267847658863595429742545155152268156849048061871716696020886789489444944563203283395680150297239260700018099083389787461055935035961123534930165227158912257758718284265256237168045082562723342392095385183010582739667678381159627700464401757478721316872183898437782090183575747092813126174568543822496878579559050650549608965826213469358017615874085077255342285277732518004178416074033343710200484618247300941675565021522449597251019612657650457387139111003469580318787987150084957592556252009408008607285909963115151848172873508608170405924890658881457103125878272262718305494681460835339381200590978638445355086584660212809471828433487732942712396002851461062090199944325905209775516719063046174570842765815303980207261648069015312062667424695482432187935901244569913600526000889023071927224791261417344450423879544602277471520972988175743797822926544924692929514374005812647437398235978092043288770249584726236455715252658100698507328461125091175780963142838597478933191226610571820884822861215653928128681829763678081341285926022581633470919870897402603286200842622649626177767813859491118719500659107122936891169972512845405518618982279258730338859752079714356541524314165706677470127224282558974183693084848772554599934101884684918860425574101102225791468)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [355459719818008306813658512293294461868622947846909905065151215663,301050276302176912354687025,80427705743796209186721612236208453682,3179184782133857213492353775667,45803153812212018874504323989431710922491909462046297550895167,696981373615767782922593417164850370852930,696976719776339251570046730901849897646150,5419550830796021552959839837841738820487604361680977541261,4630230441943578766,4120019202840080170389483829391,3763492480381300654496773191824,15745023091536398202709564798879574753651931287,46773628223418737879296611076523108576694528325784,2911930969498868549056859189941341972494579066087196484286915320920225,2525669720921750189614031714469,195421348666905128258723003341110909951646068792511961288125208263802090600640,3733767407458171298338079652033,203565078921615601787712429557238710735458193690383902459710338992125294328013,85080246801009736745679428752467900623,1377625204962054981138424988636404317829334,1377625202365480672687332707522120029092056,42186488679079084113773952592812192410001062507251257332906218,16949894963462399488485355945586297881428343019,9858089164411542059226198778671796567923636465,3981527350535796978,146892432085930503468685570847589284093,3733781910583041524623104555264,696981374021653704218590987582987352160520,195421349084789243938601009503953057729492606926656782952870376872377342671134,268414002115584923433711903,14929646220676482331038489059047713,94768249137,696962762638974782829834699979537490393395,5709649634588562268607797672161985380414732617,880099015956133169117532535836789264675255535774535974647088372997098021562246730339905092070,78930455823322536124296306210560612269903691004400,4037041403967819300519758403980633884577589206347389886370229031211627274415002498769121681133794746943879679]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 68843399292362665986008192515001700837700118845236161211931563180618291010035048827854986540914223751235353584705482456894655124309971000494748889814242243823729985267914821135556191290312438179877029750596835488156967439099319576881877864765215670766750249355517262027768308728089911164247319806620381578787300010518914934104870270713158607631813527525730774435049431991235420094788678652849791835667599541657305171138340213356174310456479013441310970156141593335459500181871418126305556961357305181968587516810552485204567471099511708133033413646354065851368008883146126356395264576826603520642744972878345709995318245004042738246233938023285600692775816792775959861720863660419871836822326346110503987409713645262263378124281898310136821720544633227208618629598942654734099770003578250005564267639627075887106950747599379467843276804087736597720852552659886347371367637547789314734790827483431264855314230809148630923562278029895325976690988137846909864843759576252739860537903295419415340644313101792495617452115936164261593047261071234515576098273372536268747072367200676088086028193007808911920862791809042109962705251928331663473285696453614052411587095460186739580734029542793627277470626725437539744398609608542494401314032913002911339833781775324117663134449960575787748808677137106612844149017739790377693432587857251985652175093709389909430805861794984151590822575934829186639813722075194541013225499034845311102674450889837476612952448891750691802909467043160795429550280952311896246845279588407012292158676863625392071282059568694851155878913828852335946440278290965717497686726914201952243227231592682591343327217637652020203850641156367310965936856514616854031358158791842804734046739571889710655997409685917333644227690633263219753898517224412828253038140524146142865440565085899115796158732601651591777089610207928357211403791082540787264505562243934007963716236381446360636499830623606894668710159472652146189436152336146192669848799709212613028543442129396675422106347365028913216143658409244558613699875556670189542530539562462259635776485551570515432178538206977444469495319018088680402021481777573217131166954642579210069833304734571102837098595244352116657211129073629034457658522532188891282064417296779136588713270107755503125855630699814383627761739021383642691681165862839854077792644238527514407517431738951324981943726821489691019907713485190313415089009528286351265713964041810946607443858356097894311601561261794611222066544028130018284303076273400793235959234088452437389985681353374473648648505019691466867665846660495735493908241592152222919819886634225467414939405766867039921816324407030416816812629141785248878876356833882315093076225016668035467269086658985600078018558205970180253262406889624043401013082178662344581231872369831052230841378495681244674600754886667217569153250033736197956289797607237337546408644984612)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [408128521294738445171572696448086852782333316814316145205068348147,102823148276,168167706273830821572112055185643944698,80757600544266084901756893431337685036722810927874,355460323425127909395547117890559077903366852591588218631648099123,745374613549556815955937731243241080635645791698959166,20203419344463694096703812958042992,696982703330798930958641621352485758188401,85080734143377154207030551772196125583,2466271568035752169521090182033,745374613014469605602113997155774476942036730911931314,1845483486611245995980171124054198796210170260249343274761671169985975353801915324,3356868829222599350106704620042321704755461004200446356749331180043263]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 168097643134240676490352350129213950267159858209255046486390698240827332646085579096919560997646544280395152635291737631611987408249995268833909799172951372561703882455919769272898020616860206786932337243642711966486007407797806069977477988602163155232888307374332096245145233471787378592613335541742496215997835111689238387240362824536031134208368253471166765719957649759663436151379148335449707345384216086012828089701248145712976550631563222146533522729932498468978171046523758090621395847418390143912239920680274984787391721080643858298912699776621521903111949205770386227511786784686525834637387619886871586057892189796052303289962585567226653365874765417309537959098531446751032146582426747614418917534110871162510316482817385337527426339524758132929887136911967420868988973779472555591071326789830611917009386594868415516147185069694730005794829853799146811209195399695781820623993016517861296303206006483054188250412959998699197523431905236278803811615797964228797487263058254716573777667764369774531778737988952040434183733599303240577886892753644955652904797428599747061005652411830648323961110747322694416623193118782971848972225489946088811749373139007215446905781378749130433052826758817173190164164611466247092628581431488122232070352571391153864329026519801073612530880305688331555298545465806642449254847355408963383857686205713279402736354042644253285566002306307176145595740368037977555986548466860456718370395580873543916224242704543546151415313611695027786633807238815705929178986346106484351550198113746048916817793855744819729751542517563770172711128597008027132039211207306645305234652171246630304847762610967788989844180130778551006941044118292105517799679325717383220886035890432250375784936806439995176033096205185925867376871944955507896353964172371702249002465641981310315896921884746233471710949000568667885888809615581517824859236296656993723983304269120730730169504188232833181942097991270033750561750204084071212522499352020225370868684350553719139623871166396806445066096387647438928397686785673672725836439346871116257077190796911577156930320649205842104833196343377713898769871775497949464985098673818671784006616441559356290032844948859739029457822499491503705785859174856318107620377919879245073342441304778037568250102635924342681801621858122407962438297627342612332026390335770747824267659100016762064157519901662708245561446208743819899192102284313547651943751868421205101353048253853194343591416223366320896341605111631865519994977952899672114711035441516924352391922586167083173781266010418802252390448668233744074916577735828435749030239701878125724933830442792903696984311298568603054107510787726991537938577442902875942705582876011228098781481946706405562180391611933184571555368426451789921489442201279377)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [43391079079346717140339173863927546614822137188339094613310498,305894244658814945802501159,3377240671421092814961251073067,5174273838200919420804549104320636114019171372,276875892503018377040215086,2069121502376488532259658396730630276267055,189425375231147869802389764286326651957,460763775634813611783566684363721864023770094147515385659298855991,3723878398533908695342758247480,308313424697861878548544569,309522645521213707139398715,2535607095586705494855033207885,93181479509729049178355099539196687392293470092451,309521317409670403855236260,2069142770024421090913625362110526580735141,275160580959274943605189786606227831975,3367456857047807555323187477678,85080734133502650473727616095751126193,27666474501114692461457323891506361,3369037809536089274,2179001774795568617424693640379,20528274693987530789730627412212927,295011108088938316237159617,309518217924320462598323395,170161711527160271948743985524848082118,3909592909584809159,4125765703511391432,3733781910583041524623104556233,85080409446555291025315261403993488586,24989127030200700483504968248900812,32470161148255189777614,37783490024808610938064,4053593749522496721,4053593714894322898,4486128434318425300,3763492480381300687475947519190,30830500685096632955806379701877976,295011108088938300935814366,25475914766627096899847910121716959,208709485307637860243042913880676154596,33798488866542830009578,33798524890939925085419,696981374021683408729886701797839614033136,30992789678531565876357098164436209,2387020436816935488611519839475,257530865419563517665393920,291385068013400438760291585,680645826567217257420647813165535294668039,2535609509748473419240485960969,3367337155829698741366789127434,2535609509748473419229479877900,37635573774458804387086,162184477164676966329528653120705019152,251480184870609704674934033,37635663831053085719826,227318677565578017557153854616320654613,4558172851126025494,301058541002001273374522647,3179184777706134175467579653400,82955779354,58490900147502390790198005455852813596,23041728506161468258095874416721181,696975387951878086046353748768245974449438,102822362399,696982703330798934589699265315005591993633,128159419940173977735019810,3367308141019678125708655869219,2436534410725430145578361470244,28558890615315806407443396011277605,105503636774,864220971416871,3729330174547213608,472846642593065,225993748123297664182642430146966601004,4558164054496525613,4486062439458422062,2476109802223759482598521224495,500954137036049498684588010755248139681078,22717170354137377332263135310560567,186110175648617515027247293419416599867,1524614557614944906539621125509312399686973,470613796437312,1393964741804221002479084519859043618012483,115706871112,3387157494051966750919270120777,691534195341860557127450378257168260021580,302259497341747719458078029,58441194949686898081103,46773717415497865997893809079955547247503487941977,472846644165978,163513948826715592325604758328233835870,2535609513438380744113234328930,35274372424054317792611,28558900526089675608296530587434341,4594223630059453799,4288379048182891878979671702888,2535607095586705378276464016745,27747218134252147850603,265991427100954327112662381,308311653612226236653714798,16771385552043762138272065226210347490375122296,43390073726341256605061812383939447846863218704751669467594105,3723995678507222218809292897663,2079954478262363281442927656320,3723877190198438995841274101121,261155133526670056931212674,2535609513438380717723344649603,25475914766627096899854507191483781,538817877654918,2228558065830872860816693542279,5397411971243194900738650048891019547103509907,1012763410524046875134710785729531489566101,3050428136091370625695795002774,85080409278156758284847949072724278680,2525689064472805861821340204442,2864621454982069659,2535609509748563508813944896924,105019397459156566454308576113694752157,1388501613280131897312077593726989168688544,538817877654945,85080409327713050205361769213288136100,2535609513438380735317409578408,631625222361430574600788342190643834666411,93182014912762651415607062422526494795563634015715,2535592586705838553249530265061,416362875726157472280517740521412970378910000033843827875423108607]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 180269774945654175452506740743394666779984293678147506206270377738534581923427012016302473585158053109227638070588073132502419325517518926287103207851710500301096264478612330990199525001262139302765696177083271724911132558380170368903244874635256575932648672743137573801591424388413651415369296575489525582084742947494378825861055446938612099760373570827914564428682162685014060534966669809770260848039593649071325362091497445168020243708252387931334822406994232015495263266923353829365871807231001392882931720152017662274441140978154754625989563387155063820107519488506682010224004689629256729897482788395743454443454848372012051389090496638902408288851486082492889965823333925238523544565657748787605300335534817129048568634325508182606217298350494849140780346323420364019270350274868818742185954768407990351777408418660137918525733073915335293638028531023031319766383415432527675164231701618688523993278705964252483409860370940124092565962994940151590354875358286743608081653784199775841901932114983707617884811033760901928401621935935513249945770364247753806893199707765371107898951638916322734172992163594953347367368448203130574514309396494617985381361331946445543372472825505709982266544203063250342829245577646159396988686037200590541556512099281583673369620897479637807573392613546169002811915085405168580325277243650901754901337376995905534317748551080426937332205466389235156561394727141154722270960181606048860628966459531587664970731634980236053592879550812535105229200329053932338621677464943259162823489044744214640165949561695805883433731144916281167110309299282023564445798189119178750666919915099717241954937775240034521770688156327714872898661363642254426465649209939616825673938605816604490541339226774010215363153636023149943439685977844834509909603537185582011682957221597064229417578348707418334203762140527553303369441900943514272682758013087222642488020838704008331078970347658700696623835821420346656489121175085210117245742820273296939216286105997838919300569561116453526385045568150769063967785318158626919546752937923490774639489366019123257612315702833787661417990869206671873970569412807051290877540945950479583535044076712000177948181098728051515502619469447229491424102406923055954734709284530501717805352417481960669144664551532422328414687459763789897404813827824742176917475928186923198126588533142577089840411871385112624149503263913716158170744650975436948474883480697936860279178167292237791141691378404925322282423424582929043267251430416312286649674592902378494751867531248317691295985612625635343577624533608377867757610978360835415161692904223137492410586234560655647720478747473449224660569297116245481087805213767733574786263611112332248820587908263714969953748106946834904410181405774484241739859859807126676540418089141770187855921460223139024123383065413370201700641163841475337628841645936406672914774663270478054541403896750940868598842051960569807572946575475472309786429928021858048252068017724761233298873788283047190449070351608173321537314313488601902887414270633749344255538320439116814830374989422571192882561803625794912086084982172296123068187063345579007165684858307734137636941518625496921682795084645270386821255149868680476063387618728)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93182014901860987682717686802622395479384479415839,3837508939080613448,265995560126508718927527498,10036386238300503480278954457618937983026511449,658844488645086475197946986103024988765786,295012731618618159744040539,19473341764272217500552294321602146,278086736225526344729149027,2535609513881156660471224090216,2505862679702257599573681913455,2416730996873926539914798481161,3723878398533872664346716028682,309520579431803472500277004,3179141250915274771736566316813,37635916076618324098841,169497097677846010301360746454853238572,37635916048028336602940,763347065094763349256009298724755829863843609996312528,3260969004756778961,37635663806857926164435,37635807867068273147860,2228553225847157128276899807189,295005647204103766479618006,261158970827684766871896025,25475914766627096899847910121717722,2228553225847193157073919131612,11419370053895838832323618131836808169746087905,8544987143942413547728264560419454597942807813709580661722933802717753283538103601900509175627764,3260969004758614005,2228553225847085059687473692662,1393956766030518872748004240246357528690683,43118491320534360540080001333121016612723225935871]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7312446445227514284440083242146747575586603878863638763370899161399213490150280874889840466586234855633982792137588526293013986252900144900453183391769962016593294109304895872044517295359114832237849594318645496497022619733045169818901047887589366887460667125715702563917430892323284339747689544711410020239139235406670995670146716610546748937567973265050874420600296044807958053084839843896095964445836560969642009279170321163009386952533175761530887963644777066100444056013437572499921241924309572517086847325500525165015899504377383218618510391581672838780514958994685261470933478084194339161841190673730631704649633083685839823844269450066807111513778834281046589169266983056033382959951157846384583498335383726550618525185837128107831862319230493268686399804664729246317854007623124971441107958486274191546305063365346731879300127481010907314396512856536466636886921233336667817367285775406529300729293009238014009871153246604964239553700156078345650042141474066059052507495364390147589658029819379259293090038556015721312207560538232215523671599395751914914023610877561566857341719609480793755558517553699547118242454171557524993912695313352431149909083021836978641939533080202470364494677349875637492459537911050883728663010788633629623111479093411409579765940438808156711338736321727397913702306234421563419915182238075481578771150813349008334135310907557439139274496161251439399319386211696538020651629371631176213542386417030106032947376324919610446809702792844364524816674529188878138832487333997629320612613488751729469812694959451335736273719997981982685774658691902569340908817565638865935775313983139200401038739340884580009623403633035450662155733464938447460287759467448496684938632417103757359900833654316761666324558530501088172181746660256868506992655541753300766250166075992179431222369137235899194073710356568295442346029990814441792832353578086538955460937698090930735380398996924123225059794472272036358632483167666279438594983733973984619443483515870235851250156680481380508491266476975619427736268871523493219426024044768523744510871018096032688477909334212690098444150405054971508687171773765522242809957681954811563986634400265376098830291451827270440946943169161912971685380275386302264780401982665503519974463772314737644026615858295966975035077190894061425494321430308630334255518355645187670875166390042392837860199600550950099555923989404748222853006041563447676202031015986303033612789631771396380136409439416070102700110551147552155942764206091714825326988252252144253011495770201690990239248933444207550158050873091119941634805605705595383204626254400392219790396405258403922812070188404805407655043436270989591540066150528916662703637802177305422874565090813802830380052671366212345212199112317604167833898369158697831118877889238581506159343947516871515982369551046562039872033514716011499462890112575720450655241603061890050565323388571540264582433199197653465421585604)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [127330230972053134337127754794342815889947697993346949405645828469238931716634220480053364,261154690570570116933533814,33751167666805282563036248387108984,252570844993723508733944868938359685243,1388501613280131897320932553352704697352322,421294367250794282669137838688920636194596345311697214410597613732,2535592584787088904004961878181,3437763481979703273850363797460863270058366553706046558412365801865387,83086567334034467470276515978724130990,20771713135295107641551540827734194,1529994602086104729265390968916284338389177,33751167666805282563036248387109051,49017127980445708872144521994391019110596091805842719438880958,14719695173834183784169249530232242006584410390,3733781910583041524623104557337,1897368296564417099020448951253208067564006518959978078410503790211024804701946145,275160580959274943604685319674408878447,137392573279148135108542838493700581355850187948412,3437763482984063984636092415446897777589846201362630799491038798299524,5575845142792478583695871993945777246860624266,1897368296564417099014221257195014279443832466296074695523483333556278963376374197,15543241068266822413527160134393886119417051559069099585477112561998950270076720136666,7596828999371992060474724585445685164959756911319590343084446071346784229990700353022143040290435435162124799]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 69343896271550892783321298560454494165609675161797626701216211912417560972192843364137276762438206546388477905651029697763928237003283650139743430398900653732914148971725648983398506867846981950079338099401661820668037141420926974437636828790364617121178013337535748481434945904143381375685804288758863732741171346961092499796069093254348082065413726909722068415538753587468514114991402491153373023705774387317766719566302833342219401838620420720541760233183480702219306070387815488488164658758588157374194596713440104617661592404738644503696488917455284808739814885793377126521417773948984747158591229865871151152104684591497062428251085566207080372468527452520459807072015003426547458693704622432011163950569754285294152952121647472940749135461055250049005267249915168672598268641367340096843597433340489028036513113620493416822799444805364590963420822343231199876828197888063870139759870444255913746464605969584906687555940440841055174558991531195505575872679471464849424498503825477496433866778358810648839496539457294644882469211603158434561213675244236157932623645487935821058692636657823124760576296266734920608058329563284703983061737621574625441243867882095895264485327708581766362003516868127473412613424298886072376402955475945209168933847838175522512931579843258023898439350170506354594148091081643137201291886930169538494380506999027001070699203698555693208263955625439885979279113688101056286315955368091140915331247862874744479494826483714072003504410951596909820729656649814100447023145236612211763700256332978642807985069677431263205537192966757509128305943099815274408875650918354458024753268656342531561240843354478799023496180760879346256520528994244467169568292179016841161695163218403085514143332537771990169161985414797746436824019750481615689940570669056325961867771147322059717218096637061282096930550611869253262359473450600304678736387541015926728198422295176989696049719623082543592180977397321809823692963801465491679374030884596762063298847031791828400990003263008354951717205849619334402691862588373785255107136488497823746833469600193195394208663010167818595722409845118540977060040735923546755477772401812212584104027458789958323263930344950045026843694911906052240255476242487970640404873160272275470446764607985922779855534742452607315871691109800584584693967520560083816380962512290687305973985751878355613208440678291221222437972499651176443752288375635237294026954474269069385344558120803214752972854786702221915829294379013095184292475521076232506204202423130646811983255571459441930621423101264318544883579038580725827951526469645825470067841202887258158751167560177807043328762940502666631897688602886504596806944993897039577686707157496379070512829382369696236532892925183920902301321847399040642916122964059123693033875740625320221846638546621511975332250083859358053601586454264)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [28272990831202523395654980738030220933320066416175414469330420024048239204,680645159032284983361312499260959136596582,82216648772911536799330888125423724338214654198376,20771713103860527412232169717482093,20771713129248412454085742837121647,2525686645587860659281306338015,2525686645587860679074663121632,28162158444377728508277306483986063403922962302948251143354938688889307886,3693384937730360047,1393966071437825365387176421834016080839493,308311358410295443220349768,170161873994446093104884662605880509261,696981374102783336584288512231770889929551,231612340889211072662130382100747819559499660321126526123336388582485529084758,35569538438201992594263,28272990842724871995521716064867589075420895610699642928326860642332328904,3333000207026242506,2535609513290770745133011092449,295011697790203145453454308,170161873934985070762307389257678898152,1897368296564417105602667753745997687253092396874736837055311110346155820530942960,4100212171066924124447533024241,231612340889211073063864920103893567728192771736736013380267911155567907193851,20771713134085296324112199046677503]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 10176825448434693535351027596239326739592461397905033917896830102678360817617221294992513837834543308111581088621835338671438172600448574630680210739032504984608992948813624854875678582701592162269601678727886078706544692229199453077601370733661842644484019203875260992735218182404338035091554299727534428376653254519992778604291179099400044046116019182174690582952477879094134773531978688540241590576351344329446054418281188860199913090804214630807871404530204171574120535828361585276438079331334841339601221990855583347416982998748815275162040582358586094442489693704505418430673499185744856795250013298237301736989171397308805144766992118237058749009910193311420365714003916227084550782752677963207221016238807643477960365431417340612561106919329571890879788256427074849203024253380497135682590821223904441203825270232135442397416734264489853748571581499241944163844544436909516186753627687545026719380245315941560153093047329619246812093088615522228942057881816835717538419297202479685811673794190948921583188136580444834276556352095397486029937894956270879445677264746314877898219854051753600138262568629338144068303760810804384665830482049118384707662014936213850875047926137436344009432008998905544817914536832176220727394733810649430517713355711165089923400429154157658030193479501491883603287752140617698396925138141869784951002592387059571506224390465270089603369763180536804661368167238459786976752623038972023278530221725553327396561321554287266667525927876944287505214650779177741354859693898106510952329979263959281644766290438001402095674977488012061708108819344371346650732917136331580524167126559198595503409764459275174844910996398367454696118114827552171384715426815454385420606599869103473849923113536789839746129686882664795859966141243833335218117380206687808297530241398587658416242225022102894468785173834818380308748926836899501244509621094140715568557973903434630812670905013139135515062475131635728088701566477102463757935927903882402548227613331603614529933514531186468890207631620505339935392159451619348627676348391139874502358104533815021630963632718372496093292346168373244301690404606993980840226546575036216700653851400797787541986930520339738970803241266456587636784907178009210186474977509382664172111727616888777833809959202118360123996036794855634047056893965693408714699477157159323461190828332526069352964470033663228575788745216699766742405424987702918888967666123013555158988243975266200159065030553540210598048865458884034563390375196219301418680812189292797504785644787118370350315133317962647292490709410732208755238866301862842699007084323975670916779924481216609364330858175761457298293813898636952392027932510664159991555353340659120029888634919723597863073027759335767506034183883212157078269980872042914118558309767988213193212012092294153046334836140010611959962132135327505366254097980)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [4594197233455875091,20771713134087657903736380098135077,309522645683371894986720341,1524614555018073516660421154983380152697945,28272990831202523395654954430465449424534742769220337127786721916748186732,11419370059213399892184681947863272733923820665,295011108016880720856892543,2476175089826243235139169109132,295010370147117771401086149,2535609512847940792173610353864,250569863037253999955964889059222504666,3773381483992360453135567308055,28272990831202523395654979276528583602417148212490581753047400368115697032,93547479530520688407931705631957871549893430003114,1361274370817997264504687130654354963318205,766340952314036387086604493055418053795068056506877377,15543241085455704969536976649991962458005691186965067008518087359781115349975769171455]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 301627474261074834427323539729256267063785447256228721621331864637581940873826734626126055596633264555203282563293809523128747772294692721010905290352118268599995629674848690536337769480198433946380928328935346879564720020301952253978600425583827187638752047387548208762908480295472499968355911004325763422018499876863696231317703212092673477201022779801677444834490083830646307123783854070554898852682676375649685299055697083512669853263463202406115073616114223934102594293731095087788608517058113029371676478485450526078114424081534286935624258337323711684371770086175519207420313193881794101400298593354908428216520873063700946471860279146096009328391049427757646208745246340791905372598423136047748540997682150619288721030680808250017383241115213818614810891357886299645568727272499194188783887943752167331723816482691726467728918938267105279500945561067018533653365200147611097180092181589705895559052728143395400099222479831591961473504844511758684465415713307049745584949060389278121039680496447751933867944866668661389508822788377328893462236766369347786818425084811882937247696977815517583683154634034810789962746844390874055761611419927862032650848863720735497650868349269366750995680888434983228985405460302152062873677882067264371009491944750948683270866779220844283283736813166369738345159837782917306838340754770034926239548725028234670677824555380398687746925986933077242663598507704124778095993775512868672341736257963375133533629145556996967609337202448027984914659110334815817865899921558853843958590633162553659632662874039256529029984572871863522393177203071975848956342647256559405324759690206211996721333150974617307170543912138912118143098633567687450746577927261862365762023131487116584317487162265122423576927676834344211791530136175829418369821513702118024606859626462104317781963401997211591643413841622236524835265157487421076662245141737885535499731880311136102279073753007759599783148708931618859527249664154253590783764001820861654102680282926953521086030213709512664239881743300573335428756886634530553336918873903983734579747758780622938130030029446120655255866994812293564222993012830606876332645603663662320172486191713862698097682996733347536269440024464236229700768924273831040121693764012443805180491912484635463119927022486262846223217212321572125532731210124892576497790813573934894817862881439211742464415507513089497000908241151129785841690576335490021963604276376355256834072962577539465101055580677392432950652431836096923056867444394948888813139066324139203109363154068601294214715065773988231491811945042566891078327323633527320899961193852317235709899145505312184495978379597511644966777721851090025963419000415405088437831445328691634656174007028428408547719992600986044158209452301774722369042064622719839525227228038370551454478407102165404821862874136980856241956503820286)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [170161873717110042143558576968635270744,3405132584229160547,3333061792829818541,37635699906023689307926,4090336455013078189851198179096,120899075936034172304508718,22717160465124173262914251029006155,309521760077484973330581328,421300393342020040937282201031347276583715784481869625229031393112,149556000185673378618320566381085607776,2525669720331399946787579742052,294999742732520198994544488,673538885071468251790473197211598111345277230868154218,295012141214655439283832683,295012731618552189046376300,21842746550680366237558,3621195402294609783,327668424525689,261151591571659518334748538,538787542878078,20690543876752105810274801710057344,3050424501049752422387882280834,299847991454552811915331459,265987294813891301225678724,85080734133488141592878647091749603206,2047343430893508856515712272018072604034954,34831632655246777534348,3405101791461590925,332092512814990,2525669720921750205012561250196,37192617700917553022870,272040188702045547884988311,10385792154261403776670171677902745,51226667791294145610090296665547308135402879673180211787483035,295011698258590702987823004,230704402043743882996240450589004958816848646873038186920628579625631121557431,208709485307637860243042913879870851003,33208084960996975364042,230706168944738427943082436368205866357482685463120661561737989612168477558761,35569466310229545764842,20771713130459698934467073844201453,127330231016534487253822039378894539379025285918787189702099340249609738367616267234232319]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 5160080100529482726257325351063240786193511531241679405564559912310214292341689654127527164304675171942132561089455268600298070260902971351325360123429464263373284066020644110661183467178857697513204744045702925151885606753694921379079014958868470285970035610004176973844003823137362710571963434731661139975008835240554052519682539829374293869056729243486197569885701080319991457386237239833014185930650120682133181253335036011070180083553919208229108263646878680595500515220860522736181125717316538446423228085649938645380941156654681437438410076990484653683409701468149758131900515048027511937793414854397105482033840994960425651459764638361350770142057973628214757687514744912977196505455464076003739398950833822490622666876715206360190363374051679541021848517383087976761861639334875176383287963123651127744554327894886612345779052132765187204184064593508234205386329821637336103732874201197029613657436660619273786432663863576140986689624215774742531849102271107072413517611959982123077639594632410756149472068709757197221539115866367666124940973598622212486043906002279441206169957503884015388440186651285232408161283246656244389303283810724735174460301175026539502255476074519433632067881458947287461156089434949617036180410403363917513030039216078272257629713861340866920294261180958010762023115579626777037903509505987546961978244303841068736759797493392472973397043448405736717628641354182030277449403135267262905857286850381058437483480977637526836402076706552989359090106191491252697043809540016806920778820987330739401369323535233387246583864610260349332288386002879878949275095390574237642548310288509231895218082439004353301991026262262298314367346062437401390433325828548787386511835271970470715762428434024618971776930642927257596064805440566643890981298899691059323879264986257687870453640668196233520861171505096394120245429776263914235275097200855718252443078321948036757789691365716549271123935507287743547869465183128358185388948637297945118015194538483742478377065736970958865725285386736143800959139241446146032939045241367663702293565818168834253244064211917101039657115038057846703469692697075977122905131270725711157440146446068128607193473779351339413230282899889036025537874497561830563314996251723701999147330913211098960723026119856187647026293126736099663180149722084947076319370113893014267576752630481800207759274138205684736538629879255428295723271477106821175207431009172831220486104407296700551063420815939203024577169227180348377652775048471763623913582996775152383590282343655040033896335858310523274042957955903437068918846721456393173523346473907293845836328563324083675571205922581038011915028514583342124609469120289723429604955803354150883932543742634865026561796387386466042114520163802196122598128698795886622919574419246536878704157128880622428819233254359049968179249073109367148135749163773810870780195967144509188481209183885091068834373853223994023682664060316622864051279393)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [419648862546344500389192130196285433254311078357014561355765008838,3119749143249679667988829718983,1388480343036021127503721462058792428128717,30923261397104508964712211331576619310304507679451453310632873905430612456,464029343238633,464016995142122,36011575443127452584429,295006827147071980487461359,3909313615108524530,3909335605877950965,3909313611885726200,295010368921859365391845883,3909388382436477438,3909597307632110079]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2832528538047511489808825824628185630001985996461131561480360439100100709130667236634325471041987708431646392688742435825817601608462141421818906530082635512366599398704689437067893037716134158547691791421286228937866310164014233212929565363556494629006480628062220464236424969093549022460047880958664538110746086815392940837885080748454409851952330526310044113412045005429411743823524652578409629142390216863869995963629582918495658884872757730381071345057350154207479003325362552133802303510046994798152207387012359182432689059750252832411718539904370699224908920371707991163445075854402858354136762309314782807853376907644945725733436287922887163465537866053190855203863909358563627984897821714827993012054018718892606549533945806118794583053436831827100826043924950575491513095575541666127706737775411990242279572873753254015374342855315817254129659924648059235463689142319900829714862343631632368927845701127413540523771011963950176167821359635209839154887737545093674929523265398955559523514490172810365053393741756567929466935719466964143766577241689978571805555243191769120992030173048037351721899865595913354601068171486127840274442236378695641742775990165093370213198543245598461656293301768584460269537334991402393815924824348253339443013711417162689815314542426005144117463464073560776191334549426543167472676906443869554934320912872493546744033467346004509674814180399751866062292823529895948958080269181152943705261205829229251319363404786047276480173475507070697567088170262144806721776206172200592989420865564022127222123466211857595720941388596758998474638266543301565055723532866264006903413376750515859072642171471972308733676250850768569983462046312025332304001154735275761241724067366529635936874545936883655898649320924365236430183503565125753643942506174421759618117047917341313468737704470251920466721963614677711500763889836780774129137991950450978750553181155903230342114638893278895400167095910101316879268506952536322538307699344549648958090250336378039716366741498150382941235593961460359624468349329640154296902143953354161459905911867265691955288358541757823564348798990739234179135681774188705087816008700518961639823473162718033058811356873015624850510297017458020815665224879650965818870782847794940392466282529931878302688197955625410690047853267212183545164094022291599547212984320370745457414995231924171368558418046990446624388586641749061805750967518739523920323643851563069738699994600946376821908954557701735323186586768138242558006636672165732999630420398495361375200834346891409717510740877369570315790188846268460180375499780562302987828853845430668599974362791740175881908162939642919163320499036699160484432295710628555012565663435055027113630635860895474474750097661061764907806842722455341249548868538879253335441252)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3909388382434511361,3909388385120897540,481642735684101,3909335605878344200,4017487970317322762,4017421996933466637,2720464469087767056,543190959213074,3909313615106951700,3909335605876378135,4017688096197528088,3549128999011895834,3693384937729837595,3549129003306863133,30108635455094245345823,3549129003307256353,3693384928871467555,327677014592037,48599925352684612813221320449504857250810387057192,538792912636458,538787543927340,464029343173165,538793987557934,4197618765568035377,2416732202847744535641564793396,4197618765567117879,3332927621004282424,3333035391398332986,3909388381899213371,3909388382436084285,3909388378676415039,32469800785501563275840,295010370038993982719674945,295010370147111172987046466,261158675986180504375544387,309521317409705596817263172,538793986902598,3549056431244462665,4269685152475925068,538792913160782,4269929250501577296,4269685155698985555,4197601170159848022,19797929617176841428231210399320665,4197618762345892444,253900693057180352771148381,3404994012745976416,3404994012746500707,551988125059685,309521021829217316309453416,309521021829358071515531881,393660598143594,2792522055609633388,2792522055609698927,3404848873453013617,3404848875600497268,3404994012746762870,26861179837974454258297,26861179837989486643837,340889142708862,3296967015183108736,2720464469087963778,2720363298985626245,280499716879306876570192521,297428516934245598341319306,2900529274313132685,2900384138241264272,2900529274313001619,4017487970315487894,2792522048093440665,4017551756753848986,2720464454055381661,3296967015181273759,2792359320372529826,3441027207811517091,4629977527156755110,4629977527157017256,4629977526083013291,4629977526082489006,4629977527156230833,4629977523935005363,4017487967631133365,543192569825974,543192570940087,551988661930681,543220756859578,222465965343991384744151739,261155133346521670568659644,261155133526670053709990589,295005647204031185825712830,27747218096864454396607,295005056800169633320159936,37783111678449780804289,309521317409705588227328706,20771604159083880686265386021046981,309517479982482315373726406,309521907705524752689810119,309521907705524744099875528,309517775202462693835426505,309517775202445088764480202,309517775130387494726552267,37783219778036588038860,309521907741557939702287053,20771663611648759644268030440983247,309521907741557948292221648,3404994008987880147,4269898481625090772,3981597723841153749,4630186451814730454,3404994011135363800,3404994011135888090,228505427822304283288062687,3404835679313480418,3404848875601021668,3441165776610740965,3441165772315773670,265987294922175630145374951,265991427100947726281362152,265991427100947728428845801,251482546378114711788473066,268409573888073368427514603,262354761052225871796816624,34831632582670418070257,19797929663126354065530604550769395,267204780931709796950395638,552017923558135,552013628590840,552013628656377,552017923623674,285334240503034159461452539,4269929250501970684,4269929250499742462,4269929247280352000,516831403199233,4305958048057805571,295012584026615990945008388,4269658764196858631,4630221644776753928,4269863279804304138,4269685155697150732,4269845698623720205,4269863276582685455,4269863276580850449,4269911669321386770,4269924866682538771,4269788517574789908,4269775323435256597,4305962459794524950,3188794838594636569,2540322667446684442,3765255598414252829,3765220414042163999,1584734938414475596268090968866,2900529273775868708,2900529274312739623,3765255604856703786,2139341748600321390945778551598,3693261764239575856,2900384138241002291,24794892297952102763317,24794892297952102501175,24795396701105000205113,223678138114639618760297276,223678138114762767283833663,223678138114762767284751170,280502669871779273676966723,309520136601859309996362564,251482546053851139497544517,20284846138062690803795623184714566,280502669871783671723477831,2540322671742045000,3693261792426216265,3693261768534936395,20810305314711457549135,30107626648766975494993,3981522957050465106,2540126954376940373,30107626648766975101783,26861179736819384503130,27303361114260523240286,280502669871783687829605215,268413411711666180753935200,297427631382417280946883425,297428516934219210062252898,297428516826132819005360995,481642737191780,3981663682461059942,3981663689977645928,3981663682459224938,3981663689977252716,3981663679237999470,3981663689975417712,3945494130235165554,3945494157615647604,3945494157615582070,481642735618935,3945494137751358329,3945494157616565115,4017692487531318141,4017692479478254463,4017692487533153153,4017692476793899907,2535564777426914143719394921348,268409573888082166668020613,302259497161586142177217414,227304030166014491901709191,4143764709392567176,4143764709393025929,214005550966101865803598732,3134881389465750414,230931693140413786476235665,230931693140550127529610132,4215751927169665941,3711403721937439639,269622632606906276981492634,269622632606972250363513757,269622632606972247679159200,309520136673969689182358433,309520136673916904034290594,302267762383909433500453795,3711348761386601380,2576369085911157669,3152834207538498471,3729294959841921960,1709724839472539217797954163137189877009322,2416686261009979831313793174444,2416695927988831702742238645165,267204780931709796948560816,228505427822304281140054965,228496573277049315358854074,194651372802356177241951167,2416732202846951884514156235713,262351219097215336421575622,538793986378695,3981454772028722121,3981632903649840075,4629973128036502478,3981454775249947599,3981454775251782610,538793985330131,262354761052225875019615192,32174922995128408394715,262354760872077488655485920,538792911588322,538783247911907,327677015378917,327677014461415,327661982075881,340888605838314,464033908149227,3981632903651675117,3981393199377566703,3981632892912421873,3981659301863246834,3981632903652068340,3981632896133647350,4017696910007618551,3981632896135482361,3981659311526530042,3981659315284626427,3909309213839215614,32025871844267962452991]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 724503789282079042265474064322766903870609693308850367148929324764048802248402598928916250889100922519055609139850264315840974391347846884823002947316712135351264748341573896116409068868648345420276997676471186888707935846708958446730769644499944037190913276474718501958277764808021823797866667575909347485960457298795284878563009462553426765843116960310341838277865170158099399404487430245665755461594459412835274599125766883541650499199547220426524190605584608569114618577830078309805235124278223353003103574643980062626583421804295895603568098552944933215269135921687741130168571868395030432423383643816484621699855973315991179264399203386999630150431400728681644982240768690326195695920537223969824757293859822972133570065616830218284933747966731079296865053892161440512972305848568872213934314973589429159080075996522682195881474735985560703773844398806361082055894595406364109734802045666605736078914088234561750335169490220981476793485742512470202225954292876827039267576583180635593902561872899386419650801583457243412024859019163284203681020269873298458033857260948594605910184329582924991924167416212937180934801314367681453738777512775226147941052579455327918310171609202001586822601680434277745499189167240066940382345898910301497973595721701958037790022162413175880513131029795755108081203851894607193754837559986577382068872207380939658148833837941399727038250653123477716063530157414388670799784003755903098923216113834548500562544113819402697597816957068460810897823101982145087559411713197787706474916903353899499890777733196177825844884389710627836149158594285240552499770667699923182449130723472730138095105954480996456454906266560568534993416613875616253629922746336379847643248095075812944921032688858221849563102358938794263439601824847068259164075774455021403807795808189568886927140674183852024310755861289945427594669427897788291402092554950873296411148927734054369305534357938246028062487551455246695042727418473627437228724750495212433782585245778035932211853628323953576253833356826803900348982194350506816768345987303403060157692354353620515068128387815129253682060766424148317092479702251912445246715369264327401320101554469780560279117310065968379281204035142506783990419186331786954639695728257927186942069360828436898259368524835243771749549055781575846161398230843986262217760615261157910502582144175108241344177678250424451178174585950484691243165151792475319111317887310787792321138856074896264465050351754709777748772944315439151821979282114077111983557007593214530931194437622549629611864114137363468952310985860673899158982328765120281523691034704311696856207374199446790187163467486677118127980168667981324095739506095693742187668807171443289210202137407687742072377587148355633675336751647253381048604469668819086404609244812813319220352570698309522355972274514570606922476958099404343114405061843966319707236363220581006586916345108704484335761664706615669626454992590926589084002359387588488431320129623616863465633236451630084723169998777841678111560424909808077268546182867864441230554769929251943701407749830192663155891577581620648072504121741789670113618402831300602372639587179038201482798544485650957602105853633931914450736034424163267255123553336137661165855766481023556245209618925952817945247639698362200816692849879665671523520451442560015555098649445452320502830826458208925419431281784499163641676985870287627787376959384425021487950937088087226503338183140629741292019777579085702707543993024770181633040815442569936675279366923230809650894917800419244565643123648746717171069057668051011666102373115461834811762919983683172543755062925742742656056127776814644862322892620806648310498648537093884075314877527056955132818751871540263148391292570240487021644068844028942400126943863180160799222673033728949291377681555158173370859332640050941)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3909584115639274496,3909335605341080579,3909388385120832518,3909388385120439305,3909388381897640972,464035518761997,233961733657485314798940380381366471695,3981659314748148752,4629964329795472403,4629973125888494614,4629973128035978263,3909335605339507737,3909335602118282267,3909388385118866462,4630177648204598303,3765255604858539042,4017688098882210851,3765460118317059109,32173914188804359441448,26861684241140236864555,4197792511221320748,4197726519855434798,4197862859297279024,4197862857149402162,4197862859296885812,4197726517707557942,4197854075283459127,4197832090420268088,4630212836872178745,4197726519854124091,4630212839019924540,4269924875272473661,4197788104585792574,4305953663701503039,543207871761472,543207871958081,543220755549250,194651372802360576362466375,194651372802360576362204236,310712679785004508343487569,28188912916191249419351,3909531332636331096,4630177654647835737,3909531339078782042,3332995813542218843,3333017807532870748,3333035391397416030,3333066177723911264,3405128181887945825,3909531336394427490,265991427100934532141829219,265991426992848141084937316,285334240394947768404560997,3333017803774774374,2900529273776131175,2900379739120749674,2900529272702127213,2900384137167260784,194651372802360575288462453,4017564950893382774,3441104198589959287,3909478559836294264,3296967015181077626,2468265085220179067,2468130931916426366,3333066177722993792,3909456565845642369,3693384924576107651,393660597947524,402469310057605,402469307436166,402469307632775,309520136673969680592424072,287759176700890805498825865,309519841453954130643537034,4089701713528900747,508035310177420,3765460118314437774,302267467199971058545216655,37783183744840985627792,3188911412866337937,2972668238117620882,3044796200899726483,2972668251002784917,3044796213784890519,2972595670350187673,4215745300034669723,2337513710559445538330243386525,4215751927169207454,3333066159469382816,3333035373143805089,3044734633616624803,3188920201173814437,3188920201174731943,3188920182920203433,3765464516362783915,3765464516363570349,3765464516360948911,4269872090124405936,4305953672291437745,4305962468384459954,4017666091199188148,4017666091201023158,4017630921591049399,4017648513778928824,4017666099254086842,4017666099254414524,4017666088514833598,4017666099252251840,4017630922664791233,4522139652303310018,4450082058265382083,3585298547746294980,3188933395314265286,3188933395313347784,3441152570391612618,3441152570390695116,3441152552137084110,3729418120178453712,35274102256442300452049,4305931677227502802,3441126189897174227,3441134978205568213,3441134959951039703,4233768524702371032,4305949251964783834,4305958061211143387,4305826106662472924,3729365358919306461,4305896475406650591,2139414284150363155545570823393,2079920626715704056644019047651,2079920626715704008259601812708,2436561007091750084027724614888,33945288105411482242282,309521021829217316309978349,227302258882196275537267952,279293744088092273029696754,2476175084216973736292715482356,253896560878381844193496311,253896560878381844193561850,295012731402221048802200829,309521022027578026697706751,297429992673582371053260034,143569605772624238988365413941470874886,166828499292906827820227497280958909703,2139339328387931393361793928460,24352170440183073262862,2060181287704068120257170525456,261158970233207414619786515,2139414284445529079530338077972,19797810703602904683453160223722774,227305210361248067991784729,261149820359863701973781789,261156904197888751336836384,2535596211121753634608466644259,538787543928100,295009779653006064391703846,646567599135567447268156807316030319960649885850946857,90257583720652679400652267683348649555886763330860,6277724370165843471061116714369653680199899152738939456839,2139310312545325496947902664010,32470161141624292920652,295010370038774063212285263,261158969818808070590877008,1393942805972002060325963785051956774325592,28041321078955369516380,162183503628755323419111549355014147426,287757109908769475543453029,2535603468218824695829374127462,4610297368436098816438074305198659919035186990594776452461,295010368723722972020100464,32468071220708540960116,170161468177813165923924059079623658872,288967954964510066754932089,1393954106114065040293544507804626042178941,2367204931050850553443844574590,35273904049691459276159,295010370146974803480038785,3723985993964836054261940637059,2139382852079269301783479733639,8519587092394474101463377368810169852863925643,2476109802223452991498623012238,309517774391616823043771793,2079954477524385385892320923028,2535603467922793871796862078357,34536322565486465273239,34536232504485276044697,297429992673586770173775260,4269685155698986398,261147459050506075830668704,3050356800613450082207563697570,1524572014448781902403053922931165847309731,4522067079435603364,34684058707055683259816,2535552680641041085551484882348,2179035627816958242905461050800,309520136169463166354869681,227316080436573298571631918611824430515,265991427100947724402314676,19960030464274294592935722260123066,1465838286044301806773513768389,2535567196014765604528758214089,4449939106989624778,265990098719082874792463823,16771358268306999891059846030299222730137816529,309521021757291681923485138,2535603467923100116571523141077,35124870803259837337049,163513948826649093879038051512514006492,309521907543375366842174941,309517479982480116350471646,35273453658931121901024,309516888839801699788672483,51427314098055422345719131547232886294757207587158552171924966,646562482809313896656202408595595536692116874603351529,281707020430324315832634860,32617572777710674955759,261155133094205713235594738,5296681767733528376344592315683014046711786109181442280949,3451292827280318876998508556107340912777828843181944229550291469880831]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1777418533551870138529848656344081628579309614491414357989937710290885972924765389413826251794956163760030828640416939526913329337578027699004758650667524371920743910514595573787450838162188427907094731941366076907139363408770207702747228610267785809898410361138322606120322265889882935562667838328630008943837420154936323554994635479328075286368198399605528738798654815676260717011781872790859855410224549905287836656613001855413611352166274375711938660333743942140060791988176820964995515046072863367048208077126101873495191622649357214519110532928005692896632011407619986015895144797819591756251969090549141833202941966007759342203073448039099444358926852659649814400741888219618866887248701912088334658878049364080168758388095304628179193745905796147078762307534174858354655052383635373335815220543901205074052152893983371855773440189596320630894220434191900679136733974724336603752248997185190927207748916940750235047864289658117431579242552995306977420231321668910224294188369179880044749037684445779320876229835761682366612964912147241918160911648673717932793282009520706751775447930695597619016367421650939052102696368590041246901758918872886320079973245538107271981704895617160489365012021196586108887212473580567144652135369191249773375804521327545436354361556514803652369696852579871913677509338446087165835004579908310071797018920552508259704140149442964591591367567165443311438912407943066094244136664525118412306720164551198432396193735037469588979148303219670279020396233590056887156104970684489025392480987162313175748432147074653963786517887904303222771579809509598170747355530239709794322735482328961621466850354687574682438905829880751071659364575130891382887486663417976766860458571584124482564763540668858782827158768073513631941645695652781536735547419011193313273292551626191504584651541878031420534425543705412192248907881487941691476366272210056718473796588063418228743764057553112605733099243156262929284382017812612686796277029254285297522540079124559431175447928039528097086340774282202966961790481257885277828748330301054385167104896711379700181234995481050980945335180116360723214509753544704889548792373023223987095392575602923694798526209663159112537830165656995858574688349893464887345321126951361873169791043835282380888864939412878916300331996113475442859469909617386681387757689201581183829849284405678256786964626602298298483855428570251638666846308896737266868265757603714344781324758959873900168940044514660622555903115115475597402303789729814812296306727399447663912642648964731252084838358249839342062771600987717996573138645208245250212035935514062666633901391433047536528359034998949707257901154275598255145467633102855861726304854243446754470006650899088196447257327705555676077932802124099802898473923074413032650963681129050904284730705181466358058587765260126384486352769770069705251421742954022549146880609649736412249191733771723710784318165102212105608761914679121032917448158804714582515455050106712302360728296034106395180209583478395051346231315605157099932039879710076463504037133911843631775640969133302407564599035586614302078692138910499876420638612385010385724573711707664587547652492076947417346799471756617837907457453885526784164057979618581416598231785529510538147788407870058880662813700664873955951586279833839559822958270319448362378247705023950886671740161583736611034450356692457232742715908744432965683779816259325546821022369192300212343460331970319904623549234797555642332307109575696379594285119937502607619907615448446307630407170539092458372404251019656099550826768851216927958336772810906750839341867901490246004317192604826936320712750956626451454)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [43390417041273064459118348083623508941511651939460986394005095,77099207280637219718193174687472376134101071646312,332092513111657,340888606002794,10385831768338971542009828029910670,3723878399419406515654096604849,2979411472317977743091536061147271646903041894393470236029807036354244,3367337155829680722555200917190,36454964027177931067091,1897336630689340627041736102834792335643691869457433519895230011452437363054497694,30254461931863394766753,3783433712218764044866278084514,28558900489821163078004112812986275,4090301387899555467252321832869,28558900489821163078004112812986278,309517479045548845933940648,3723878398829110705291095986089,3783299521305050677263940308906,341056257109378460156813201410422037526337830711998988069075711066730458927022,309521022117588448206278575,30921333555203220314012245402041715375522664850777374039663606039933505458,20771663611646397596335467165929395,215211524946524076824809397,5419514904892675824577136403263493638517986167085348114377,304446668624466934373573023703637261506013893084030438039735914487,140244263905665686298733594293140705275,152371180757106228040427936695093056098745072635903]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 183670698589230626274507136302620752129450433702272295955252046264713486521823184825715016170376979068180434199603749597788319857269828166890402612900711341146271664988498095093342592345252421081491463527837977472373158238371824349546147606562021642468612326364061051834411401454044654280056956494224336687199331567419897223725150499971861834630056640243071281740529286271357396190958484185725339150620938537757499008796459745226778627032467399225830257078965619660258806607154164388181256710936804422996252855616061928217437370237410454731207140885327392087092761194025217580858757290098842346797988688905655841760262897563013469306198570964530138030538892503893443964746737980105672923284002512304937799350375667905089317160344001396239172574688684587662075438661473025070534605356579402181891262219496733933370647677788208153661292106441675618856165850527732809805295605494418415892875209229407128340999813493211102842414063232603800915774101609744974458036730543496287430467667871386916050436719781104312493958281627600146844795040818069297082085233287501709356465304518807678269383926137068047963078428893412593640240903871368020587605830163161322408110635465186320530871311717545000655224319259921712762904067113958737361196654191355105482473353098587930135621193505480900514916748755998908212720319526341015803952346259223612241178283409269285484602673104402340745514458299349579012034157012223766531001079112563299752974546705946400136072270296401529641930564844020698304415135324449989122951971416217216131687552892313176867750592220508551369617002956048681215405494230980806266919707930008046954257796029168965216524496255363448894849626259368241127630524977037539596704427726817966877944429788342996801734654525056562893944578793542912934103565846475404162455133911338009626788832035254560935112544091988835630798174566288587310671851371136015039955712682367359642922379554872575982772064038056798909855520482402987765850815209442409308498331988491931694013847255829668190774882989241789512029783893469066065328051705803240518643221572765352359310478227105219933989636734863987645637249414808465565982330161252033214750388781792528403167707176037774823515626117903478552412488110849867396601002209965352636410172626224231782322586429376885522252098848887377747551716610671655336127218728293191150302694529363300020987245706113393053880112528686383735601541737826646865653512710603316577728308161450848453541273034998019026374386267860890886188026525789083450156457083498456540094403016840281795255891689836299984126942172566457612777245800997535950666056349800617549331616517316055603105675073181092886119308729296313293934672328702979797540713161618289089660358298689958323647615054849095931558786828605302374330764686031994741115225628831948672546384596705200216116498933931606856009506666292630436152147874581442394309334762052486457288460758209846218769476620029)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [696981374183962498648047078115521352323257,178940502614072778361295082,122302606976210525231227183333777133843,215211524946524076824613141,62868275123024976572207385,3763492480381300654490599149850,227304324917462142935257372,4305947072536498461,2831084039182522455194362991921686900746061861032892525724806703209421726707765536,20771663611646398244932978344481094,25111153472895242220771993583883251713651855707626933137592749,19797493790952847463940204717822383,30936303883334081969611606168619966147794841560089557165560284,85080896402660028639841881043818795487,20771663611648758941677901268865504,1366659066207492733503746379583384257024482,113022587363,297427631382437072156185061,2079918205322091903617055216103,22499584807069003193023619502784915394018752736418531784413685,1214212565989171578701367990889923564491255,10883787335251346434134116846235781655507653119]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 72704039203353452526484447328467986376904702449655102745520675022329166381802111985058453134132756520972211352392372949620497087124530103410029733351966165039587354991590338023229427012503955432851926199713770492618670942016628961462827556392187291161565663311640240772036234238910356485982185649293002111166925709687853913396073025797519880459257704779017938429527150052464026719300972328181536007082902041626636039959214192100491423465714992814598648807452212102196352543641609270524042831901136387275653000692136217859624442971336814937826597605430598087867263480582145911698949720130241064694775120322632319417256631872921946882008199990416165079675991011154603812929420384876214658690217259086652094196044098710160474965739882928365983205604363636320357000699421347954544441065250142963910201030668546431181154913956935965331083839377857094511382008868442450322462804728153099441880792248261461797642418293704454557585591734070362444061888965486703040756236854367349641720993476358375444042811495927161443679775228276937877834060945717918000776599207136220190937368553907811685833953281339241361960762128902685627470233439826179777350753999462276570125790628320585822393816924685693967411793986169500744351501230502893683180611852055049310720214999600600331484580620693337144077057178638673766173778095632007022903543300365569471525181362190016869966088701398280915411652336389102699064190673482481419285153998370494470358265820426652454462250510653536266705341938435253566498676108690172238199842066174951628884848137512105126261362322931617393430940057989130803976800053646002507155739779306544685411550944734683139103492866963136688765502454546763596575775915288685766696962694227812140404399041833812408205631452864762882329125991991031646210483614286201279159808981021994621422309290324487020956670741091558544610525939532708530809482904377549391652258492159682769477846324147561961003340800515069160491535910640280505596248528135596119698573653075759225012542718374596743917688923965533183943726570156663516558592797469673520775940494606313317617852451623765435759080354460030150102328365367704754477789624389675257537512804621322894719504208738370219197007339679686421125429646281994038659011401794372625998564059879834759852346041156321703682208583409216461044577076602317371872939992905034181715534992298482705098367071913368142320353421095810849159624225251627556749500879150105204244137023035860885865196441408268168184773518199820736957720998294590439395676744593266787437845193394967159345875301119796957227497198378873910247547672837955049862936562145095885077144667100061802903805242875037089968280554958284995836492605522165183588783522008622100189255295824931019704367981492330249522436206572779638673655044838621056169811309534102162715980901865332300269139092349073313748132229871308770763629331742987790425033966842678498267681986931106871233226898658110171959148356)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2746531348519165428835891052586049242433929770795086008839,143571390723706983691033610798794297877,20365975771641299059039754670264946,170160980676984584779034500592588051062,2535598632218290407782499504760,295012731618618142563160697,696982703249649489134168797501668012839616,309521906696472113339323098,6277850114117960733676976444286584720769455871323066618590,302263924560206647998698208,2416724941175538743136236753653,24910286217362868436329248322016077927529290905237375047586554,1465890275757773586184419431165,263307447483625409515562017151270925590300996638157193550630572804,1465880602580131108274844881671,101555229588330609163981576,1685195795247935755956533771660251761624400797931271709083689963574052,506845536587908310839338866718551956894842219551380531748966847275,335269941387546921162805383650097995459030485574439777,24307684450765747083001012537388141951583464782568827734348741,25312216923787500733837424309922565362606540727415421729657798,3496097423040212474247213241289,28558900489821163023960917284541386,12683189039840391504656623437875394614370212168632794870409595400686425579628606989737198436635615,184316599426076256662156717878346860150322686407648907298534216681,295009779274655323624330218,309516889110017677432476651,222460947289092198444585965,12683189024919844494722675416799339546376739407007702766171520342007593726303830662289274421269498,89891717885499663101631887245283585431185402909695]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 73443436682552508278578559200306802316188745301111323926948454900097180012435205567077840634559644312793100609341284451650049769058841453815823507355675193227390605624611351543023038603438513672659343350077528415425046481181850309088558011594195278925411877078871705282917490771376189382026748455375587716552454877655652764994439958476029574050338977250986000307223653011114808684256047382741734733044931244203153401501015537649738799838724206320730852639298833466676242745073504287335289495840740247497584555563661284187323213871699071518017316358144684534587428607026434737987060019437922530027166919170806123289393148020834420890924240111351525875592921157568808199350167770845921872222964522530154742852045371763551157729504223197425705057661772109373854753465490225219380023972433322530285111245271473070620316197373096118199499195410493096062999818683567330461086943164321646446609803036048210153204473580126162968452375673502196996384904434396129882703424487926486928202542784775012668149573258642623058154018917418698718182921802519587219249100568629543102701386144729976340442589124388250126844014877762168026047136396071325133141850404370664731049724335755888689047211660866739910323396718451872670579641764238916334186848832627812255222191941691059597043633228305874450507015014356849217147408518143817784839124440296604537936510643401437334411784948128109786410498784969898883900369236282831558742395165861153292478565557173051895348118763233416478654993063719737438663409873687114011133062892021946482089899014368375959786962442010294621133738796809283518013148314001060541716887020396738074618761141795956377309657270911380176494910412781550380238395654742168147458923289899658738800962847280442996186090155049424513768266525746410212807242225007342479047595052401006473279137126382158833074841323549261131103019627296503633566932021111633825740730536863949919242033686438729762186917871372005695020774675314718955698871312818297557780301891493563832161261824456017293732591288015455259024220179731048765540778228578215547284956913797331138772852776488235981807746751305796310560656294598984520117596724805591116077028307285915038157872947129331630245897086428573589624878869270674224954990349223773483450548854594457281664467404356893620217093871414271108116952052999759632450776407862849349929656715644828139941891562997690442232446475522122632233390501160806490393781070325661626148583225280376450577680578026493780941429788870168241857678016834161525899564742537925516612785105090364223577199427600198477205783559766841306436891981641800659418249710662104559153684384037850832396307765268347205529143031011758150166927286540812646986709636452472039960272047262252295183776336855706368284501413622526642037153645007454949084305172655497021802025748057252426690610181565594140352842314326378959209674094699703179511707996563826462413259631393524699779830960169996503967543880)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [696982703574168036743981461126198185710683,25914941313977518867621796471161441849294532373502402360661087,3783299521305122719464814531685,28558900489821163060016102583030918,27155877354625513444490,696981373615767788967665741560503438693515,233955243335930953367348563517127808143,2746531348519165428835890728057588435144501604086100415672,1725642297266890985506559925045080401573114838691132459872728239199423,33913100087572523981766689873876161,85080733846266708632088552369308718282,22068054018656829022738511508690123,27747218061667197408461,309521317247553995839919311,1393963412008169172878099115097922611336403,2535596206102581891103826203867,20771663597138697861373962836727009,34536322565486463112419,103975590020780489202357480,2535598632220308038011507201259,3387157494051966757516339893484,265987294922151439010518254,295012731618341065364526319,2476148492572930182280358286576,2535567196015630330859840886001,25475964284228668315058910382183666,24989077542822864854470064651556084,3549146580727158007,4129915477421837873158001612025,866419994678522,79291638120817755065834043360287882895715547534595,284130922385447976535479558,34388009956583444469000,10142403245063541571758180453602570,2535598628086219735279078102286,265995560072326957819909391,28558900489821162807697973338232080,2911884887135191076137484585749963005285316164410922874186497746588964,17526081796417994928203347501471015,5709671412660775642841675329738924394325792040,253901430926938898808395050,23964885522705764887638856791652933088854902420722893413944060597989102895,1257898213499503969488221263153,2535569614457565370476894115122,362212724250218872731434212020020608641095198034187575,359219568896959735714012341004912564763603289193927992,281710119789571284071142713,3367337155829680722554127013178,2535598632220019807639113585979,295012731672595384574825788,34388009956585592345918,30992789678530975202189394372973888,2367161403964789185943174796609,2416681425307079708164027471170,253900692949054346811397444,696981374021416008849682349984063517513030,28558900489821163078034899139024199,1822441188097977417226865104200,3921945176271007095977030374730,2416724952245134518003498767691,19797771170528532677318195191371085,19797771156016109621097509833823567,17525824338735171113240961443452255,17526081856871222749514195301324128,696981374021416008845697781199944704382308,11151712112845340789462122867077162191831749991,19797771156017880778713777266513256,85080409327713050205361769213288437097,261155132445660990427256172,295005647204031174551426413,261158970233154638063097199,3486291835015143842081210914160,1137492579976027754698009832174031612296468997478995316,309521021180690184077530486,2139382853850444818098602661241,84416119897896688413538573676711007613,2535598632220019807642335729022,2139382852079053137811956061570,3763491271455481050865130689923,3549230175824270724,696982703006072400959157512361247574578566,4103816282623949518489261861678327824063550856,26947248841655000087922401547243012416820540082073918112876337636812674463,19481311094466365248929,37045277922313553991074,36454045292853947487651,19797969265108021131307258585830823,20771534832029731627527569276622249,170161468306633891232992272972762731946,309521021829408666232444331,2416697142818636353835506488748,20771534851374907582130056791610803,11419310148911515955226479741719239709822768569,170160413363811540364402269794306053562,309521022099644417903318460,17525824338742845138919611322619326,25475964284228668315065503156458943,646566867849465552201174915108612580059612151710045633,309521022099644417903711683,170160981271278016495393566037111690697,2060182498991701489093278455242,3496039392091609289092491400653,33503214829785167582670,162184964378315538614845519551117317583,34536322565478410048976,9679204061322215352506456779446945222878877153,573441373022029396984266271009471531356129557949925590875189917493405024050425269531476899866954217346559]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 811414883535787913446520592586564798190982803852265840919361015735405723230757680370048726741255499065855180390571929998578090670018626484224979783405512145359437537475525427983112357997087793189328303274360638510539400326008062347329824285196006686396516728326682434824400213563846037876645178113857224473348583455988032524364058150569649589689873452484877598505250483532044780778663174281078823975135980298056288907169983232352164652945481876130721499267514701611317730645586824407219323384155852506744454163544956695367762562401434871210667860571510919727529930878898318103448034319171335456088742562496953902010512092040813703060783461980564164826804456936823738702000916133919618044511125155483863398700382481330027660389662825321001942341904787833077804269709814902015960722304130842770202031264140916764823233880020753058439555262110042414801290928172275001019150571033715561021638801755595837960968850613310646926073134793034810313366624392892314488338997042759466129210927281326296355728522410442622895710437573096184964576734273412781890388562668577775482022197080602136134371379585514180998941864321594359758667764059721843875129041101425090782220580203611512989356652441317157610516845647509821858935685653387633180829100654538682938943548258571018057818695066860160408908346478759526862699866102389466113651305953216001897481608123622277438182961636554215095789958143998613976085776149662473028466752839407140577447059697630513981988951940254705253858848409247068990397645092260817676334826127046402115813974495326984434725147314970032889224418509882978074992719329587423455753802567609116345622622687463524301878602088659037133480162075937963362581949148963402931981430544714484174465817030652350722476624119063180423825843755441932296287918320029099813958255388939002648446543848628359047101399338207282917725813661446159301648283915128323362317491453498688146239002822897021978466027709642494529784132714528695392989140863210103582268429279500192475222810228318491916675536439113818238805412283887445716142121847519050762335335317035829569471926406983815648314995149000479271597326769450533370449827346855461876199857514349918698220449683727646795784412948141801036039637543060702583781006816458679767607383586884296388938676884914406512196450542940429446501899617086436229543247063592371374437793018327236480306830908389583396554450442874282545586758786897971898011468198224534897558595700619094421043715700757465835737194315697816525533160067980905534272131759748149575694089690956666478488174599913765687105615159272320259404778648444858755241997460249985132441802384015422093230247733916014649303749729169284457789488177316036977899095363780448068786809351448860200231079749151646978461358895972553028628100363071002573729254218325018050853767694577014155546554951492833496474166221949920668237188751739966483888071104968616907851955842174698495985506832944431719308672828556021985932960007532911210559343593526011289959943803177189496293697745573229611397212854448828685027473692316327054337782804745833324505887459005943999229205024766112084091304972829276991085074609606757198543892494694384399848659311920004289449779051270343143408348915891645618289641160833079771152853152)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [5709649618637826517262840260381927740719912472,454574999820965605759800865,213351479155282400882130539420792575597,309521022117447692461954675,5709518937579396687653743617495089857641731713,1709696924710913595497599189044768573183621,85080896155065975563353873184518592164,280501931785632422989289237,93547256446837478030520227552928802510721870944031,3783299521305050712448312399648,680645159194544260190525862652537146759023,170160981429739171913475427244425795442,51427436697703077058458224817725162247951180806854071853012881,696978713618273499355357021874203723978642,357098796623152476894711313627482447723206475233107030401089951685,83083890006446762336782765420888610761,2367151726802740031521340151757,573441372888460898279015252240255027921660199917919653867734342383397755054569922639852065344819258873855]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 55422995316247817327989109992195170875681505621762406539035185110929695247359925221084359691749459346894030154284500004921478265024491660547459814273617622847829701634578079056940804163492843747085316313000620587253498442225459240663374194365613908432696337158713269317795606697826704941109969330655853691068878600974409818107314380391791903096395456129921200537028517162609790830437001337902701743588842833116661590662633114044389890580012658647818865145662184839731849148194265554654796865491770193568217122412344152045245014710597875716752984167787809781112038957111666814143291422001474475365091264920088166655252679874179789771262366432280033875284741090104716960724581159337070589134230642093890439030134975665743085978532550994702949896598963447891371428964266534178863759113397268354585170229485232971267795222557622299480457888681905324194481234387233839893369150660204194492663418141472013243767600220478947798147060581110638846625216245994771839196867527345631736221386654857006856342869082907593268541365074582029151361793114993030815867631812463027356547546312346876517444610465142697229443434849682650868251379254729100750413467098463515328177196943831852356856773513184485316758759435456787842072142798349870590853724217393541595550716773571571637912439867467193841972123635273758180605643450424086773287878684685088507781960593374165467122476336640599631869478052959754934423460292918313181165476345100583501442513296615847642924642895856729406410384675507975823403904152826123425553106074162542681963828116332730615814370293255818640183427223150360128876455153205187304066284061388236845175760704248664409749904203872860775178196942761277542049350311898553513929847590490160693866709546842588346432970642445808812691016163029042968404407325759351533611817238109329399694916089498364166470557664103364900584645554179611921659792750113869541083376041129878760060723235434210278611726613819081852204155221068565714491941074105971935318343340063273672206046395375829064055125824949979407280681745391826918419027743063445338741734266792039919769614860558625190764139754072566921250691249362242669343982951480268595640364432414702327041683537193435428967381180542807623745544600363537167839104478989259851653299227346787359021785011371854701289857412153685846851361776921243583395749884995047187999515949907050155461924251993488201422622022880345145840826643098625953793529003861495093920229988139038498055163120914949716545298061410227318369282502250851651256499870941005964773613141705958953090801751334529923553579602939580285548446623971515482288748172511673900764810763898378788902622013346411360830297394300301095495801435842075036876504917640935036381784235785074783322770777529295639381227396330139789613329431929537510625886104309446743022445354665820961712121330980336242614493336762841258829900907157841599716733505)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [696982703006042657753380574843540115314737,14317775380219136732754224898269296107404810307,2535603468218554270909085997208,2535603468216824822681478060185,43590940981873630389504557645482093183058826545593568465410272,3733781910583005487027845093603,261146278386880553826670820,265995560090341356329392493,261146278008532001342773616,2535562346734827658153605880185,309521021829217316310243706,2535562346144171509243148294526,170158708690548393374468855187337173387,22499584899857915359340743674950535015979866957261553858402704,1339494962966751908276563427338598570973607,2297877862733449157974850951593,25111153472895242220771993583558723254053492117091450859444680,2139339323665582940298316536269,1709696924710913595502174413925013500418510,143566684818381188509734090359981267419,220752524539251917568508314107149060180320226313474928886877726813827142932981,46052779098773222210353611429124544247279702272464657159338849151847717375]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1081642352277694194892950738858425374480937415562707951607698456608302810969679486528160110322821169162972503489492257882490772532712936412969867863400252652050708738939096553793386464436473856419536239588578426205646601327078150697054359992386832355044367520668886525995238360585711986060265754979388996804513296666584990101849500482407274370300524832947909067447720218839395086301942942924826484815571468777369527473244935209684836494274929334098627526707360456701575602659618966845946038744108292691782262520941106842986874627640961861058692133397951827610575592637129534920007768745392074319600271881909645486698730634413946437850759205607867731225365285941783071792463570836649727798672439729475781692507029581596934117453592989720046691841990962809091754684856936335015925608801329107167331881006434375992825795783420268646651966451525602612665009706793248470170732433871018126641300233686182814915774946082567873230472435772459903184790793647976405577259074499068895932465363566682366920900381851159671156566954022367836923548242372404123625712389348265058869024815332786571749568836058833270501200267772237677895330579099548737461089880809474675197851912410455025840883397007340692991425603458151394054293830483172202562316568117895063236210217631384212434158465349987275356221373519771142956909298355136428753646638482240170691474373321818231269167207199288066654614364484460205214873219314922375116884364329219557354021936834415984226347611993152154040120463369028209792140311096344500295073083069926279894600812737090591607645594277446331863177383874654838280813860101968704541879749654779596309037706626210071629536870058009124794360445753742345727323264854321329264844424630536263526444679915607349093031460590949255746456939561440944406781495484624255774455644619675529886077177419556872176005557139797891381841814052580378956922735641132484545865177063585728003167791917445248269929478904117253040336638005025712413176914031206355016504145059386453292013366440887114999210072835336128496036755351778073354299874071095260576822553249215903264803684365321975984603152173194597415885203385623115623273555714584926006864322639552596185984218252641640725391072550866030610130985886103560728013683191054149577095557171419270878265280696686264811467114100113414301123221661765301952173450516425637590749768292881104902843314047555466816804037126309132552527683304266445705497640985791493188682785205901961415510145119654896119604071527470701463976437577614456798851025053625779013309429620696881933301930285192824651419867945308091285981961412741143189254511814159833939173594477125826819938385751523496533951221901548910680214881430109090582916136208951558629207664758350059164866053141042510414224404330677628776382344245890985993496301182513049494608757404713017027683251072524913694277659478952716440983030274631063435231044)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [261146278368855160199469591,2746531348519165428835890728057589644070339235312807860806,17243261644340572115821318540405456999384177815350005091356977684378455096247886174819,288960574339203587943062117,170161468306616960515737064056525118054,11419342834629717435670828586998769538481216107,3163444981692857663038548775665190426498819335436882041452,2972677039846906477,434435702717626417315793116398579936333554533022052056548344388206,31879288692395890236016,37783165745836175874673,265994672646913230212192882,28927161102461859158643,32469494366986883979892,261147016094469927641078391,34241048387993196059256,265983899748374183834049145,36012007788691680156288,34682941583427567245953,37783183533699854129794,37782895303323702418051,295006827147074182463675012,295010368921936332549577350,261158970233192013135501959,3723874771755891354516119673480,454574852319145377717312137,273246162682239038474312330,302267466641313578116733579,297431761831604795537119884,261150114426746624975329933,261158970269229623964293774,261149819783396355015105167,413471373767621662277950096,309521315283707463119886993,222464193916022786269403794,3387146615047755792576671963795,2436527156283483226676721900180,3763488853161210035821708499605,2139310312397661472357356460694,2139414281789306021509197716119,28559781940611000341638938524408472,23123214749892437849155330336512665,26043812374326155910078478030625434,28558890586300848794992708804434587,27748544975167638985794910595898012,20771386279225018552927245278468767,26043852017422370636793523790076576,85080409565396324542186070927821396641,5665020908972615375894433034490618513646574242,249922448552422044208484159472370604707,696981373615817339213923635121848692038308,9679046146374939158731400520604048405415123621,22529039199842916147858411875490723410393997002674086518908600276169939622,335269941387546925815346777624424883391845369385671335,25312020728438943713367049450198665158648584301756698000251560,2416686253778369719493290154669,34536322565486464948911,855424878402225,4278468282136083506145896520370,114094037683,111947930292,873017064446645,881813157468855,31878153758902320126648,265982719535091023790267066,32765308862096431930044,37780733498543997508286,5296933198995118884567218261621958774376030260889066756802,303472260372298475667937988,261155133040171328833477318,3050387024349236269296121993927,222456519457936985014426313,222464193483615634893593291,286547592640418585009412813,2979411472317904168339797732213624563840005986493141473015887605160655,2535582907033158461037272193745,1267796893830773849479407360723,20771366446786321243175550312143573,249919852403992775761147759165726055126,680641836936118580722468741052016205257431,24296910742594853069009439096591282519780047371610028355935479697311685337,19229903342308632714966078421949146,10385792160306032874743317551569628,61151384498883296907039192653349935838,357104622165917704849487331910635690154272619033522675643495045856,1203382021391119100291639982768276772772582,2535598632218290407786259176167,84413848218498642003787157114675288808,295005056259649692946291434,27666464563740175296339029747849963,1339513579948089040129841248959328083925749,297428516934245581159389942,295010369642650810051091194,155538499742175933069696183466681719551,4288379048182891887777912216385,20771604154241683505321800661097356,2139311517338515957516159867791,11419310147574498602906571063192827898444438427,22499584899864857625933428349842249982067172108384795300879314,380176406250062332561976325256300461692646056445008871,1897333907645476298596771163758007729902481610253667742600654599366315309059693567]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 49189644026155016825484158539929537792260008629032780357707951243757976542697465177250864080582203114707380021675052925038573270512113471110756120190074179440547931573760535119393752022541607910604945375801401106410387921274517125905745866667763269287959566671460722899761256513503928654266610673866771074972906668090253054155286789019660459659533926456281305856265880045432126112306854580954402875205904570874897593063508150528376899309788257982874988009772800022548203574567296011347435340993577552123197126887551835272833467088167021694490196421936738562831187965935178383871822742781610733623813734011926851676921731353991231161259661331207917755017385151274691332209433220822701248189354132143588792981153342632477524641984748482351545224851309056212847618576156907613119965670351693175107913285682906611307672864046024081724062362584877629648241988458699409654294945531012176898488388267452237036352648722811556634577539537112028373780090404066886595876181178094524256386484202210185827722380756118339565238622552859077446199439432653553546928362978554338869895421085888780427991534035450268741799701412504732256133924469810164017674179101359895286640539011876847626993568603563057354329133533139140411320346362755805522345062836851179079262775091783087483760409643869247971949639023651139409649535174930714601791975591120651217126463950250425698337908591899333308355609020264024342257635199458624452068776489868188165543596995796351409110519363024819965374032545730047628431088352575131521493842266618082936689464821254841195867131226054898947786342917407990224957011426889159440360921588499956986797239535218529226830669886165328437614633410622213780412850868849910531542066832494247360515501190673635805612578385783685188172227936221207528608129542756833373012057857973453811277620107274826118407371338914932521610593577057047525004009253769513149442292326683791782333215306976788639043941972852589786605809714416579095797810882559490769069296061085054984704917523325284683826075658155784456613550022975679132619569231160711815963388714151695680100130392868392200751622397015197029114420598968026154020574215052696960773176793448130087111094919672222700243556855593700577161726897768344239442429385479212302930714168785452579663377738325953293285338330968166483976877080362202820503319420704940244930664464553939952454801273474342103869778338885188141189819661424239274432706834321848582569455598590341643028002139961459068733613860870415142685563220892680532795353826137512699323768244070470870734894774534108270437210920804230113844783511633954132512553881036730748671562917122292292704968192419823743905833144414589820404555074572222157422973853837882369839521081558399387344938646250416974580697645321782864743768745133462475768192338714773170126581753832865118883376630799685264656794714988046680448880056786792045879085356322951118486815872761090408317682366851226325618063253611068539810823882440134132999305877953185236570234168264350261187606014021875559596487780600495195197785619853605938216743389922276582847745317627094519965452647073716637958908523467295064514575556121755551651320312603427481407201735476701469142148934098542557402948876033483389758708693041907557839258614428862846631303476822694459279015410563888092594624949387997)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [84416120086069619604328332739973504015,33832327020620519832999479015529490,295010370146974807775403164,696975387951878086046796524675807601908897,696982703330491886769607320324698272685219,525619979148453,20771663611648759716404789316115622,34536322565475725696168,10304702164987346168193954175966377,3763491271455138766296455208108,28640030157249989430477396732697776,302259497341694917129952436,23123214749892438353622262155467961,295010369642523277441129679,335269940004780936137193692389840567332994423141588361,696981372074324498775601407787229225442699,25312020728438943624164068656076172592505711211163251976330636,2535528496811518125377856494991,28558900518836120690606541751967120,10142403245063246333712832389963153,2198811229291168968606778940818,295005056475738919154769300,10304702164988674459927425531796886,36012007784290412420504,295010368435477202705604001,24307684450777074701950342348362945965929334340060001570545072,19797771156016109693227671639186866,45677323475105487156698777694794961845349824159173,680645160006068428930598648413901045030343,101557443125555262396718536,730410663794313753393846797327318275078567845434252745,261158969836807070031830475,18012919142334065363773543466425804,205712377349601529421069823500211339661438247105971503608281587151,80391957368080680041390338171469328434121346145763,2436534405707068896059181260261,89161413277764753976749899537637200881310520368619,3179184777706134166669339155948,295012731402225464567684590,93547256446830831565884090349000608301585867431411,5709518950208928896693866175994349656134278647,7771505657071851833452508378562498956481277032373587411632079504451303068211226238463]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 9677364180986165846999923640885130643024941713890723481286884095321237572796625977318604922984680946689031398243863783846530561281012219093509337402575649754892155131726402232341982709854651381382993418850706149351214015707965381668710953848569082112161411419851434083350442106295740803611392302057869306976877130423291534198969387252854474239406856091236393863068497265666208515227054794155068021323654743579741604076952588486224839738588308433165275533145812704128552652548722850129327131474812024995651767789800829446430556772740861075754990351384888113856330710150541008049449514793524363761765724588296154971139318595339504925406366127447660240422743783051589316722273967163438339983519949115690987836457758528788915008317677784069253450800219896432644844774749325132928042935160052136398472639222053893493382581670636634369482822565653678842626573977186617454602849046971685952754570674850984331418749882452019451358995574893162193029369466956925447344051207851149124855003094648717646110823405409512680683965060676096925226736528868811462610026021148535796446773894065113375681635097966778636234390266248877244244819805279801887983244495393767037613054366984219723832786148446550686176454916693212096279306479285744896305845319271646904678411181156522173451278449040416776227902983431468368132567825611472185879751480440204441089820509035886593331689277925484572688635141153209924102896505706491435746033525199130627715236086789711298111445774976575676519980511321380672124546531853374128882042002807398119773141301516855046477062908474121286096948756924985644767627769234173363234722539985631512687102634265077197709473583834345803717180283421009331086594496194995809169195987545167014116664153692484327047730546310517401338664359712869666287747997048502206006762778854264255576626188999910631308805730815484555723825396148263157133459225544904291332393525439531435425859554384182082599351677901584263419224017617591564454493512196320223781263846668540939285776669490006118405277831087109121055776766959642181912509501783249277544330839529859806091786970029311644803147150023530110263069869036148790851358162679516423080019611311029420046564661600567980865160759986966631112788455559377867021536228067238318168022524842778134906355581428301547866235277804306960134627815782959043397792070401987993828743134713358184857411452727719941051581225349036937360109067654816434107265379667105626715726957003204744793729630379874677756276156672109511037214392416673389444834839648300151943776079889061190448451048359251100144338589716036256206400786448104200688996450123966647790224068601251672908525249412810289923373051196275195312032276823611577025189182246945143810551774820468587759376781735457033271883720450958740082198003548750105558926013189530071532485532108484663846076503114524271757383844763301602919961135354058016757953609897579429269832487630824547986203890078131586951524717234762344972798064832160831312805416151765634072086367439715985834340285484560853341316926148097769965186828062562980)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [19797771156017879625717491373465091,220752525024507915692014665586102688493728505762463365873441950995983446203915,2416724952244666249195367849484,2198845085706867772596064837242,295010368525626168585641641,253896265442083553451728554,5419281415388241115437862807958967240685005804701123370668,1214212566070271444894649358318239615049410,36962542264593833550520498448213473238982211788616943695978186,2198847497065253061516075753163,196317691837033832292731566461314683692312582326958567496518732374077275004786,25475914766627096899830317935681429,5709682307679584487682053929564520142815027103,302797146231552688830368835280473527384796778301844749828858732528,302797949921290095535935283466142361837876229932214158673823817717,696959437215928667054697933114255400656886,20284291494975577000989612781297659,83770964099717440799291405061007805334121689576240642682675199]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 618468348919618752080300645897029637952292200842457988662937493053745606606376764460243531659413237399717588733111072698049215583287141869764653641537635214576854301842016403079143697451326722799796948928896035675955112156814099570229524111375638770244215024287704406979530383427104673007212573039434405190597074983953219443358307540720651087069154405034275847501400237811514049273052230642076118706281314146429940669485645836058936830896889455906394695300236321252784964526267009486925811380913706404632999440784851117562646700054993095695519348554031816031746395491148068144521884133432169486078863111331725692165422333464558136483054017780399922604970019976263231037711592407817831688635829680071920908944420500743174262238979106445433263367316116049919163012800137989678467254529020901748870135487666098988452465491235084387211199431993477858093304689525109369499995185145773235638119852096305271542816800588478551585718651125655757520141542053718094270215467656766518721285303106547239207483825080029241859593352876844225134365872167503297105594511087761211809962145565192638794255947503559729778936928983197707825247394754941767895814790248416246659415299299105171643505732204481846575844871784343459304601495312032071140217289827404589062761179084938542559185912802679044281467566332580197783014587111885427201549025141556894059253818259043534582773033311806566557834666103137502002936347161467244350415521589379400698052503530267204090689763050555552085485568727610857453072843715109290527145325688590565741879145510611847501242346051110470034219292445996017207254762508534659888466009125862776580948316897207878195135779190575791982440943311671651205336382126860318085384060514603553756811883903027901572460059140451045757593356526677191800875937810310858902414650839647898303232609813517675445695975812580041817363001692922003387751123564488551010252846817250161203357109006978260420226719457051048589037720233341510703825081232501471331906307460832349286939528694348083654764686823084498980752355979058311745145485916770289177259802821136763626994480265995579220070114814058916413685036251557392803965995142349081477625069221990512376268569206399438267779005547108276893483965470599367604145384201179001851960024350207215069354038312321524465594496281793868993793263419239449479401324349310943329744269776474995004663696266718377558767044407062702607924115655774843231628770705173160538452228585303559483483873794188855947492898553058975549771974882108294394565581122203198931803160459263712883316937220028944136358767507949979840642697347779964694418895087581432679781359738767820026760158824313407829572660591353289154571961097992249253057525703618276896257038053139778571118721250612389104748741306890350651434986731266600752742443878342929141310741375955798753977318814998703763387410772607747703876939990867780533572368425009112007172744886985765746357549084863923300982)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [10225780077765292870779139164777660688560818872898835079168,22728766788543378645032,36962542264593832703075846020884995246431902714611914840105248,115805452528165165056278088278974195918785494973650297727983952664394052559198,115805894361270866512695239781351946941174524252632760625645159080667222794593,295010368525626168585642338,115805452528165163248472788487610135934078141089842369890505584658752112845248,401525611571277135588106999289272863541156589308773192211970286019,1802643815333760995982570381765,948678267773458447697958560900080381045106590363620355423917846667279363735970303]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 66300211748396321045615704544365338076973476161343909459735403932636505201919678929702237047639467873147969636091114665342980260576438484025504614653011128459298398159101236060772336657532233609118653058973391340090907472621301442060463314310893253117607215193025000529870408818304213602628410619065434373747286662923744394470304086378248033829360773928483081206357890398500313744749315059283989873007791883075173581444667639303785672586942439911378142669469444112791632664414588462700870844353124188991434092480610927676096829041251779833817664459864897379867837612253415282776228863578139641947368809402313920916315529927768489847027850800812496766056830799662488290853827670996711476944697031460277112875719496447666339162993831784664188405035253396296420464151399421170306569928692269707901180736951298775937902332381394919563249297588959222717432445744664275772643905994883008403074103494432897612825782804475311385852548004098694201389011720847838810828927816400555730382081205278618853466298790430485770791650587838989276613433078973906684634546561248155876904215557740055274820826333753669332504909794195129982605202937333969391342172049234411498862663442194128192950944197514467527132262091052896380429228897790837381590244487496743764926929749507570111848730380286115666173578688544780225077399692893202766309802869648473104548954443991547522382915450312730309275511958007773048376913066191011438261726154561476554771306994132923697753116610472414249986119221565016400487996017955753793929900376114826599209417270170642656370532686621517881718565048868327323743049543865730686755627546836774988161817682563050948649794818769358081151584824282262840609422454974151158539088496680747961518210936955256065417300503265654029031068175080151200360840406586987780594070646701989572552096874140321266933149438636158088971290292044095627165579856714837450932014457928877036524743920973048181936271701675749050367078239547051832896315511717997050723218337448390147515208183575431326117372716472485817886375416113901475688885734105379436845048277054673863954565466451207258755575474158955839211673138249509106107605702591736761595179064347984956130470889575835132919235271486889802160844639999532158881670252289852394134376083767797322876531364916871778895210392506772008223621198094371076194003720278939546293473211735880660321929864211178884756484618139479628933256774770231286220131300518958177348193446282881238658593916565415237632208253449216607028520859445358369612640470002529816021947287375334247715370782679391117792178780743669386970834068423809528942672404316103885950572947972479994087434768285419646463912542638605414891356799288513683211419970358971388440608041288054051670427612348648452170700685268644698685173480016062916677541347555003086421140896368864438916682454839119214614836113655806076767663919530014562513585988690002916)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [294996200885657632695411223,17039175239502735727575826860630576,401525611571277135587482578423714006093193589197139038089802834497,1214212563636124828734014157372626532590228,36561960238075804327073702581220056841986564381603934126498454,696982703574168036743981461126198185714349,199041507537652372040543465587811366174886730752127240550808363355463626416819,230931693194456982004687607,2198842661361938574202359800717,2535588959042431353140838294414,2967246637056365610717897038255388421233857607679628174309,23854592354558159705954988398705072917175614358447324869953175048658772969,8544942329648500436930422653585389305442064223644214723174947174939057564126838883608489077007354,33503250873961659786239]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 117807772340864656394295766755296703363881123665548912411218686235845087088793650081704024602885733342615394500826166690168523879840790026752727073297102475159324858676438876806993230685322322232597318268877906775256285403197655090627928340917023266175609624056080317952163664953110578299261457452333177066892547380006144378490105932118628542118969820224901483627622376149218375003888433685458659447759941146994823198403352971012402492020270720928290663277540257267013788189801268328165885018154437871777050092972161863025069625044457367051819053193535288649216396101777010804774485729845958086739732578686281721502408403225803363986366795311358932540249354858952107183036360478084001778535507017005013982297743631082683017007019190531462724272800190754103186511984177487375765831499978938692649374797169062506660667277153038377313503039151051137318213750543557659265525646056573374774002647216367754929052617063624160102215861968319218517179698873037698141884628709639525808437086788270330425556382099468198039651033030151422169754388069074649841840480757716860646905333510353829676806655873630243786224438428120486124902562726266000595816749788002871359340066617774455571130129203890767865104435973621727019096421278270839067421673891589263720305351544494933056472082960608347107560750891424568369806417613954067920455664255136185796222733765401373881585497592014043234945535635929038720898985313494123159468855948901092214416490716627829898720431063280728675862013906203225955105444875113183060520377051207447348990557480072824260361625261206201564224845389537694007223023868972731108559835822232470595511508613425431023170865037372899634093686150186322693108778335481779187394772156553795717492880973577426320594803773619420324988791634202740295873048090277669166522972595097179442111725052912232555844558924179280506312586055003282000279625694948297641987402935574348709554228331405445391334829244233447145142191572053952764725464624525171987368904995159309706280638189388895111076772425103580246340554095714064726270881265753028669635089349656692242878712011359038633376972718696383160143680315836464588538194145401802106304779953563922903970224168744287920277274024514305283245464296567187585524671624590233267111517713392967299777204493250837760558202955688026259533818354674937640378715577806936180031296924369166386314505125512721107247606695872774392500405729180497070111955130596264924141932221671031383648236207257870410483264340652253397035447953101751677710788035166587262535060365695241941067551033595507880461948449086198285012511165158943460224789508425582548423117836500656481439354475431290519615176973806022787851951946888960764645638843966040268043573862094918112859861963600707967105903387596733210216542210687825233571930786443741906329343951436945197703426292236360748090617744709717439021476725732722429808528497679035916336679278967238596144027360690052940400)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2746531359845936933513274374383610230704985090231080740114,170158709265010602108694607722730972476,3451274699006853140911180923676597806368986446945117129981373127746993,261155133310233358740514226,114901268542764826072512678433795669957257321446317860851801096627511429064117,51625974518100388238504918781260276019181694532009674150405558,3289297809991657035580453913475252306631063167540846134566288135448026,3289297809991657068505162799265833247923675078973270001375136463611376,3289416288730510029780649535003526581296864616257935680302950549710331,1047128503920500092886199395280971041216909693680709267145409027799111087888567729763163465215]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 62171668536225705209607964667810182864305064832989734970950078795741228985463201491671396879001455507577136626236767313231727836989884074372471729178523560188031178006084103201182416648569393932732532346182443919115613646838311237808031582018075551885610397344023611555295292130039788994727682519790096660977202843371152437694775254585596720909215770097389153325225614304673691678431614789601647481932594771561693546119496098570107856196926996792902134835037998214889097855839241611362586195276260565784539118277775515785628225491128820793779196134702647715691435940725228787146720386730777636972257269490222097187484072868665339410241618639427456345228635366588822603324123895365540640967870988918191417933276783627153771456027724850352093804883301177294329085042050328647587912824706261005066532310404275321244540609406963643052719746109035824168790445615481282019876084544517622762733426109365074283000365057555226140922512057557802588272115144112196155683535935648251320744641381547493620913471459250981718633814053337599642309397222385388575875699036705205840462367672685360423133674601935795700934025722462043097864401870995109952217955094562139251907855790502620605658329320551029726418903039949118425965265161870449496391446576353248064207174787866851421840470047960904932928574674771242052460697240300716336836418041043305154604881915830033515201684016861660488110957320901562540491509974792264127570874470912260128393084841592030111577641648111180657983175031552260842247507691689564366735342673296191656622277452702703465601450802591138530749339242253464953174874870365583789381894321375855356500318570502194180024011048520094581256802762479467772253046532626229360038443041748381131544142020713905860554048663234109540529436656945961278480076343513305570139967574613823526555877083255723994340614652329899111264486948315182640750572956589237846352173153997261377324852762226844701894985183863755737102438027945078956446239804561339143804476327256826314629705306307135047655819627406315038954196914659555212284896882629784946387927766608202850279515143302421649956200923738622002178637077726224611649012742944815558164971315684037282495323918217561258777846928126910679571154410023245161779565672436204423178257975300649051666780450180046809699541840190676560296520486666229638219550695417493545014421442175676455209802499631142555305564716971548995564263171550111097211574144443337930867880050358865885377577309302666444665436287810002620665668595678137989883446143217453386386222019715316565634833952928574200986177765605679062587615480615976008582330183660077997138440729994353610533638514585570061048536232563569668668022339511070245269360557390328285302611521655141027066586452934129572559144367853987255917437514498294371219850742782808677904034946363353071131701352762342750404212594355036644823328141683388281069545881180892169610893794294656985439278077)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [22499584872919517180057541086620216173308709258913453955245601,28272033535864126411207428087370441522259323565595043527871183096769832494,335269941387557822826456222364750948802125547650508353,3773395991840137655824617072256,401525611571244207589905877080578554000395588910477338949460584215,401525611571238216894694457709516837096266284866379769281966925658,261146573516760339553347431,3289468944876344299394532434256300887069584441925091341232722298693491,4288379048182891887777912743899,3289322494970742712056780641999053282874640978433049952624884272490490,44193542748477694009425478105001744121465180378562465276389375]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 35157726316157955688550455686840993777626735211327150864650482003203109687818657212436498011834169559079787217143080321966623335527820154365462473222225856115971507049053035436983575732571900417785520430861491047734647013018436329476588880848083764002320380630961473528286442054052780069265538467930520058522928577677883186417770240184518807616422769039976748839944337665136351770496598324450045276621379499967768189628464330264018560092860580206646151229183593203734113456654099354875176967539368000668771080502983560078531744119904495926185506728193662187699372766915942451325792059589114569231139322298502164689642666234016971880952318687393827594537616104948107671953342105484615193755339994725729774680256785207333102112733681425420839216405879292642191946933130032769904586234509346157753188501747148026942613233435211367143376881867043189435013765228429856167140493059278847528590381279844677726388868292910470571493824981461649404502071346477405624549623779476633165469502383926215626799880896579291585102024949380939048273505197007611286448175522414275375606624923695859370903952019207486268167722964824685585118767183579997541528216552962849286931711138570018128990502896101355076905506170958964654590155428399927249660582382677399817669015943074021799986959111957428713958095580306784697934178160426209236657765427033802573208095840947274251222565378382237954027033734159300949931279606613175702676956267469560293625294706602769032045170436676874460244746608177507418290063182161196117285342999426835730377238147901412720649406320299033983586999257714538199846783823452546332365867475923215954220771032002383903030264561222311462545795889471760656886461650150053522277425497085934892609590702043490136030098773553953084823374997845137026353944108742409148525189785193857054093859272446910878559078836368604010294434572065823694631469991404203812789006937492987204277176442873353824614469026004942555362143415297391828454782844542845714000643063326734698214253737046986575348246648380279638241688056965719137237848515266981614863763872137402102825326821697625004936074163167538735832142963503539216326400901210022143888879159289147596079000492038094187745108909586952147486972828924078258644670195874290613634599003245293905035524045291055445781751366639819301227470111195110624555974581662229283263527416231509955504772677341895158507995074845301582437844074986574944322258701552355579201695241472746915391507815102240803970942575719985438606627728179797688074744404387417639705656037519720717603728213433862609557715176565457846050887869529723337802879149250114313455727352141639904011086814252276122354964094571325540377274115614052607569580575094712083558987713874542855064997394834897268219094427212739552521287832565725891299292534912334992623139491427295923113859140492968323956971501)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2535598631334360073257547163712,2746531355461432021520565619772555731375508379549829589123,295005055755220153918580873,85080733846266708632088552369308887185,2416724943979443842336330508586,696954784917943419850766515666373256735029,170161468306621801532326334147916163434,22499584902851070712594432851431681537666483760607146572933520,294995610878112840958044574,1712162325540547972949998127731833492434578124575314975100446030850530,1637877306815580699011728316992828948427858967987414167410521901482556833814440431,1393960087801413921185279660305341567789567]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1775739442324407645401928395296415763581410828827588259906704137550952942212484117394156470634064720650409470242218870566207030297395635737408202922123550540671281065342631413001021725628383578271810762459965988777028789763537532231900322315599100665988237688663137521934876704921076890309664372282223077040989320515295221235122420556112606911936140110935871300326576105993594015142807139906408379256655092224906091418309602257011634766136427393432274833092500758602243917529573555501481027655602154064247965603758732876342298154498622498879985796657261714945856192899907902111521687063564416050528468337006632481701141286336957947968187857447972678411439437654064135060812652455060734043650862044301600482876277303334834789137340571974493146087143911173759494355073994469567286516296118849861162756805896800792620573933254092205754642124950617746451802154795878145127552158178746278661224633472217840386306471911715737723890205427178684604853232159410153279451975247712361778949746053206130420045393114258093196753878502225435504909966782355941474278144368189275737003936414636971303945498553115503296110512642077685164858396204345748233212968460515582896245314681742777467658269423683514708034428181662752297016893534477056915421022968749880590450735776593289508239705441744707010952102417279680999360968390867184445194909647630128486831435711987866062605417071865222045921325136906280788744719425327129029449214411184582493766299250935540005890564102761481577251107306518519014064732538226359387841970163128344022860624093929216997483868664731963893511533843183231642080094128583498680306633099883016822300620915149346506942236529183949547545491534242107111705647307994198922806068434949197507544966362391456663123590900231087324964050098362335156816126470044008014189454340677974433904339940835376518322839807453953281855986567553356922484376359036953044939336954034419139196574171152120397841650939644941633890509001312942582170441829976576981207506318991045640191977482567975808239070054234231778978673796018459346286586754021864987760437865619730174860285942135388588788806368705391864963744619041854323446852598201554821370053370243103364217562042171428615720774394569744963128213323926739871914953995955711161517798779007593991634292021321312375894476169280713810612719814250434119484471542879770941571546056314274052007378954802578685282887356567629146963511253178791667470628541773703541178116241624728996048516867162429517015326256857370977774586577028681311252549984270202327537224293019785732510524008368032157429302914116600360449775582936643579603764774027620223593657087185820159250921475267921344990478362489061999496049727367676747533327307082080496686864602663275483056377867517473661484314611256821141938761431208104308367607670354610868245905601570657030445105181020687282332447843147325277415847693208374371739600626278538709783388564390)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2746531348519165428835890728057573927739518325555674376855,24307684450774516226640360840927611524920591143118861379201879,3065326351671782497652831247993008207804829259785925192556,696962762638974782829834663941942230936429,253431808644660963865163812382437700306766971315114941986466327436,121356584169810802012478970763827187328870649210307133833806473819169285455201926650424319]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 38643205213505602458293939483637075357539428849558262065179967265583397325963215905086691417559176240373594156755965007097292389062268551356523387200678989573972159476126886151147801036405063420513470564631686956240775447493718924063471531299447584851551756852956961937018139333044517580128805568607098822441912492701065829817789584712005555846970111737670087294301570820928108984917927357025751808088991386739382933404691547097482388410140424367740550764076530983799947021402205382369139928662786354472293268582065833084979481405237021494392209765509052492588348071594529048713344919744259339831559285840075159890876693193041058831841826020995800450477322394951169697282863221754654422496525725274882073320578153448134891296717487096401861303689213873401927085475775210061003099456064543226089597975420603801658098336175553288612462513238318533419695438904125276866675044525618984130564153859661243992753788974125808395403262195559275699046114098114162234820213107301139025682703165960560393065308803555873390546392389237378829381763822439602142342331773452652293111662203599443066002808166692966572688103755368839046301128816144187808459607278363084413157051239392647243699894582827099520432980585686423436147623816723794951292060492255836866686407068776071622307904450942097515694638964053909981149102441995688331496021249376832343595468550602265189737298165040856365748114517178925520504787178524405789136205261342316887251928279751550289319317076169656953517752381823355322815525106923647106188428620691923954514851387190048641626904525412045887380641778066907511206362091914264331724354423451102568708500191610816434972332979614122927302370718432298994949144003521234133001852607082042059418744539685313428914776797971850739702201399400323974936778108211451109561246956680340125111763826211563688228981571022043470008962459614604247477166714689049518074034800579311061110886682136499744525422582722615393716296581261689116312787135558348161679255186930485429563220799382595210342514206074718200308261453560513200516046008834440052496019336952570583810103815226397082947784528935168717693649717987440461899867473248211677534851845430167868097259230789518184926417161093812349507527763438917043927450761417056156442549454949016532616826281365833967887788791170524292258796575446068160159214589742606196711467566700054818708003623275514020597231529950702630342215720482209536109643411211643734411759420709098088065622869181727413931729686346907648332143358763002749354390974751275525960046574359154986331566032296042733988585024337638172538487904338422569911940075645078752985241858754204934331411793088928189184288683512604466735320417036563216061898704713976883878226638620934906425586066340906711183252827685926501783273980095354824259268451232195609539703287595624142300774648612136853346125351876798398)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [3783298307951453974819004869821,335269940004780936137193692389840567351015418720840947,85080409278191818905044700130189012219,696982703573880802013427365412065288121613,295005056259504555800030478,25475914766627096899847914417220905,2746531356557558249518742808425319355912684606698667011524,213351479155282403686107757792408137198,210649694490587275945698829378325044626931539777419175517374279156,2022193483082761399258388821224915767614168368032114813481071889772031]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2517166266157073942323821047130582970701418041915690746001354936228430583198785946301784345295310560928097372359457378606911764928145885476844137082286434493760528137333972903405646778983232460844124195721375481551965061763278062433921171649763594751249649300064945361454899781504364001062807318683613999062137079081198922821965764529255504661193413161198652606780257940742670516551473731837548117859525768957600306708382266226730036789029771445590876313598540663177237161254812688853815712375536422464470922435654764384368381627185440550738545829416267515257828846657892715602748150580024984805615890571114059543916789567713114277672230631232974141015558622151857643500769613076516099831724451151611256765913034685953389721812122065607091573335777528045784754695840422981280150623804441540211372889683834918674152453063992224350034266383228876934508717128516788122919939408597107451443531126585334012888273768763457964848651289108730764212708804458443520046238553673103429965939363338411340175163319264936763057074928956045619969121258585201067960799625219463409195065019008685223763773966322881242839582914066002568151952079609049728565017613487859840576418877724913809949610956160369699947362730833484640275709731899676845206004571370887904474748329980019148673102714734846068536153348467032260133291529121209769718694789258569457434433067139470311596526631755760878481326565482074115300920537483384775256543654204271603404706508646212053886737058207485310000530536136629070019717564306087850330994447686007365939650209712705927001052076142866246303727559425841590499192036118152777851948190857611484448638939101592667426703867042487318296317684691884509169210446421452346616417793521775450334689330361684753764110432297050935242233872410701317070585728586855851275288449238676238431919555766624630434531849407814731681723195348554209209566582784150944900320797875866996279060232851477009912249864484566638666956217112316005621166368690440121362228921718396084937120690411890903531008641922915714755302388295558407780060564645104489188886731748725460436190989349875877352910186856620317064905564065733696038527527015171562503570299012185188677877716332513902119302909876345262895901630448957172246196187585902278295727200439142059088181895477132118264289648304089092528124362547730197062593635069529472467049665663509201992281825606889839409785257612266964294307961833178645905469809688533049274635969163828209893304838844933468849011816902071869768821507588236888348898579581235029930673137194315750850745621095694461110979121007994063220385209728603867269534531875957231971146497117871651624761664550103807266425316575418876637508397410896921369004530962816583731082780239566296653102858222957656340904792043482186062734500439110910938501119528113269324209974835232848378046640693471403490556362932445739896373513352004639598026003723818751484742252842626305466343539900659086207310448773038092134976)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [696982703249649478249851455884525466316392,335269940004780936137193692389840567314977825608855253,17606716251562299090001936396480267,36011359208764097851148,25713951434852247812106520465334146899451289477605962899943312,25713755239503691237651049576222709526207698504914469290143697,25714074034495517083215189133096318924185978976735737588117464,25714123074352824791658656600201187734079854776387647463387118,210647082921981306602309605532069013651104179783818387837040357359,3370302713964704951419011284591776950733889374946706496750408438542335]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1245213960770659679160827810117683712239012245789626979140412403552500434235049787959753461795297376100685302358957991030562888207204653821713026227558114450594900760792367509910602776404794453602953196489333671298698879300142882048058053777632877330599567531363013137920754738849073005699599378137675275440011948783060345903500924520656074523425732927502336546752190179067664553844076256507458226955129718232486801114863996327849704197131217480177100022203154101146245137913717746820289165454647857752227402744387682501732325818465086032951372026946596592251112208146508945372670341030755582805081970422491101205733002570551875330973953764171373417923742761638503853461671498847565808872356365684873641419694182466801532393165369319810825735838803368238174234681631277446701077908889827223608307731069832887975106739950215817906023158621160474559217164165359905341150909280404583870313811118514325531152921371171662312183022443803240170776957279674487196021252943793637212417201141249328293599555168222396273366835715495513663725554754052549834407784403830126481605881049478395986630610422467068734998092297644459311543234347433226025572832117993834639619232046192040363622903747463211258314042802002497157567161276029066530007577137531183162783035052686681157017322035481291262251287232225162740520305300951634484890709350905365502521051197262672391234411890741371669247707394794587803123570659417430692381108125710405686282290171058202753578270753508324590772970801759536454389866317780760726635382126129683365125945675378864729141984271730514802539394536659718605082558327244663358073359191687006631082523081639944683287757017229702840056527329896100333859515359008862499920002419831927214334855358542109602267595466223531922975281295581790286647033215114158876213317170740434515548743637552319420399426700378927781852258915772343106105738071269516997190743531289301812572052934476582509685126611019405869204219067595641482603016016608505569503941200010148084705384060348338702000296086686311263442238991698734657940903238545930618193854676754849513059413982515376898191750362042629345534402344059272672464729041062692616432934598704002350480085546616103833747007674390816598659697171845084004877679225709161382653470516995697525233060905497754036970492760447238991789509860903051767113737296592991077918095168886199215192479413987373411831188406961921932930964622097048921771340391230528544567020613186786900042052346780820947772734940044281118070032651745317305918857213963563096832657375560280073286970748383945479259186202707783588688397724694412575889036113972414383893700158460312777398186984036959898771808526100709905033249973310488303167287634253443829135520744027856398622671834271127652215928585063209351347149175471047379588635961940625423423780440744857123934963196665756179200285210789908576282688)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [335269940004780936137193692389841747978664933151109626,335269940004780936137193692389841747978658336081342971,362212724250044630214587040802659719388898630796997116,335269941387443473329257125779249295740354622319391229,318442381864318747785896084149685335513206566133001096911795086247257751056895]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 137545241540789446857832549018346634579274373759270180465244545320247067268236499000317196127213410049107490542145353339096501395424663645053235988571024427440698018286522204430745722050569860517179569427292491852817310779180097452443625452853282302025089669837733149223470176716356076079428304456457323834876795062116544981211125976141451535556065512789830015258815272387195463479746206497280154409754407425290346038926168254142047442980801032816437317977578057487753725347511026062164808681503810893237141881237060913433234915739460639406265896733278039611214312097457177607165101489632529039815355670785959761620176272090537076057302336175023071506258498482780520596736041269792517089526745618530874773233653602134399489164930145752835009736452216709153308895565495197974316492954368398398134057903369190263973510604593582431270552315531411517836240123742164808902195203320978730111156448023027111520604230857652529477465000932830409375128867116808578689221964107057855153153101577594479077663952079989207446612693013876726723146707751533227771521185825495894285210494435324485895436552664143496943830180790107033129241305590061535389844080910711343153561633549575210108719280115084305084075443499949457184268353416621788368036273304926781055590568205996750590013770315920509411381448892707457631245350712519515439598346074038448897767164704285252724926481136921473792219514051845826202520455277313164944258696420044095065734592275881432160623628917933652479130896517019695498512128032961475874407546152062249948542667000162724411045912581929344600357525733628188110471394329680489577716348519107193296228152618377276025799194292891786782147180065604933203226922530565135478682894282049738239553686693901712943408573388806598438410091886805054510790645239759698604487911710358594126976877082984163022021803929236836386600308371149724908356812423672353990505748212712910429184435915876804875453948014974039635567739179464482777053724877869569908208663605896701559905706934857709341017005302123955634262646575586550078505393652913580803036074622891621429429502713900590680302322624439300223423017267276804961568966628074786207557942028412200698998042383150018039642308060584004995598479093899137643613123691668407987487182959370182795990314402731213408600060725678606306530304585683166916199162179575267093036076130412941220076910016229680536932238571903950229434966994569638829063186483892607667236215928347103867846270739205938208074970492942481893054637123131897130758318875615347363400616364941130195153986191872459316022238394510469200178565236249138326470416397896286639506989085829021578728768987164115470394404932646118377580710242697149662537016619761723700839294795958878688006317710353853453465129891563976714614559390956384261992970371544586468894490175451094697860017194996032346901548416627101816000737074611722021790125992320)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [40926506348239860368309776903056854001299187200788]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 277 s49 29184 (Replay.Compact.unpack 277 29184 74248334834697634307361915313504998401826998294137606240360929188040068177070845921103900322311130515641644935968927209205016748687714442146811278800840784076110962779235311626426719450947080580270249414281429824271410030657742384965246385913295439553815688957040230265551932158821113476172141905746713461136052189245371869087959933580169824882441120157411362982035407519668568655897262153990663877299783966091216072639309088912304314855660504127237017252991991556836475341976931417881242635940978241733410007745003175396237302904454723247086383738162925493387069347717513728670899104949262155612346501712286254572322755063399742203203105402466328100097474482372651059517706307749938538130464519713725626303312771496841686575993409886676256552060795864504324563601438037128832348945818499320759172005640721795781690116995243832135705666339652265470542989185573222218762671978187285131714348580461585733827895225756131360271123520759477251442363530457984222851639449280223208912096496929437462161578934068398878852876532169069249370336582858611996294495124582288046946217830312604158867282971048718295736318549246315031336809040028458275134280791324982031334301870353280273925316078944998192660043620698384703098462146390420145265000204248196393672260928109658115902905913982888844630606992763100630146966141842256389373424944204899976949555224240367968948354394016916502305572037913747035604675535448793976620534390819458998690881428264920983591609479572879970908057986879266403600242415373458582191856029655149406377850137008)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 5193564509135098588508573795618816 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29460
  rw [show get s50 29460 = 5193564509135098588508573795618816 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (5193564509135098588508573795618816 : Nat).testBit i → i=12 ∨ i=18 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=65 ∨ i=100 ∨ i=112 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (5193564509135098588508573795618816 : Nat) < 2^k := lt_of_lt_of_le (show (5193564509135098588508573795618816 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (5193564509135098588508573795618816 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=65 ∨ i.val=100 ∨ i.val=112 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
