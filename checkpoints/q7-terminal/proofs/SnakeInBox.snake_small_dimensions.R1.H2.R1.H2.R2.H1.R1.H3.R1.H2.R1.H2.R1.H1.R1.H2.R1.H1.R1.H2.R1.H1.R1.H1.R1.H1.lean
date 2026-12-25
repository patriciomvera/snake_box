import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,28589718409219,81369497767940,310099059052549,327691245096966,362875617185799,433244361363464,327692318838793,362876690927626,433245435105291,362878838411276,433247582588941,433251877556238,332092513292303,340888606314512,464033908625425,340889143185426,393665701318675,464034445496340,393666775060501,464035519238166,46981746711,49129230360,62014132249,49129426970,62014328859,278079800105610851337310236,389272487235613,406864673280030,371679226531871,512417789546528,406866820894753,389272486318114,512419937161251,406864672362532,512422084644901,512417788629030,244104199245863,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,406868431835186,420063108370483,543208410681396,402469310664757,420062570450998,28725121079,28725579832,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,178141555494977,239715280654402,204529834561603,239714206650436,239718501879877,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,450852653797451,521227842523212,486039173369933,521223545458766,178142092431439,208928955142224,244113327231057,244112790098002,244117085327443,459651433074772,490438295785557,525622667874390,459651431239767,490437758652504,455251237245017,525626425970778,490437756817499,525622128906332,208932176760925,490441517404254,486042931925087,490440978436192,244119233466465,226525972762722,512434434576483,525629111111780,543221297156197,512434433658982,525630184984679,521231601340520,521231599505513,525629647851626,525629646016619,31947657324,33021399149,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33020285045,33019236470,26577834103,26576785528,22281818233,3664450022650534889795930886266,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312835670162,257312834621587,257308539654292,556419732115605,547622564827286,547622564302999,547622563254424,556418657849497,556418657325210,556418656276635,538822176313500,538822175264925,538817880297630,279308438048927,266113761120416,266113760596129,279307900129442,560817778692259,547623101763748,547623101239461,547623100190886,560817241297063,560817240772776,560817239724201,543220759761066,279309511921835,274910928015532,274910927491245,274910926442670,279308974526639,279308974002352,279308972953777,560818852565170,556420268658867,556420268134580,556420267086005,560818315169974,560818314645687,560818313597112,552017925607609,3723878398533908750322635641019,295011697808224143180173508,398064284766410,398065358508240,19797929666750622442888318721102036,468440545136858,30506893365331175986269552153202910,2416735833167861125340178551008,454574999821002989960433890,468433028944104,3763492480381300689685440237801,27585315141255268490995351576252650,36011917996005155180782,28883389355891336869634975299932399,345287726633205,111413072118,102286266615,25475914766627096899847914417197304,36750057930947762262268,102285611262,468434102685956,111950074117,102285480198,3496097431895766654288593293575,109798592776,295011403236843491831714057,102286004490,111412809995,3773395998924552176819246731532,696981374102783361978077160749058582122765,101212262671,3733781917667420008022474756368,696978715322273238487904338121409338806546,236619865813851644096680911161841193238,32470161148251430588696,17282603826867026243898903331508518,295005647095979992025796903,3525793483219698919142050631976,250568889313218673551303019961871634733,297431763849446150641553710,3723878398533872666546276143407,3723878398533872686337485443376,2416739461273719718727813075249,33207976841616005435712,16771336546733791791863159814881778714424381769,4100212171066779974075084869963,2828570663971066189,112486027629,101211738478,3733781915305948501027127824751,11151728447728343269381988608708802159084147067,28558900489821163059899554081837437,3477198968457204094,20284875877634163164006128634532228,3763492480381300689685441286533,2069153403848387370242970064074012760347014,110875087239,94768959880,696976719776319439693567222224401157886348,3723986006510153318635075801486,27747505070471363116819264557584784,3763492480381300689674971222417,3763562598521722343127789736341,252568979091303194586183087567119716758,16949764273098238051742470418896503136633885083,646599390230951556295536828013596454862237511537660407,681321247038563784369374643606652276621517082857623067045093216767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1921804036745661299446232050143890789016651481677559135481170565549065277700930114087458521717158779073973349654885841050010953807197810379457626976497255932300168104894888696161825876542488384847137430815310498690886863226405756492714030400009689104063061311273542844205401242906433290113987622814297547015705700670853873748458245231104564869726695508313279963659941202239304062572142901363360449266029154289276151880837310601556030829710471081519503491059508990794296301237483994350375186411329540034556564364300656457016362064769795714629736557121266966793960554576964468079414194978032337597808083825563260011419005444576779830291914451078168244638780722758624881132173269463966523682060491804018310106552266133710399303921130220991082860042946406867616282269065010348726476086388511965787263888772990050109759933640752060110101884676782780845880515992359810188602494216068881414702294468865571195184980034286653171269032310545841879399513325926220985222367868734134372592279162155358705755860131843221632683215141072503672794244618840676190390256540955899168052914431900923835325012814326933584441091185280663434787064955338377521944929793349389162075655133742434794413432515936176784911807256867600253267266474575877489143222852609469838388165193097495481241264773644527707418961605763806523217643387302795548810441381936419707799038319626785679870584449373057009429933211174145738326587959963897241551830331797135076407901378425738035424776450918452211825311787922503527645039848259787792156621783578948156978880584260859166928884490724326083613011102272378854391136795735365941627580588430355371716269613046879588490104097723823384082497500954983096577421046708198252392661510894366524240341105733229709023714830814151689920252012036782458122053753394971824322247756697086834212387124010700185773843715814738159038144607917686575390625752013149524365725262911905374102744327089106134214464484840518560695301018375997119516601507120390713617213470115521725601999581712305992770664159833375262602297752007449038269807014821347614266920992867354532888415688738001793429084609298520208073992368639495139009255204353598111909500900834850814942059424079651344642592588556328748055519953569732662362911466541422857779631017472989968641858453748425936412913326277757478719296724407415313515225871996719202724219048920319266444939322440171293955488936514509671642202637850482764892202205638662342834763797998459424188918833535104674247924190778669960308110080886260062936027999353113978573676182650231926367177302685076963443761679485700149298965658563057744574561465302991739810210825768133954369300827077629485798851323668344290721169186594282651838375021698052485311329930443904706467778347688785243384299933346657036687552153632732256825338063289629811805147166303541611135740667579850895876856500585458299370717660207758457989287470963780159798573120325599770045211620709159948661484363890734916423975039922339537069211929688961980107261586457363960401975868899862030904160180146775920595132868210359550908019868298114356490771380603785837232031727065282929689834089957432013140317550973507882781167181800110274498777349501799983449777979141855678112223613433703356978791678282601576521072493328422167447660880363027435365400972288212207886013071665027355545535636147739724833668306433227456477523550410698567173837538975408234489634580425993222357772821683752932079410521443352511864431618004750700568096940976997153753509762919723991782519753532474346416982734952759611830050549896949442664846061715456285939429890095587483756548802693075561310189960629783862798711957434992680354440634006335764035105274309395963187638990733427942586937005356832015611656006999415410791229660416507853775092627227807956511626941059538073729650695511746805762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [77833928154670248612776262283261611709693693006360,32470107067667943395866,30506011840789485334709264214954524,30506972598331164416485742591906337,3909597323735077410,3723985993964926163634930586148,3050483746679072898637832458789,17850630138011716246702509595726381,111412285998,3773395996563080669823899800111,696982703574168056091517481936670884893235,11151728447728343269381986394721140575955849780,1911606726309908463647973577270,3405119383647818469,3763492480381300689683561157350,162183665868291610893845926274540933922,42789531810380843132880948829216450636045536067068417093833566,2416716486811801264502432109411,4179440331810156906986159477605,637615174067818147227969140177505551970589131085452176,2179001770811017834515887461265,2228558062140731386156382589842,82218968284568326028752923623701548168118575010724,309521907741522755330184101,3763492480381354750475570647974,658572011599364819281330178417845354784299131599819741,85080571636512317136627024050283910111,2466237714718169757560147809265,2972668251002508275,538817878299636,1239237936429066660219258888826417477230198238573499388,3763492480381408740881655829501,76334780445808001654325610521229338064793247400420593176024063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2510658365453904806666018564221714467530926476154237952893879673391940499608109526713439697823605378693406550446356118307623974178080881407562793698615971532573473319979880213937159528698779821069396620019853966660246859044788347018217528659334415255424382799334379334083291010099169269669008191936432626111354730743847955265548491373511374457920507308829954702708876128043208795288213054962123710593887944546756993661426468619213847168038822948961486737011555649931755836778486299577379181654193688263822126873688175487097014852056270661630734063301183449890163034221855939103755100468904281152133833538376757254199309638197305807963779415678258061665567445769930845483504888245133229460152089911922553056729966754091822618350829689145986646777951637940987918726462984722573771394886004695637372667621874262634576131322236747755662436874255137779179890363215317892228992743371106312859486078431511340287084319819363371574034463490016224990924865816283053871225226290611603555919800677556512072154742130130478870902898608120305948502479061615267728061459352842806664709152867369118340890477128000900276235237331053165453651735592847381089949402302503843735056681834960227496397107363868951489372732869316210061373812052673136236586075588483470184304851106593088490503042612529990713125845113753185112810283731487820079598751912094646066478127150090952985094181935683231193008930994402758704016187478752613132829033147112003481329417868221634561591547764728188307604905206212412039165018050559460938531683750834340748310808231834654735485641848797670462343585504408412527502075960712148523605895653666783103918186030940598845036045571321830665270733991776461055278882394869517521820923972659131293840486858741634347634663862662785637473728662790176509679371822430658106924451843787361619928215036503560381043422147786226423350893656330239947028947763107993415962901263308217663081971277652067522790905079310414824381565896903025116652900027124092777671363186719581262311513985535182601369150368141042463344933495729671027244120094050865456581378718826871913683892995204946451669107781769367656598010602534458580707263104049406214082041469550986211301582431263885115973427052295518255220153689896068142793015336121435264581336296561345567201426690488447594521307189664830942835358430586363862812381598768005784385040901403757503021410406923879991933478962286683356018899533830853201986575824356577536325040296421067303119139844124132957289771191070526686870935283830383341194190052196513950111569189353451172324079110949583104912134765912677951024425875334779301423453745621951686851881861856176046204996577046063936814142030069600223000966599779545941509380126118191574106047889936646530604511677082541555052363118016107806966775886745613324009953180847931192063887755666354123603413453102931391595741654171108161485507198788117294196733903057658749708003290955596556669420)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [257530126738967899341624352,2535602259293131206185735328801,2468265072335000664,3855294611787322495,28558900489820572764194748761085056,301055737060873274921718914,2828570663970149507,2179001770663443881926211048617,295012731510465797989471402,295011255230437562432754859,2179001770368223919152820294829,637613710826493985860979184989807271701859820009592080,3603145811899356433,295005647204097169408267538,305893801522573226440398107,33207976830610420045086,567352831907106,39195907366,319167042423459685991585063,24795162540335207421224,29517817253581004346665,29517817271173190391082,29517817271175069603115,324003335781555780356019500,30108185121534821668141,3134852824983639343,3711348761659151665,3711348765417248051,26861305980577678693684,31583672463447323907381,31584104822205959607606,31584104822205691008311,340930363327552033328272696,32173968282603196323129,32174472690159508329786,353021097515452191935173947,26566410312165588342076,33650104160455031428413,33649960036470056162622,33650104151658132018495,4143711926126646593,3351060798986622275,4215751927441757509,4215778316257695047,129756600833352,402469848454473,411265941476682,398071264023883,411266478347596,402469310534989,411265403557198,27452034198080779261263,391706724319651455163307344,33650680691584670012753,31289353326164871091538,33650536567599693698387,33650680691583862576468,48110946184425621394774,48110946202019418051928,4143764709665117530,4143782301851161948,4143782303461774686,48701314078768254817632,4215848693592888674,191337842972003,200133935994212,200134472865125,472847183615334,481643276637543,468448598136168,472846644647273,481642737669482,235322603574635,52243088967314674128237,508035851195758,516831944217967,516832481088880,4215875087778289010,20771713134087215073809799312282997,2047375332365407694500056957029581749097847,4486062474086585720,30992789678531565876379095108883833,38223563444901229499772,3763488852275532137509664200061,2069153403604909313644324564816465576990078,295012731618618168333964671,2416739460830457272853517997441,2476177509891185314930331719048,2535609505025602480425011156362,2386981745581888718978416481679,2416732202847744546635873949073,27747505066844585657975389919942047,27747505070471363116819277444060576,19797870205724148533510801257305509,49017520290318493097999774412903930128315252884600389406102985,101211411914,104429884892,609134273762782,101557443197612856434628063,12488896484581893238355989401732141638922409440,89161413364885015033610982737504077838737636726248,2179000561737624267297036572138,1053715655224404656260171102906525287379524951521138159,6179767404519511051716234464480784988693660292077326702071,212794558696984766614902264,14720201490731832251157668634328625695224043002,220753629789340683256044950064087549734817505816800664814260507245663549724159]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5768925182462202442901441151734549209389107549422437217374556380288179372886930193392131579071064535986983497026619635110519063476291617439494766349526668354841170679370426232400762544042567795457230536203698660984553898490645276047888495563801610608015766966999694451276166638092636424223584020692214330739296722485705346359290567101539420881246929940095408329394405892002741000138154237859659835457982709809952579435110630307049405281887148558212234679805695174375996764372911405806256967624423245625240142140365116545799599857381579960829619074564131023786822239464256047817611290540071129146197116194503308698698161393678997720754779428468315388386605475663790878129394718552420246790721284342205692126345774309006464558745723099041522632892550568138529099941999420559753488122922244209011083139118631119675548789313725207231505033631207971516808592960068253721747184771362442034591456744646944793989118255343730628860378862454655715478260479230978007071101618290956372256355308568686857339039862611122348903099340450946431343776323489060507001092235675963938320962197811166287838883385114194797223753953842917090225486642714738051078433942609567061111309232381848291686639585135091804247327157034987947301612165847464838254808814882380058061047986678217672135632356537809739732606765209518880446038577433037549541170589991237183751544573027608874270701316590396306562081472259891825339893748747515709653268259744780721738189348913963228812160526321686973164206303070550346982432340673239299865536622381162410634438746432151995824203648075146511955428692525956778959664236346527724394432642178392381430611175224336826263294630791516169947887658565434512429401337188103446890385234431304460897185949925298564985324052089077264845133352371642212653390308515429677892367946046447528829937478656954569581702218959549486877962434149085953228463462886874844081144228149426159188921900610447142999698823760533074499360135099292823963628686127816520314183520559117541599068342023906949154423961990833232001799435161270245541821375361150988604403971740999598221884656087824732523129416041191557567742259438984047642588857985998156237869728891291476010467023944868415247800318546821216281394068371084439607749892700524641637119800155274290080778166169294773443475849730523785644789885454460512423975820217213842280996592138856060920505607473248311714190096300974278306821846769624692663562549862415339557219119765533527823748504634916484848017498067041518945570141901582859366904200020223263293543221006936902867951330765238968217944522076913574351283836217519254168625280449397713022721802425587776969382042329570167262202089355826984695237453545226577612479231449862738160070042129054435168461515624943444383772419303168340720379814261607875589923872017464185031611758878651260971570820766744565680617687619102285458869316722493873356115871465348107364888540836653685286397699906681187637824075091686581081459485834169419071571310152514627844215321910896154474010945810193150042647893334612875811372226274933974328985928628245206043702650449256013345851268583777623344583774390599705300785604776522404907737367441165926299188798503295351779526044807065557005165192564604)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2179007820014908451136674862595,37635699906033354151429,92082574855,401545901518178664798306334028668420333062096012640814558081357506,20203696715578226576055978371225287,2416692306082340262381890442956,2466271571725911845520245135053,3289475547184520524669162427532149886712633864022308555937077434685206,2466271564641497293737410828064,3773381483992414502928971339556,3050424501049752422387882792741,2466271564641623431916009690918,2466271564641497324523736405799,301058098604371898172446504,28558900489821458297997672529565481,301058541002038669656856373,1388517565720922941721298563271670229899064,28558900489821458297997672529565497,3763492480381030438512956446523,459410703171527897864083261,3763492480381300654490598872894,2069121502376488532259658396730630276781887,409779652293294574445632794304499302516171209415374568324288485246,1125515574950397651098009421534073988658370132133549968,152215024104507052174380854883442562968,11374692338253528000999674354067571808320526242,10385851615283155049269660640614311,393640733710249,249912470448704741061580530212209956779,3289510104387579269786905563007881374893077274788456562776201448986607,49017152503367519818996413257604941763617259511674995635296255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17213137056959970276448589518241815964122738977260400581830372845435318344893395549983680979460485216853193655491199913905712003258516487042927581257443610763714263564579973876498035621626418653665143501412945428900575058355576719763117776929972037949874066459403761569060489912442772046059653434674252006890529080362817021706894623952932820518180459495731289389068557799507194072536412750537210842519217126957177088799663927408875949109604064947945468843379833896511918212505704654454785572731453894497965641751737491116772476261002672442601887930258768082482000082354673047359607313245307592080088091941836414884250456072594619316999266945617918920098878243549064141920614114925870904556434298743166517338211708563345636630413092481650442418979804164469849326414213232273320214966666015072039557988522501662266027054463755481687454836301694192015238370369116606787457787534951325108216764598120275652704339590281915834928471257984571475184378319881385529332906810840266104690222210526924141870494528734943529142404845097376280833353105545187569781004764395559823908133815211908819393813917294978442792806765518731781348803909619729374169187133973533154226036421791652828148423187169284090622865713833887332891062820291704897224087370641080370987976436904351362288098792619475722352733313739112029084273684528795235598933600500687750371900878808191848106162457064758909693129498758763869068811241129122012158607064862394787372886304250677459283955540143363654286090399959363035565547290414701558574319265596992423873030743517821159603343442501843294962904428245617539347780430124506216182265336933207070098130503688043743007630023711668206433636036169774196283237335236825449399007987056566385938345572906635922379251208674663437619861570788055658150823376667565858118772656366820911719314884023808950947241896238918994494992899870015411318845941149965464447957708938175881187324719063524945916417228182643450004282118110269732941521565307770467877052782542037884315495225393354420986928420409489751654300379370294752834762290501351909073520383410046663163094642134843297565998786370555143065930942307003233663996188494887868091859518947295639607702433521050484946789579774485687382271329666316218646066731102552829381935832499548486821692704319080573824700625182922911259541869623189320371554151732373704898691040340727525118519114514218148924843854308390595205136381256219543446267240731343994860840195725866951431519280835453044114820572174935855890606412808947274829523120177200174076962731270225021476508873884454975432806730800872038794441967646168242835506176881925509607759958470923840178919074323543857392873196609859267424081200513152655759737992443849418494504215588459235759234297740587832566088832488226809851424267280047243282673752526370798612393172586872441793479340963083257285072552505992825896047372494015944210974174389128160585995552)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30506893365320402961618717065877531,547623098325045,218002235469401622465695805461166823481,4060598090105047969224826230842,3981650504696469706,275160580959274943604685319674409392332,2476113429001218344078231378210,251482546378110312668207395,28558900526089675608296515823442212,272039746142385536235870515,113023686964,3496097431305398786334775843125,26615735857470217368373908220725567459778474271611784911420824641648695607,468448596138296,2846466286233033018,94766930235,8608964318364792093695503382267157236914362692,1137534236876143166746162554587711680593435369649477991,696982703574227489305465317472948042209643,1388496958548881500465190639003944322734447,20771653702083816029053481523878256,49016833681418294042761984391640739870828873439378136707275250,673537788187014927498771551456945543150592718539987450,2069121502376488532262019579972065099389436,277154422952952319775224271699652516351]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 106670788291913361219196679491817442750846229535936168880626070156010589190288322898837953968393956307108917270112823189877688870193389885223883531262241940987610139998265645266654862123493428682439588619656110398741108198767169109402933241003974852658044852879704628813070412914451101968649397605172428838760754945098921991607818035240960111342211084025619602122703956687873985176583577096249469319717047362543044744906287450148150425269007015422800163209571319979000155556561910166492993032151373109734241422967613125414419716429761783308498005581674377116595309688968602357188930527682961519052001655611472893348629891544568456925216128085453938474144165362473417193244015083376432915340933122330634952470214139504263641034244228278941361921333353946682631125512781672447547446032531106496607145516203196529948962329394105492206672798815771980228693944540943158137391581958143796217647133862545686497047612309517750671289552965234770562710537937019109269506326285290640971491693420409420104600371282568975372973934102165101885533965020243501693877489955649439795165556163101615719523185002414566788082069186609850399732846834958637564969800477496578945594529862447233446962070575185996983538528900602383302901498490224208723420487479491807704899238015503718545609006781361559396736025626995922143911817415738217413862741637868396036958294590718427323862171391277637960963122719736596670837540677430012442795735055534042784449661874998515562265464427496668151151112803732722011945653787641438547573675826784698504028564099189209441803088475105426532167800102212532605647311085860552648568055745692264389678226962582418640262762991013626711835047757596760503680278991742857084561972188409904472793884416316066261433173625141976114871385126265751547561991230024279214459446812971998075397938413177674397927057545478377501786305113291108084241245080680624477783465126273818088035840349613501600322587071661689693864221486532868582702957299475032850939700628151181891335524454043462870006116165155765965590521200631677425083397628722135698433748342453933163104377180144858616940271305769489063648203377172612636989903983648842552503679647796292066810880564428094830445826809204247630004472674674603779171253083791277581402304310555094912610522712078886546689611275055823714667446363533073327504221722555544078178593408255298234518351735788855259775700965763063668421357011976545042410569623076042509857344402431953742547352180089953780641873679133664366527041541584661318410682672695071362667934660750247218892343880118069788223092821782964927987523610972609808684255887858876843444005128874985182843365766918778203062675991173359752925762878254536405743258561507572992152351803715384417489731606096603762185851467772240316728343750542950867748428438824203475774599270465133986279188850090433206806479621850108284671149406183935077223769850818616131322934460485)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [9679683183549491135212634941420743557280864771,19878910733006927731404794047666698,101553901350693110162790923,20284846161028591721209543445682748,4219006047621419924979259284040,4248716608564269051576838265417,3405101791461775950,4233764126655847191,4630230433353636632,5223331519090638732140575235280493901682129002955230583744,297428516934245611226209217,295010370129103360006691803,3733781915305984529824146791388,362053791946310293114184182491776436052220724655101412577718475746,20771713134087215127826616226356195,309521907705489559727774692,110339333099,110874172396,362053791578511363306370856485773149536146520586604023253653953518,102284237807,362053791578517351078579001195029030032906159198135553609282526199,2505892906537799543916030499833,2337513710559841927693408279548,3302943990736402203059165430125131738944992780763075235304589427645438,114634300415]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5435085176466170395831851420993388900528938813662575856288509156392465747326098608791531820486609822787123306696964918316506362850484907053437737065697789962677867662102970124258211319255408889801430165005711868128962512329959907419201485329103660056366107374788115303680920822738421937929820226791276583892038797830325568477348480384091092018357578120596848696712424338977083054958173856464180756457133869999061831018895970420720084423782482710639641803725685358734716732913730145019547033251820928785781694470844347496883607337288856894237127085315621264183360648066458663136959343918297872193267838399950470342219059724501432558492045675158995108162078491907534599144055718079832553257275224095819086858094574436861175643408159344922616117304893949123442070929299681650727272997637959987375806047936038437696417271904183681899244848285265689847314596885232995747423257200637763406005133258179340468384435983815904591620870443455246407861853748224236350010935199963869337724273263142042885773784435330562148125227259712369876380135289258420402509591420634436887895478278742911717703295278903726286087630890115729989941306927591359747500246137005994702818014352891698027705819671828463922711193727657635021162660839554037088883189065630340095784696097553374823326258991598987739184727041551332838300680478331385116186933864074892930492913190434075564481618716060751787373754419302877406900915841106626652036459514066174716489909409148192819828500550076592471277296683452376731688810286506709951527884231732011548471226608194234010875919094653664687369906614717646483558279065543394286801055635492854928144732836559602785902335017281943925709947300370684390394081904658906098355190565813695566316911445926089603898595696759955949945190844492635940356244423806098638087304651968039070551732671398055389526790880815451094625215095480149535550043480764058703672668906423469782010929147792713923239855622603606896533064164278439795737067684974459654906914324764952083714931762703271083966065776987866708254830883632097253575317837566033688846634381592822464015525914085738988915248421757519006940231149524569102358590700547276725769139806760049710547214214843732498172297608704444635360934042924978879035619127622326939669116987544942716546233630355915918039725729775755195547703662892954941502860905588252057070885192216879104768303166682255145241018352089159149964129533241535114055685112972366184544842918624447161915177114961671469361514141601571535274115319865743504509698261381561404559508186294181039874967495485589546290688258371375108014962409721707723792611806063792821951891439508536627153157767393391803994368151366437450896343899838922660571732129601500138557909178614453466377399869297756785575197010781282695005530514040477278816475555728317578986567136991706596765514387037668105378740295744973259699621564962031855518286034744359431047878013)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309522350427347328759077949,112487013514,115168025739,101209382028,309517775202462680950512781,37783526058004213341356,114095856813,3733752899757895970849162534063,85080409446555293239122726224929234096,85080409416844732296273599627350252721,112486948025,3733781919438559667069225147579,169494257635361510844028435956245077256,277818063226805817298431785350772956439,3050424506805154587783772380440,3773381491076774974126438882592,3451289530244303698507900294716730321077127569312620158550397967310139,26612432974071876165585884099517762,3535711512562530955135843835213,2416692303573204730794384956751,20771693319789193640304440762834399,2535592584787088904005767175648,261155133526665655663468001,95841590755,237277583079404843588110059891242180073,113021459946,102284041707,696981373615926288814909220071280999538161,309522350427347328489659890,3783299521305122741461758975475,2047375331797450693488095628601432407678453,2416724951801295813707712208376,111949291001,5909940405039562253401114882934968266052936470640900611578,696978713942792046971073328147257774087675,18466176839628605954057285470479024737367236095]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 25489377610920354166310383768344309062037325192860744798788569287772959933423691133749268589742458946803562417569713552515193257114707200232342561664002290683444290701940039705430922946491553793035253611294435389373683693339877335395657923025634969610468209286215653668857532113153023378140680557298285240965892834160988027008327546059419531680082703678089324800384075801967286310228110096718435195488843196130193729642662236201515454516172028426425713126081579090432985868495605816438216828498902073151797891840493815969525630215746955235430707561605223944203681194467109134688488073076676158709762518103424176451292659269185917743803251764664861437587117764685381392026623602297848873152325296071060832541950123101770781940631286342978499260116022710881932852433204548335877330842541218712592991409703336829611720412886629859689738792407169114752135777961883411372238866549285298045216964992964128509693558713495639685486938752324984345272125886172874501468916633690941197784005705323662805520841452237154048560632108875348144871861749893313358001819281650788639627908657206461168017918018048360068486877116144334089050859834302822884056767918709820176787281837839324651875481047291532137922477921566175689812647383359301734790313827284599054205599819924521657451362224021049582296474410029883799697968889242800004156372781758180703020704423940693786951426764962451474271765857322984300822177935448527155256425732588806975102513816316368689545547732792506577027867983132425850301850548873042426912318029747592296167243337172100503890985302430900226158561895825866727812457203794830864336691665981973225211728824950989221794353952136520934060549622489195336646068420388739020209345591577755407984900251236798537732328029771350441238009231589239035292191836376920000171870418683931244527288616206600185326763577929600442067102474253649007472608139473367895153870792637453264399867418155256067613566190568382526871187833258979696335077489206769657564955291608236478141960754464879310885403357097898237513888910119962432987903476989537234674219741913893188824808039111326321664351886952576920756290640798389252880019558434688909575512762265506746304933949310026344907669837525613531375847279389785551290769607377757631531084243733984941654753052878890821585714524767281388302190129831787114207000555573750718015528753499835333404021539859018914924740241654802790819430374436627022853306944814577596482906790592673129454783092882212002836191888394921653339600980743444122815245762222387665563983310813235747322168797102008949903235432615063136319198737664274319859931919179993534051136177557807220621602669802247242648577739827119841846709692334013027415594622980879572069709516168811158673036711452972663202386495676496779656087887657954907811544247779421230797624845028035735298968804674158629791565991701160524557570082164964597107259276034131676433050555849689926221)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [167502200840368185860295686196086316775,233964330687431858985564340726730333937,637599460694815571328746243376054019078415500930621219,2466273990020326953752115191600,298635670749404501880971057,45941003113816485671683910277049463331306076422939057410730014721524014930,20771653708129330552812377542401875,268413411711560619584593758,302259202013680962824380255,376348697467924992602422122967327798734248846798595639147621575331698373468069,308312096280054001072414634,4575870552166604720,2139414292858685480646556491703,147559967137095173201442305608042389433,5983515176145553587961698303743831407216922363413180424131,1911588588438081488895001272261,33650194232446772453318,220753850550859029701467563077493468816721033835261305319878014014008066482123,4196589510638228115487776765615094762132534293190936780067736282882118157605975381521329399573794603283360717841916927995,93181881091957907431098333390517345883534350622719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10423413255458600452605679969792162225524145480425699890731165514759663193179223092997777952402674578166098100801554007395442131314687452132263615066611694422184642553974389686965606061961016270878194973540757096696909096057994217673289630298785932100055996986834467186990524794069090587980748145748908835214233144283550609647238681406050131840435759577222172257531837582054276971395914611636928195802693185810013499493734444926923772565401489829728221236601539689452757061595032446719976858203998526253909968985728021067451838869495221962030612307037258938293281384312673844825093950923014644759861216818999622943934474621290190988056765788767600963268230923770896984307764182899237480739796862498324791463480066943549367955327701446973185036415074514466692103947014039488363654392714627395565243573386802204266398713331525817128234026342640443767386632560644303362594767842335208785328918733017736595525432637347554423213106557310908133536156975087811511668037750022289061322550420616966720527570302729593858169268187572640626951243467445469233310670821042215005023162294967716852642081701680341095285870386357593804185324990322881493420791085787883739796851060390317874936874871792911754370293558274710510404481849134000086536721725575017496059321682846586218976921501168156371061176692357043567093666580127785451592237518854476503205939159928913134119684789615503484367847002191502212563423378221317958358915076433889583431759811774066967245969010208352659570727524887381400125098280381896342109804086130435547045185281258309300726937058580262579001247548851057479627515939321973393041960589693235364215322208534195463606762935776043638518797200789377189351816634306105978681945801263448956381827049098486930582316937127784377490628720914566102728601668054762769880279141612996590491467249450092539573076737011200781270861460323917065208253195520252291702486316443597963378309397908622431878352777435495611228788004252887965001111940303859155859406837037974535465483667702996481535961571206590425441125929944554788395268286031659143252731671046363693530698643200027294251529637268753289940717022739545500195646358165086436074112766325012120274606355750675499521463866973133220516363886472527423727787279941223233084759595949350617181946009654870991257821901383819786772297439674586974627116584721230061125253110499420820463863895719144720785491420320622944539560745232751487706570862997222205927463808627550934687693541134732257853147584009207842106563794321655439786128018421370222149498884702525375434837567935362293910275178925942096102149357928790204310553221232631741973835565926534313913990378700617994281137081158492537500672020083329734436926039227271243124898545636011589618384332427476381060751440408994340154403733061591890241824207286945967614842488182198665368617552913390272758732007961618512171272257534194809716608728)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2139403405146746744934171713640,45941421001217350274090710968386801771311543465131445822489763449204547790,301051014243997462827770063,253898207106931418862277404904256020692,28640030164507824100883262135345373,36750112053307322605791,295011697808224134318661856,2179001774795568617424694124769,309392422876743044000969966838581785482187911158317692180689756391,308312834257920928134242537,3763492480381408787072151331051,301051014243997454774673644,231611678348548056914145419072022525163363313636307285260668130811418555883764,110876401909,92084543735,110338547960,3909566521305735417,3441099793833664762,3909566521306521851,94768898300,3333000191993848063,4558164037853520128,115169992961,91546624258,111948767491,101211349252,309521021829358088429117701,2900667845796962566,261157642067684695001964813,279293744178296237845061909,111947718934,115708043543,3441099793833468185,543216461881626,268413411711560621195206940,305890702523649436389351709,413470488450011326327759136,3783299521305050677269577539873,538817878434082,538809288499491,114634432804,3367343204000553657863777165606,4053725690921361705,101210300714,2139419128709628192471013138733,3733769825604958437173826887982,3367337156567550485514051789104,2466237717226872897385677889846,2828601454055203127,2079929089491877701312470163770,278081423725371495029711165,393664624468286,3367337155829644656380692013375,372358007887384040822153537,411048357058066173695500611,2047372673909416101696358834950747172675910,3477168178373075271,3477168178370847048,4630195248981483849,115170386251,3981650504697389388,4053699299419365712,110873256273,305885389230775280165593427,3733781915305984538622387298644,18554916981897254793004451798469615983517802837,309521760131528172884664662,2386991418316611182935186612568,547622561390942,4053730104537194848,2525703575124884535462131933537,295009779743183624014012770,102285091171,309521021829358072054554982,253898207106860092090805680271099797863,308309292032646041167405417,393664624664938,516230216621349077870453101,696978714916476474264982386933970236350832,268405146561409287078224241,327668424647027,249915715753162150311537458599251681653,111409930614,3387273555357886358417650164087,305885979526554850129715576,2535602258555117275268959969657,2535602259293131199588933607802,696978713618263565611306898575336460132735,309522350427347330101256576,3050424504443899282153278153089,658851136975565636971691910924628455465357,116242686350,113020543375,3763492480381246611295070232976,15659604967093457588579049094685074,301058836167914263832043923,301051014117890070554485140,301051013685478532941750678,229719520333741153487626647,2466273990020489103136084238745,15659604969511309119721916924141978,3733733552221550857218802983323,295010370147111160102134184,2188929472002876404135522214314,658849143133859179823835915022408790712750,28558900526089675608296515823444399,37783417958417406108081,146890079326416481350818090228814717364,301054408534926234663264694,2466248598445738116050577990072,3855518929074495931,4125695326173929917,3367302095947641991225313731006,4100212171067032228439365919167,3723878398533872664338930377152,22717170371062338806881139238248897,4017683700299801026,3260977809439728069,309521760131561166825890247,2505891698054629703074910249420,115708174797,261158970269176840963727822,170161387157154585189711884206973067727,2476164204180790063686679863760,2060181287704392399250813886931,2535573240645719407059767665108,305894982168248144163709397,229723652836803212342010326,2228553230421985696149980946907,2505848169197843091267099697629,538817876074974,15659604969511309263837104999997921,696978712888096815043700384670390925533666,85080409377229438570808282338099339748,3387150241382492785279350120933,4486062470865822182,551988664082920,305886717450398385488667114,34399838300349620723728113476444654,272040189260608449105830383,4630248025539617264,2047364698541441415170712255066095569478130,205376111140952779020607747143664017912,35274390528624593084921,85080409565408419409273415886410097146,3723878398533872664343494795771,3723869935315049426208776004093,111411503614,3773395996563116707419159273983]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 18895766293309524950490416828356097713850817592698894804748878860367932541699862446373954256031206387873568536822808811660480772137924065481710559732590143814699764961705835473828613773620803483049133679457574384555132430509455554232351495930047343934025469107925668372348873260005746652171296803145417239384985053839367956544230969602451838400611057590551896860424883454814743020462197686546088237026659264646474760602212784396617386165188908359621420955227569741383047305135233312503377791728409389924859057101844529881086532648276030400665429868532673664319147171990122792573805167441593146908325418722400615436054459072658469974507589868676533685363916054591653385368158636163466085906735567979023082909521897432758645635397030685627899435450823839427535263533111851918038293724789652246080069131742104842804130313446348828737453220583665745966375142766611109645753550181038761955693162818922716741236343631727929514651315973191798720394683936557899558729230896208907234849034085566556346691477607784676838291851483012054964085984482557599831870020758841848964779712721056491183997879597725686346740508926769416924445487280383008368109528282431120379065442263565464290143791718837685403041766072986735256440273209248943357851480967795288692280893700499783350367327792030859373994717294616350657421218268839098857616277223475484885647412691913748640290981344885607572275375597515633271645642986567636611152368612633766363317422733003691570941864958654550036542808918458972228274582190954495955983034615874260801549028594094427263300700124632854172930229616475930266094166594790510849947183023564848035232781083897586791115028364203272611559521962391108929409967699663019183131494709387531800731466693171773428388911717324810953692404084241823266238849948323279015374153434993225796322035478794842017930985107066152148004749121925055362217084096692954734713962680263385939981421300374612061832086194829854303838620660446902228788985042257468967869807351485657705402633808670559581696980337241764857064283799583641692053845766572684897445663268862014085320671197757845720133876431707949003980768272338910844331718205963131767458049168754145883311637663637359936738686243155161868766062393452858790199298892038067901416313037037819637299912839879032025469304874494453734356073347520481740089623870520906384186514968988462020332118774174541842690921396033490852102400063321046463318836867180180569888939232432506642661985807099536964315680676067197418515329870727313518990013493282207811874931789583261988274804472130603585117507452278004742203084178158458152063384034119970226900899721470044563829926620818434861265244234709505642741655626139641003674583023409358427227045301328638888452953530445112528843160563377514218008185914008497484427112915735114199347607712771235017030105559306894345012760087780934811693195881766346447230139178575829021148617435065859608764454032304418985613250596053997567413524904274072811408144499974700006180376155417066096280474059617095482799101774922724814569218783334309058062284645436614496254241372432853799890544620253946231160673800189168163462282240698184184609287995033086996575623545083144671339087295360818148545956991218331851918759038826837427738518450274178038001974533617742634207432301782440245484442109748003806676834004932629859876113669581411718044641356983907272598456706157651521127243645484712)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [16815404409903687393688016553646282997443994119,464033369694728,4129922732009881355036944900617,32470161110855148249610,3367343204000643734258934489612,2466237714718043645774659854861,3525793482629348993020049105422,461828554846755164491031055,3763492480380868238557358760466,464033369760275,261150115777978264850506261,227301668694507496554766870,301058098532389076026008088,305890112173789270858408473,253902021276796855387791898,2178967920740494672309856379419,1851340786573205404646491160347910930571805,2228553227175755047148752347679,168165922382542031209002784850960851504,92083495474,3377240671420984715371491238452,4485992089236021813,301058098586432271553438266,165507141783267514213567019254441714239,165506411458017094789034281427580101186,4630230441943573059,3763604910925408731990448579140,2525669720921750189614031708741,8609116764865172951459555762766826943852716621,3981527350535791182,102823141967,168167706273830821572112055185643938389,508976661703661302822216279,628619994813569410913279514215174440094128969337676378,85080734143377154207030551772196119133,295012731600610368238527071,277818063068330149456789276096889234018,4228943418449380394298445013604,2047282288190812301547500559860902143992421,241813648884704646470443623,276875892503018377040208489,2069121502376488532259658396730630276260458,2900654636356608620,696978714916545807370400921198742957761135,22717170368644487167638683527586417,3723878398533908695342758240882,308313424697861878548537971,309521317409670403855229556,3369037809536082549,309518217924320462598316665,3109892780192054758674024440442,170161711527160271948743985524848075389,3909592909584802430,32470161148255189770881,37783490024808610931331,2535607091159018465829089354375,4486128434318418569,3763492480381300687475947512459,3723878398533872721521858093708,33798488866542830002835,19960208737324494452344765805175446,30992789678531565876357098164429463,2387020436816935488611519832729,5885456414713423216697465503677988405023490292771730629285,257530865419563517665387186,1393964077190173596047091837218573157540533,291385068013400438760284854,85080896432399607344244718279998710456,2535609509748473419240485954234,3367337155829698741366789120699,2535609509748473419229479871165,37635573774458804380351,251480184870609704674927301,37635663831053085713094,20771713134087215055784415351218889,227318677565578017557153854616320647884,302259497341747723753038541,2900667843649479375,3098698659208012496,37340551996411657495251,301058541002001273374515954,51428270743479997838819843187676236007865879743506146632540926,35274444571820121531135,305890847160848200053203714,82955772675,58490900147502390790198005455852806917,3367453216250228667713392878342,208698694095027766174269825506937119606,6277847120962875655219191857390331363529418504176117883778,3723878398533818651938318459780,763347065630008483196929464869096269256593120294740991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1002326921572991809766270320904425916054004041882362839830411518789274566101993496633459569076941480577036755647745670674370214117868180072328123141828067520428472277615782386767518974081811090820280285458896267077333894754277220398164628235817461695533513779354400817156765671207689947286009629670446400869056458987264722726266963686064478580391538506836850728181627428608887603277689025010382245861637688372458120292745160261221130398636449280969605568191536551376534847365933649398992035187641541770835118712734099390512806576104161591102180917607567351224557947993666077744803077157713814831404071254514054141932905766597349155193414298348780995541383988478425872527712871531290143760768321649383240892006138090011212911306971223156363006301321954006051559241399858237978009628849831026671468045144832209055824430025092020833003665052133866478550763291939014023760405462424056738683209013925471421919263455231371986747338746384904820821708414523102250428998260643409873855344750488416465414299809839791033741374887698829436585715272791642461819583652130216293895227933013794955621755811821961271393131023692063659590357445741548118609257091898228862422590404302619268354440188011011122353889452724111177416986375750693450676118760057726362087574564100798455032033557481990196412166798777539207963923902855576605678756447035005261429666810204342002723353318662161479086056614314081822833571014825594779300452844508059156958681945057840642533577118072543888836475353011442974666900999994716185560965620047560123837970892177469849324246405111236463690286484905912456234298158473991009964835848372797048738128100475547669131753246797485211141006489173815400512840321652769425721652335632172436491131801568419244125024866780591170712223744629691799723616767896645364371710853422082919163147723938518742593752447759138475523112040858318503492856265011152363687263804593636590564204816735328644552281670381472006833831666778292062877088133191062680779415507923265397847116745385092689105919667278474136645979472900754915733589616225005425530090296264219084593229260356020117339746077075788838335988854170639914299457392217286811845865261965795279547856268034720886666575933328608404085668410638751606138629892665672924393425809666683948974296609291492109048246472002680421778534990962288949871152340952051787189236058378925816389509169589525014489154873927196842349402203382492661273165567286664216160404341630847044572857739457447171421983132889138489994489105260888048460639233401382404669933238911697062399583941650268061057333970427728547356331516043206932259086027671587149291272070868801670547704475163598373297996702569258438684034147565278337826836111719440561780172566519975027537515787542553442432579093580727188405241480053552206444779128977382948084788006454094709517368060351213172508290177771355183525737025848963982303701802629599383365215794469637388377564491468045750375630433483927183372044049692328395578669196301397135510349167525563084961827049845566500850562812776536561751788525523400886801819326968432921968691132423913231605373353859964552709715870710925448496092611382205362875609335668455273205233386663398571749648720229238766166868122665030)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [102822355972,128159419940173977735013406,15165884363526664913933218418854405305583412259,3367308141019678125708655862820,114096776296,2436534410725430145578361463913,253898207106860092090805680269757621364,233954513109755637540777629268199646325,1143497889088565393482041514176965710650688576665822327,6204251408000324397819434540088873963841783298061612491920,757354908203175513637917530685531664127978906586719390,6204251407998584809020867955858217002325504147354171614391,3729330174547207352,1245276865699453586812212320080529463196825756075959520,170161711725259698357772349279891399944,472846642586889,225993748123297664182642430146966594832,4269801720039974162,1916598574063458259509621684160089956558104,2535602258996902140193845060891,4558164054496519452,20771653705711036570010122649642272,4486062439458415905,15165900697084577683212991300057834766845224230,6204251407998584809004914542610920870759607316790482183558,20528264790460131840080213330142601,46299169043527127922065907944041562956482397850447989213151797265987702966387798812781397869959877216365592356331,2608795798458373497814302528887006747651190102075929850213929262449668122024388080,11285532917587783696517180860631810348279440895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14225809783108930288495700765741599716154091471158549065765583820171327125907850845919252230133028244553357740767378072226012452137063679687174898661627893374787821308925649059570273656026462797902558031889050702843926607905773148802552659005948376431697073631905643253900491608368438634159162851224195805680514664877152040247875031908476390667641598343769484825785119932808577813486527581868384234862915449388334636035465088399493521664808398662273285849869812155176051805987616459165982443822213399325101120115229826091956538253696317969370206496964638009578979067201400832152455254397570286218629479851092021784923690177708092442195229064118814466312513102203030638900765889518789677448799292103427223327942199408268275073714381163924289881913563015651475653388228352266769437125746044974010445488813129800505111913246849744778813724954630122667769435117499060514277003610833225139448811522304851537153432363063087477836484592663838804930129058287701725151335844028979376153269707400321988452397734508027282078104098102208189551581227948819770082332479525929746049145111444476410243652738922165812212861502163640429491548870907595214941982958625171901707468228715050520620129033554733048113458868407747132288940051770842322685755179642690104344736876058993876368451902497815419719210012778047088856129258943037105571783673805284029090704033733023324213130233575777761668259303968793706120884191910312236849750299196708577728209791688717926029844557443236551976442784988560885286117136749078552621079685110257689267666341646636968014362377274413457647537715540851978993542112971281416548138996161162373401702389541193415018905616819989534639516382640639784481252515562936491406208387926969919865168766197231277366547164652459730389369904896293999930391097917126490413390807877068551188438874542278053830582067219435395870997088876208423435019876270231201712364964981870794091253130121431343569515485298496724984153041484573610804840529621365047518824813973265646433310165580006657225025359172149458326558849834646202926792622598828680125879485895460589325617924807348394305695334576339997023106374962835754371907957855851900163007974163805763984449760180172151161170364882618695345573736028610783140957943398354217881739252739006061522771723672374937731465206046724556930943427025913264473848380976104339388190287549156421560937684218941325740290476895808183767589771065939740968635689304453115322293002013116340198703805799033736051241658354304858962335140498998797195952899822275190809661623275695005928992941834119492091663574130138478242744410031957099724810488024153159824943812776877117841885981928316659428549350347743933363944501542940428923623084209685611292835175936343200952051627965646643117628410419532689689278959580501332042565792916999455515499133993251603888422177666723616861423330004879893280523426253802270413344839853576176957534384507043119975616735836511998)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2476109802223759482598521218609,20771653708129330787032541903136394,22717170354137377332263135310554763,301058983327531287866418829,27747594227541633876106269963265678,1393964741804221002479084519859043618006674,115706865303,3050424506805154581182138689176,3387157494051966750919270114969,3152895787706754715,302259497341747719458072220,6204251407998584808982982118401381052868674607452808193695,58441194949686898075296,512428528084643,163513948826715592325604758328233830056,2535609513438380744113234323116,85080409446566175637804836508893456047,4594223630059447985,3451289536271081566087060105274387728937613185291398382175064770913970,28559821554692257059485352786372276,27747218134252147844790,3387150244924393752633693906616,265991427100954327112656570,2228558057861086761056303720123,52243088962916358268604,3723995678507222218809292891842,2079954478262363281442927650499,3723878399419406515649801627332,261155133526670056931206864,3733781919438559667073520117457,6008056057982337377287469599857928904721618059823445092160,85080409416835059856608916077070034753,3477168185889269570,696981374102783347463882910898697907349318,2179007819424666690570567657287,3050428136091370625695794997064,502932032605588156948686665,85080409278156758284847949072724272971,85080409446555289696609179166680164172,2864621454982063949,1388501613280131897312077593726989168682846,85080734133502651802055275002784917344,5709649635920062280552764076766525960737662821,30830530399284500837738250574931814,733405280515068106928855896180890768400801288721704807,313126546044700558807410538,120903798879048162997315435,10151633632257964753967335595082892006427267026009473558387,151279871043618473493724145106590477321612292138874,85080409327713050205361769213288130429,2535609513438380735317409572780,295012731618618159744034733,6253339157256301444193587759580590797823486352765638584241,20771713134086034446171294494173107,3377255186353266526451082471349,2535609513881156660471224084409,35274444560822589335483,3723878398533872664346716022716,309520579431803472500271038,3260969004756772799,37635663806857926158273,6277865081356184566142751337950961747344009166211897370571,20771713134083672740419935598290896,2228553225847157128276899801041,2228553225847193157073919125459,1388501613280131897320932553352704697346010,2535592584787088904004961871835,401548312415811247080608011266410812981394223652325042919037118434,275160580959274943604685319674408871908,20771713129248412454085742837114854,2525686645587860679074663114730,1393966071437825365387176421834016080832501,308311358410295443220342774,27585225991437814779633172836820983,27585225991437814761618774327339000,35569538438201992587258,37635880019229707380732,295011697790203145453447167]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1272381272820936423230230428120160089566871820688781224423585098131920000765292095159896450069948743116370897689486981993635680346059865804007822635061782535852228348545337888796335672910825062652014014761333900771085598814223088935423684978326625809635301127925978525135165364874997627214890707527024524455447629314189229022554746055880322881738403806067151482915412095379477773410479878007465958045049366300385712084340845554294211991591816441102135774779120404211215887677100184588937361244516684140876520492548017416597907702966730202646743597918817286194159415751099906406666004762668135860243094863300034200086008721767978033987204395843069559527715421252955719542393852631020201929786327213769213895244730240368447716477811969995520877452569372632708902432951722368573931655605495965794804768958785194529498581481806990135347163470322420355002033958531043262225612403906738663658576008188797798603044633631851386897764463931995300558365653180402554526618116620868138756309197839258885842257906503007788953981312326819605020378753194770170928320633932400466522246646009744769218216646076341069718389484001610716664419756037573434939559042944793920891324822454375069509790922931738036943266019729956048162045135678984835355273466095547978135382081440092437406639378705134596226099327836887419431515784542805175771080627673607991306600651287464331796146138675334003958712907453456385778119604389134173242637026130028354697049632694689736747726331164978104295762066952221220022466132668293836858804885501743382037862344385044767661883726834803534247705587878901620861359772813957462548603923967059411332249148124415699753967346212653812710001197421769880632551913776189260220575040911231681201149493072933629393620858343820544814891041942845238778141225073218429965195805108729308272589297373651502887623005582154659585192123338741969528999521698095662554351254612049664201081909248987090068000620354249606469592730645552121369055795475632545983552894048803328245210967167945636486327061437909795665546452675161785548486202335201324458621095754766763736938463123141287509122784423070363824631261314761507276714610902986944991747549635632558158996850121815978656106485409511338800581802800284415425900307647200447750438370767938979902407334037052013325186699830913872143544705259783596219213581072320283185628685331328798790405249720197322046085716102629581130006868481052434056610121608877536082181908068496455479398476377614234756951099681786710609894312203709530226811474253622916190401751928790140495047123618818462489625897445006777431240405029343490928942069261946161836807132644827735899499893993511560543618266144634741719465555489993901297374326140378511089286362817397552866819678511122342433490080950863899763073923310197225856069901776913671717732105968535917458910196590412892128207527644073841313128127981214998511401699450065239629993246952855602744475208021568856591626115147297198668255649604146730390389074431423256197638589274053123586750327137746957108107371747016675809523449137170540168646715317985056271783224)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4594197233455867904,309522645683371894986713090,696981371668616879535610481117577068816394,2535609512847940792173610346509,3773381483992360453135567300622,37635699906023689299984,120899075936034172304500755,22717160465124173262914251028998165,28883300214535773545686455465158678,3367337157157936372267916503063,294999742732520198994536475,5517630546505468005755916015984802767719372560547629672477,295012141214655439283824670,295012731618552189046368287,26713858069393738999842,2254113484646190218856530814700524784461865,130939343416618824950044408346765568042,308309292032646025866487852,3621195402294601773,327668424517679,261151591571659518334740528,29856974738309073029393002677151796,538787542870070,20690543876752105810274801710049336,36602664210315654473786,3050424501049752422387882272828,265987294813891301225670717,15254164748946138554231537517635654,2047343430893508856515712272018072604026953,332092512806989,272040188702045547884980302,10385792154261403776670171677894736,169496123933995178130812131365122746461,35569466310229545756766,30506893262560675186602127021320287,30506893262560675186564740404750433,9679220397536312097135554548405518147987613794,464029343230051,464016995133540,36011575443127452575847,295006827147071980487452777,3909313615108515948,3909335605877942383,3909313611885717618,295010368921859365391837301,3909388382436468856,3909388382434502779,3909388385120888958,3909335605878335617,4017487970317314179,4017421996933458054,2720464469087758473,543190959204491,3909313615106943117,3909335605876369552,3549129003306854546,30108635455094245337236,30108635386924524415127,5608032602848489328757095657276252764856268261273988582663916332951706,3693384928871458972,327677014583454,48600638889405387338035026665803874935068672043169,538792912627875,538787543918757,464029343164582,538793987549351,4197618765568026794,2416732202847744535641564784813,4197618765567109296,3909388381899204785,3909388382436075699,3909388378676406453,295010370038993982719666358,261158675986180504375535799,309521317409705596817254584,538793986894010,3549056431244454077,4269685152475916480,538792913152194,4269863279803902148,4269929250501568710,4269685155698976969,2416724942208124122881864771789,4197601170159839440,19797929617176841428231210399312083,4197618762345883862,253900693057180352771139799,551988125051097,309521021829217316309444828,309521021829358071515523293,20284846005062992234076530401061088,393660598135009,2792522055609624803,3404848873453005029,3404862071351159016,26861179837974454249707,26861179837989486635247,26861179837989486831858,340889142700275,2792563859868559604,464034445011189,2720464469087955191,2720363298985617658,297428516934245598341310715,3188794843964254461,1822441184408178196353467164928,3404994014356580611,4629973125887437062,3404994014357367049,4629964329794414860,4629973128034920718,227298716170479831587105042,2900529283439929621,2900529283439536408,2900529283439995163,4630107279459363100,2900458905568946463,2900458905568553249,1584749446703605406305039690021,2900458905031944488,3332927624225499434,3332804475701963051,3404862067592538413,3188689285478361391,2436561009454662877050690349361,3404862069740022068,3333066162691516726,2416674169685748197033971165497,3333066177724295483,3333066162690599229,3332927624226416960,3289422884006664779654913013852831360548199184517700001125435001186630,26612115992504192394536138495109448,7181536916689012798991107872011046213898774858,3441027209422121291,4629977526081431886,3404862071350634833,3404994014357563732,3404862071351421271,2900384138241255770,2900458905568815452,4017487970315479391,2792522048093432162,3441091004450416995,4017551756753840484,2720464454055373159,3296967015181265257,2792359320372521324,1862040760768021310176846817648,3441027207811508593,3440890868369664372,4629977527156746615,4629977526083004794,4629977527155173757,4629977523933948287,4629977523934996865,4017487967631124867,543192569817476,543192570931589,551988661922183,543220756851080,3441027209423038859,222465965343991384744143244,295005647204031185825704333,295005647204097173703240078,27747218096864454388111,37783111678449780795792,309521317409705588227320209,229723652944902799149246866,20771604159083880686265386021038485,309517479982482315373717910,309521907705524752689801623,309521907705524744099867032,309517775202445088764471705,309517775130387494726543770,37783219778036588030363,309521317301597208548682140,309521907741557939702278557,309521907741557948292213150,309513052187373504032680351,309513052259448690256652704,309513052259448694551620001,309513052259431098070608290,309512757039468324679854499,3404994008987871654,3981597723841145255,4630116075552385448,3405128185109555625,3404835679313471916,265987294922175630145366445,265991427100947726281353646,212794558642941571084331439,265991427100947728428837296,251482546378114711788464561,268409573888082164520528306,268409573888073368427506099,262354761052225871796808120,34831632582670418061753,30108635455098540698043,267204780931709796950387134,30108635455098540304832,552017923549633,552013628582338,552013628647875,4630252431102323140,4522135253719853509,552017923615174,552017921386951,4522104459341277640,4522139643713366473,285334240503034159461444042,4269929250501962187,4269929247278508493,4269929250499733967,4269929247280343505,516831403190738,4305958048057797076,4233759698275674581,4269929244057283031,295012584026615990944999896,4269658764196850139,4630221644776745436,4269863279804295646,4269685155697142240,4269845698623711713,4269863276582676963,4269863279802067429,4269863276580841959,4269911669321378280,286545526587043738820192748,4269924866682530285,286549955228785302863784432,286549955228785299640723955,4269775323435248116,286549955228785302861949431,286549955228758911361657338,4269801711714314747,4305962459794516476,3188794838594628095]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1679170581868295993149865798644196047265280017696286959242508466002250015690206137896501354737309815442357194668227083335128368552550951964570563004829106410621158139915573440935283852781781267629680616931584918941127560948485838493496866553173597990392683077897578147846074370840974901872060523685149716898409708009432305430242092471578114309010649418776284461856357177386593508613663198573683488944647689041227237127792269396379942520229222385719277550575707769066705912597326231659589897268792749744813859413509318216103129203167032759309474027353460385486489070914801241043098508219740901398335411275421850790256283685620957072449221939303875174556261936465527148913386396785765231277762861689591431147399496791809783413134295991451087703703075836677448656257155433426022366884399264459588476026248093358276235029511220763658245211896299453389132646257534375272391080220217673357484796351611998932586142392691469110925637599046223140821215029692743389165598584263942975278855543320964194899992697583103496202143831421245629831011923625310622030987176205134887570050038283420347022746530443746893148814556357596704423860809511858157159809152066109901213742908110574884612493746271703220414325373898227004396405073879954653602731719299080091734331427516467509860189294250063488391066560005725737534392301777850247408434777808714776763847289707641428821182477598355753438304450579915829377770743834026394058275258895862236388561880289104157380742766257990048570225371493445122299013927674179113847370100190732345441404634592462792876270072836127282767724558028965689349728086002562713353916183592016436002638657549435484356971542297783529281975632909037177125855224502964338777883607359353225609467654793044949387523179931004477333990814138240334548712051674245551961956832738992029440705413525011329535909063719900058538314172362557142504824877372921624114713116399077977938864581485330263395273455050879581870430237205451522245434725086032937304424281796797952340721902395466806182164747981230068984620384662511908154276805184169814794302024293744526889483483329361085627493187775540202221105161563009265514275969278724329278939250278205446030847392333802915859195101346108275365752250694865298037969500441485226994316107843835967702861139918968245280435012028025666668168733599752186268650646454945433734174605130585445670393941167456483390848329620057254338472068763605101186815184143898021624552956475713198139211164360553312436609759763115519149040637723243315102390289663544758955364255983022337314569502523282469634689981145650109933022306860917996817555754697939961070847323370985690628777903495191601907186248015066652383395095945347434928103350640001609484207141688484723317265546646407880345271290034768700576937350480364469612109890307923012855843050749400062076300509820502518922906799148151712525953223861419341271654043517766234354683947038635277583675307863380575712814618633336900888551237665345161070316093256508910361068202106012038446093953335262078735311789341976940097060235431744260939080594275186592005214752701890477627391289093673255569632859249801762790300559818445290157888086736575055202297677113514748854933901587516770857813118429531618179999016198775675797292074714314104548796505564975746910715580176445324698466504036497026629033380105031341895658542739853096254895977769029309898661629111103983489782654956116776221459562441434194140588947762135341751522147064988100152815888790456103003997588430591123507600919340781084862895719187300527654021736227389700509856028874951563616653512293707543835476327385294044041605164448476583923462225776013269900918731807745107368926960187725698537421851102081347028694335379680670098621177846825432851040490320151778736322362314905825756445284350)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2540322667446675968,3188794843963337218,2179001769039697793960267753989,2468265085219908103,3765255598414244362,3765220414042155532,3765255604856695311,2139341748600321390945778543123,3693261764239567381,2900384138240993816,2900458905031682587,24794892168196845513246,24794892297952102754848,24794892297939217590818,24794892297952102492708,24795396701117885360678,24795396701117885098536,24795396701105000196650,24795396632935279274541,281713661005989285024934448,281713661005989281802791475,280502669871779273676958260,309520136601859309996354101,251482546378114710714722870,280502669871783671723469367,2540322671742036536,3693261792425683513,3693261768534927931,3981522957050456636,3981509762910923325,2540126954376931904,30107626648766975093314,135596509685301224903184765609305320006,223678138114762764062599753,26861179736819384494668,280502669871783687829596749,280502669691635288582138446,280501489100014571170835023,268413411711666180753926736,297427631382417280946874961,297428516934219210062244434,297428516826132819005352531,481642737183316,3981663682459216470,3981663679237991000,3981663689975409242,3945494130235157084,3945494157615573598,3945494137751349856,4017692479480080994,4017692487533472356,4017692479478245990,4017692487533144680,268409573888082166668012137,285334240503047360043428458,227304030166014491901700715,281713661005989285024017006,4143749286164998768,4143764709392558705,34386910944130993793653,214005550966207418919856760,33945342142012089969274,3134881389465741948,230931693140550125918071423,3711348761387051648,288967807336567059718843009,4215751927169657474,269622632606906276981484165,269622632606972247679150728,309520136673969689182349961,309520136673916904034282122,3134819809297476236,3711348761386592909,4017551754606357134,3441091002302933647,3152834207538490001,3729294959841913490,3188924607005862547,22286062947366245018263,19797870205722967851824703669185177,262354761052225875018033822,262351219097215336421567139,538793986370212,3981454772028713638,3981632903649831592,4630239236962790057,3981454775249939114,3981454775251774125,538793985321646,262354761052225875019606707,262354761052221473750297272,262354760872077488655477437,538792911579839,538783247903424,4414004872534043329,4413934498418928322,327677015370436,327677014452934,327661982067400,340888605829833,464033908140746,3981393199377558220,3981632892912413390,4630186457182513871,4630186459329997520,3981632896133638866,4017696910007610067,4017696907860126420,4630190858450250453,3981659311526521558,3909584125302155991,3909309213839207130,3909335605341072093,3909562118963473118,3909388385120824033,3909388385120430820,3909388381897632487,464035518753512,233961733657485314798940380381366463210,2139414292856811978797349841643,3981659314748140268,4629946733313403631,4629973121592470257,4629977519638981364,4629964325499448055,3909335605339499257,3909335602118273787,3909388385118857982,3765255604858530561,3765464512067808003,3765460114021296901,3765460118317050631,3765460114019461897,32173914188804359432972,4197792511221312269,4197726519855426319,4197862859297270545,4269924863460911890,4630212847609850643,4197862857149393685,4197862859296877335,4197862853927250713,4197726517707549467,4197726519855033117,4197726514485406495,4197832090420259616,4197832096861137697,4197832094176783138,4197792495115184931,4197814485347740452,4197862857148476198,4197862859295959848,4197726517706631978,4630212839019916075,4197788104585784108,4305953663701494573,4450068853925096238,543207871753007,543207871949616,4450033669553007409,543220755540786,543220756654899,393666774575924,3981536154948086581,310712679785004512639494970,269622631183768794732407614,3909531332636322623,4630177654647827264,3332995813542210369,3333017807532862274,3441165780369025859,3333035376365022021,3333035391398718279,3333035376365939529,4630116081994836810,3909531336394419019,4630107283754330956,4630120480041347917,265991427100934532141820750,265991426992848141084928847,285334240503047353600977744,285334240394947768404552529,2476107382894164710101504371541,3405110588628544342,2900529283439799127,3333052994590616408,2900379739120741211,2900458903957941086,3441156977833552735,3441139385647508320,3044734649991179105,3296967015181069155,2468265085220170596,2468130931916417895,3693384924576099177,3693384928871066475,393660597939052,402469310049133,3333057393710476142,402469307427695,402469307624304,309520136673969680592415601,287759176700890805498817394,309519841453954130643528563,508035310168948,3765460118314429302,302267467199971058545208183,37783183744840985619320,3188911412866329465,2972668238117612410,3080825021809437563,3044796222642989948,3044796200899718013,2972668251002776447,3044796222643252096,3044796222644824961,2972595670350179203,2337513710559445538330243378053,4215751927169198982,288967807336567059718384519,252695900208876776013212554,252695900208841591641123725,3044734633616616335,3188920201175378833,3044734620731452307,3188920188288904085,3188920188289821591,3765464516362775449,3765464505623522203,3765464516363561885,3765464512065973151,4197814496086469536,4305900887143361441,3765464516360940451,4269872090124397476,4017688111767104421,4305962468384451494,4017666091199179688,4017666091201014698,4017688109082422187,4017648513778920364,4017666099254078382,4017666099254406064,4017666088514825138,4017666099252243380,4017630922664782773,3188858635233536950,144901349133823219849134191889670351802,2179005396702870815664835013564,3188933395314912190,3441156982128520127,3188933382428437441,3188924613448313794,3188933382429354948,3441165778221542341,3441152570391800775,3441152553748605897,3441152553747688395,3729418120178445261,4161781306925263822,4161763684406012880,4161781306925722577,35274102256442300443602,3441134978205756372,3441134961561643990,4305931677227494359,4450082049675439064,3441126189897165785,3441134961562561499,4305949251964775389,4305949273708506078,4305958076243979231,4305958076243520480,4305826106662464481,3729365358919298018,4305896475406642148,4305949273708047333,2139414284150363155545570814951,12982267467400806311717228552006633,2079920626715704056644019039211,1584734937823747352389596228591,2436561007091750084027724606451,278081128469113808173673462,297427630913880183925648376,288960574339203587943443452,261158970269240612908379135]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8979833936484452993657028165187282221053114357055664616950847787442998213941536219635039715351053859588233658796688848550804136602507263056245379786376499326343344816983199398240498643872061394259788717132294674310837810916769985563882178476004386583123554973324898470435571411550380634350727920921496825058750974417907002412383636262505994571926735343521708930807045698071157545085327451000421285917380011037817984037460408604021236784934677470685613446861549070344118709626065646037747239343658957232415352678607015744822838308029777364570871127057934526774072699933234242463274187316717096563025496999962382664533784214133268048714429120391332011869715650583194435608407200846082515790973826483932250103199953533224608335838491423555758502147926273329381407894803893392705955114084653958651167738172688210366378927506811712364718030463842312373993859316714986359240931090379594902530639541007386735508237038716037037407931594870795679946867656537489301454547453606635282958492862111014871202394381709536517576973047686190883826090856873188670304499142877912534354801585431314535672904843523347416547411876500179628247717659355732860714446140339693527052629950518715605218097371969749149867095658630971337432903955201831572254943580326372296917729056505488236622425729850043174120997719414506322627439106612030736670814521532146527503921758970156517217252150757776671436133884135498715740422757642106940050815373013059791269692020278239404424466912907224866741604684561326096575845936567107257234107481065363795867640506961018897737066293525268470342017011739138837460593958519433771119661482456713876123389438827855094407199362706918605830510160084377959266682505922459240760283604313926162560592032324292837616113753963120704998483305912651077246391974375680089230797131035166375000227256941895455571749371011633534512429544990386478899979351772407340205452743281019290122061451291590827652672928010170391982462838506925669379365536064128201546041418521301513116783801995822160281822364237396509252686537257445456846671697998221780260055606167770787034964028897744875342797282027972517813584306746385270524100922321975087743509163280986307079825614926525228279649092329338752333272739591737833671223385839616401014015362026001037880853267526631432407913190502709647036354368886452521004065185856066183882866003266526520606003952990368035328451237108344618701043915102788232298653242139343560958266594231371363316197447392465959759171055589065923106845107255381638844541225284260946019052116208668544284135702675871717581384551531124271831165694298691878444224982150713525855035857636933241336762592780732300920943362455725587840826203343233315628467890786382368027625311906412525573208158091391213040274631762426240795210322130708494717818859073753343350533982645651002574401749566758227815632991531393119874531090874424755187019628625464518575736805467708698444626615355124963334295321992455973510736031761891426605648251556128742192149917458139160511326937022629584966330960085675913866273622377582486196046821593845221153142606338942257059393554309606965897274058462768621332699462175857553034464023481830447136881311673523528675705581689514051305172213442461163587482390415551578215059044558807783029731801282346438498808391218060351256412556160292181597974715552823759115623919672939415848899836043241365980486499123644894976356224507325428292019455850657911416766017405288667624626400168224305333057903274995199878689628419692205259502679616727059548938431669660190162441228456502305097474698844139135454293558410854080123845154855601550148041823076373343606816538812108919636692923611541934269299673137072859646842110277055569136310497965068949170322680975911772989987130071852247368808661919882780673195838973028152532155375801864758864705140480472459082808158071527988677817514776207451951866777899854047016726561173894362357178729877978215097972056363013771088244497043016570863073918413963665150)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [309521021829217317921041410,2139411874859382312565744086020,2535586537648440792181857594375,2188929472002606168336065113097,227302258882196275537259532,279293744088092273029688334,34388009956585591942160,12982267460147251430062648569310226,222468621639056402794032149,227299897410698060177746969,227304324917506126621846556,253898044223660269723977962673650904094,628617437096413976125208966921281306320816194844503072,253896560878381844193487907,261153657138559822728277031,309521022027578026697698345,178940503226575527728786477,215210638998255837792578609,222468621639056406016044084,2139341748600753815682359766072,261155132806010540784626748,2139339328978659500904604511296,214000090081355298722163779,261148049256180663871876167,1584749446704686358186202901579,143569605772624238988365413941470866511,280502668286327467560152147,166828499292906827820227497280958901332,261150115507762287208279125,12982267469818657986979681966959703,143567333845580147722294597092966444126,2139339328387931393361793920099,170160981231656687144048347234068343910,2060181287704068120257170517096,261158970233207414619778155,295012731600467404611923053,2139414284445511014554293709937,261149820359863701973773429,2179035627817570763241108286584,2535596211121753634608466635899,733369833881748897290611301026061107014226075137256574,5296687759160561050149970347601887023654390181725313870977,5811884625070102944091337900639039053468826567756803910787,6277724370165843471061116714369653680199899152738939448478,1214212565989171554516800363926843030121632,32470161141624292912290,170159033932141251440337205470414122149,20771623968550035493797628031806631,2535598631334360073257549311145,2535603468218824695829374119082,20771663611648611601989458031815852,4610297374281391633022981579079988678062006164468951067827,193440528647535644902173880,32468071220708540951740,288967954964510066754923709,1393954106114065040293544507804626042170561,15165900695090572202071140444275536405828611268,2367204931050850553443844566213,35273904049691459267782,3723985993964836054261940628680,709458575161567023363306744340053627825542249139023053,2139382852079269301783479725265,2476109802223452991498623003860,2079954477524385385892320914647,3451284598551642012119601855488604657441112372583983811848213558111449,2535603468218752640433017269466,6277850110828690433699075037393116337434977442547296251103,34536322565486465264865,34536232504485276036323,2347304792507642404501835001065,34977260795473318554859,2178967919116730649118830898415,3050356800613450082207563689201,4522067079435594994,34684058707055683251446,2535552680641041085551484873978,2535552680641041085551486446846,309520136169463166354861311,1393950783449644545547652123200559959682307,2139382852079341359376980782342,1214212565989171578701220236793348524649736,227316080436573298571631918611824422154,265991427100947724402306315,12982049528298380028404998834236691,1916577303738237712725997696316850756922644,2535567196014765604528758205720,2178953410826303723212551105820,32141899810227363570924678478803779837597647620008477081382176,4449939106989616417,298632867258570470497594660,170160981439526634759410255400004005160,20771623995146403237001125813038379,20771663582629964478425108410543405,309521021757291681923476782,295005055701117575633972534,2198842661361722366229431201082,20771604179638571621174652308565309,163513948826649093879038051512513998144,309517479477901026290969925,231605272584206801386067586121604999265342920539245976796799654508231706193272,2535523666421370264075031686524,37044827386399963753855,284125609867331494414265730,309521907543375366842166659,15165454163532204073131578925150573191020293510,309517479982480116350463367,4269801719767412104,253898044223660269723977962672308727177,35273453658931121892747,2535588959633141468272687066512,646568328637391911172658051441375625910820929544826259,24351954225629182438804,20365975776477002337445484609940887,15253837913429559394656975781244313,261155133094205713235586460,33945288105411483807134,646568328637391911172658051441375625910820929544826273,77099920817357994243006880903771393818359356632482,332092513103267,340888605994404,2337443590205144230533671562661,83085188219319142924822189584050433455,13738544073474069125600190647202798552849460657,233958488471912458624851263858265828788,29856974723800044570442618959867317,5713804938591313615181520335812002456826482222908712988142,281706577618392367849549295,10385831768338971542009828029902322,5836449480286608343772443577562358694892319505513096949242,696982703574227492932242956460820124151295]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7316012167293339236680786028318948026886334073161852142288454475752675935288426704841082705499610212759295412802078771619849257297436192896063017756472787371669182788467620469022688452862890061289411663354713135184228210608140319436070374259549567595819386335151540786051077725215626828404857546634570891209395011085951808978970531299457579706715689100167636060758390598739950392578330805362202138004179644225504429403010547815683640115308540587727330882794548538500444000930868807938462895148520791952018924887825741330040430578166370139326134290094756900352657058969182607079619112985148972880601178724306629483359265574023048506447553098649424950490923719307605374669356707782125784748808527602205530564403763005229365859125503566442798928835211650920988269864604928894901912931107051072095212907101239155528272108357454690185348085603507806035136699969761837016428051066902130884378852746704384912155714354345394510413378542063233138111136328612542893027739799526822584799064889811452113604544328960151378168975920460492991295291335840495382645544666274292896962263681949925077898253102335529383897928542044648513582102277119338330792247081910080762911450208442637347850172043273917421930080542270706758402992864648995491375132652276134337017219114711162466484331543414397215895272660402824472911722719001547338987981078371659248147931443698372733671177300558606869744244637904127525817192309700006571980885822623312046424299879876715109433423347522268757303428215681627698130543159117576478027621348685745936223219035831014758301704863596546903347802014851713167886043859807029945135160278741192709156118777025429186440679068063655414568022024467868524276866889473479249331423235461225336644113493387704473363784389416171571566831494485488942318306896785964782160836785125000167616939371569869067064062425641640024843646112283243509133035334985518733925482075993959418657916061149537194027443351586229274225327505852477405221246502296504122817226165554292825449097596197363774386434667418057112825578201230079146518380209858209355931946771824961793920893710298878670756395670488307268081235672147660019962115429367110946769406722820439261133270353317312535657671070149134971639600534895468423387226157974121388989904742661974739606546597138450612505098329503056626927449135855919115030106524337677661709852911320421076635472144209442746215005878849414089254033978219387055820021200978228684606099763899110511850285651671795607310669845340104226817606957866506699635525277131825753982924376474146904791347897214369544327529705926049510410330892161839505690634263106970196883488848796487316285899558373206903695945376274643492784274691586918297628600424323935413082031920233098901580162651166460949468663744258017106329455303125554261012702504341874726830114791322991821712544608491073208798613375489859500639322123896008156471560343531176741726272864144619237505145956276795928904572367885554969219686012715491450414163084483720826855341574317482968546735847225425718378905596755119967397686681596837643422040787452584039353326868574545818599645000597712093140296676120900363771546537784824340442056887409290844857708167580632434600862349005897748204161228713616550162317959691503856267921069986190735411690461060022237405182)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535598631332954807236491750950,28558900509164714169729300489088551,16877005108871725987103547402497633,697485954417884962790712931617676081155576443226173100,2416744296533735573023362297518,3723878399419406515654096596655,2297877871589615669211180838576,295012731618629163450248881,28558900509164714133691718383447730,17850550866327872476104103329410743,1393940811561922637386066330777558029446843,2535588955499953958034035715773,36454964027177931058879,75730094260761243849551115246575363481278797402637342599818974,6277760305571625719175003537745202733490287373746946453245,27747831922914379166236754385317632,1916587937562055419904715625452750540648194,28558900489821163078004112812977923,696981374021534855929304634939154931461925,69792412859413776463745675897662667812607152369454,1198452906013359217077702766391,85080409416855611595542364773040041784,2254113484646101083546334440602290145603388,28558900489821163078004112812977981,2535528504486714880682568462142,1203363411144443282389293368076417704144707,227302996751809671010332485,4215789310565003145,86603829964920094075601389447665867600396072923028,397755486299115418749251477,3261533661523087677075531606731305830152435516921520500722,1053684228925361957267776383987017323435209889749184506,309517479045548845933932540,2330506212379617535219126369997999151263743]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4080379373024318765802949769286293618358666667147118105864870306404997230644940864960861206145401565142345226657398487344945990753034504911674350043705272568857500613122933049132521192030660075392548118652359428878508294205942088954473299697596843012786426959714510225151976967841520264824915488448420855945663743435051899974688148563508640350456820026236395337260895479705601359894119058457726517022277691962072336426064829671252948598174707869384808154663573151402621144429511547896775067816827029925138609942650580169121121874708274069176474692014870446896809245390635841414050837431972989727000063245155074894156072189709282248719098914869569601012740934664762409381908185508192090775846472053958030025914276057242592749527319688613182805022570711053218927169019382493537675178462126190140805963872440001651854591921298692330459473860956529924110212320627012592979136826627262494485570410048210550515291252983816796960854365598129487877357446665050877300229204077029045967017816680912804081209759732844890107250637107952037322083242365618682637825066932234130800853599298965790379676420199034534584284637280174571742215982598159727565574398001488679174731174364770413644850084182821570015449109123978340844600397655281510546539132508274259784561668693787302714387125047700649099485184418306500656028048173525848757129094113790851480272164710756785804852031830976153139227955616865093794001858015709082648427655078463828771729205431810900337537885136564646935135427304405747742489557538603154959531058753080794163485858052263483383247036467178020939390039234810835932316869809741400563352743294421586361469129582585540387112436314950397325050944438560259726248524534655486532476741972176045049385597467946907201058393695820159162762190889224832663936050123768366195188594812419494999095703933231106045639238657630225828186476464156479238980206164447051145951522086454123650297696926457628787555748973805989054644643702361704864684668298625803516322013988988388478419137438344948490265336628094117526919305821920145079420980178716836962482483249790861077706027942402289016897745646086584406622679623271611191693710872874167899644717294547811840052097213226236608851262417142705274096049786837454685081809416537511301104445853699751001285078235206507439421878768387556881665180750228763373174950170074030706933526335277138642977686120094435915987324223273048047815225045971458090196449520739712016318545338045256330838098540147504319056105842180370511748383559500496504056749724041477236699704367541624324034063781381681615375305797689046486697244755707569992143512916291136555360430519226515531978512305717513566250186441122047756938436146259450959743294539557652994082830944467540925807894007927150073043374901254398934405357446948329188279123792746095369784740425930476577408253810132791277283918881784940911156368899583224457313297078545143381512947884242934137766572)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3451185855823133160940826193164882669770872964733509752336571941040133,1203383350537975331182300942282685817434142,2535530924107241687664913035308,696982703249530646889806961069730915397677,6302184444848712812431662079537586974060630027070329991295,303475654573278418782072965,398136432889968234766663988801351998771461933127610564,51426039067745885020308260918429072327683841758533916928946649,143568632038667251740739996717091008989,69999366414499954858544050610399786696224106943448365712799648763791204937671263112000486091629441528,42186924933133561436663673678541476336427350587136229128096958614664262143]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1792538132006378139860794305346124419122179955090821267184111663460583574204178766477180943194174742867521912749440560214735575089581584495718151529844397842699427748592245800349343096644046977975166921659937086316889751547284147657212309649511473023080487241631138756786644779579449007184898037760842546549634768168300980804282283136915665488114075298730693413562344481510965830708782672785471869883624089638311447846517809005320393853223986035702512918110377141620713595719011040142260641955307368026011093803853158026377748864417177238142895912320209180737581296286765493879818723754945601220768759438623262899313226447096711277592844310125861923708847602251032056802374546679721787014005649999206053505530462985178336592512605743523251553862323742152036079444489241767875087168541784369086617468737777446161911312295306813214402163086227772362247205618995877895690781588840580848775699194250975903792794096595271966780371723951685185939883495970217326551863303474755580511415961309602038253031563931337114000863531344552794542191808650390693795041679585860991194558931724363436015686596726031240063679755507239572415971076954321993449083323970999049899976717847212272543265489461796290841669965822365602245409782338356925361848382619327190571914666205152211832788769833172703417892746601400278711187494544461428994328077949953891877446997309044748133278180848971391261807002976977774669226837300432095837863489258015124486876371845990500803985922188706596231264306640229356067964482824899283464745943051499650759693665775494819753457049505064076021615772909588905152173085768661618203247774951610540589027761688478767494857647714257052403576406350493953275742205190535224790328915558996160605840627148511386964863789630537657964667718142813897291672835670627009549530871371748471016918694777716926319463524290096032340277702082668777802848229398079721365702561998863051232304536398174907112610824108255670624065852537313587707621705683812756003947907172440426016151197011604922445915516778998432385931270172764630479396440066876500300951432868239396836372242452598133097849055689498168998929420684751415377473891809111492168745762065779391237737247387253641696910292930532642394415199519793306057907083587952711651855463579178349834262184202166764077648173021584689172722872039164491554524932722033253671869835622894679210135064706686779343185398070523186738609391338670161678224818367162822973108331303628924498179346216677450602434845281715964410305131148903666950744436995305951735160996232816555252754633457951292358803815993914009884338878918684773665140752897353164590264022012727202989851629986074546721485447196015458415367356526817448948454612932107822544036770139171133359750449597790724490271822803094425763010342356294089775255420)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393962748367885433997987246779476648931915,383158964110601141660912626635675530386027936427193260,1862040760769246302469631128498,17038771241278911402116750635217791651627545524,3783299521305050677263940301749,4610165676909312916635479964132359643515462585941194748872,309391820716335152418302604639744787344447186401733892046466757579,93505754326282977017032632454842812996514823825864999872158937713323850613749595572188159]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 564830781194338289209769540057315688904934821698428390052695433557783554001980321926664461851947993095722509108201594988934193803559907682008098775391211105008817173233672385708987478232531004861553428589720430079445066223556539969325471812310090532116675849941193915216385017269074421818440216920303873378936850767745860970459428597230459586475429592767118025319401038881048819899590038314483278906611768206239214917793437786149142559733577506295518528483916037637679249498308620085626818698891496336260774076280165611600062946919437460846937729162503676571770315846252068817486193103183901749387894798505321120386711970547509556083797624737485288512931207900088684738348797502555516071919013184714013751461492319123985526786821911490355509877742278400503337508395346422196228573206019683185190253910282850147974982866138829552269054968997348125795545852631112295617893858593560709202712719931325266449600338376635107052182350400284491015312297489323904242226823815731382266882164662598351941774899120405670161678799419063857107198484993034295448039116671953134650870671661110772126750987709421820957550876135962140409173837933670059419492326956920737605883757700858553345232794960053501869388310631311540219050544312399510359176093825205621517178424258541029148691208579449403939693159816825652379273742245085958053219041171685478587417463153744135477985615949419862947729274479629181013810900939399884299117572894163965503489102937956674451872097777341088345331457626509055358149111999345214945372800366334027150021951105632600075249403940009045675653044588863322422109096635742718399209633856102508151795381771960425070013435698225702731854203117065276554323746807952721286825372555774996084204530440582042820448107642896299888715156090776897612982722399310142544464016185215930579129575343817647012691578529434156579448063997560303670542624108739951963945967971690297854443137217446525221162827449730543275076028544690127489001324940473371426416713423456698954277405349949501588463202235824386337368091291397092328870315851593699011857538980231638801831456942534357502050716823634935092890943715294651716399540353970093571488559130481857551835422012903912611367826026885293050688436474102309955844782021307114650590207605923538942052483358468839425963052406076240466180508459077470603336531328640086515210212109730094467557775764150600686424190297196222103777426703889207020543778714400978049725861010238708891494896335314109120152698705726795975926596998737687763928252997547693061310830900314730564374136881589929342889348292163876233754032955671142086408796394799037779586909896230168606046339839483027416456474819060351437300304125090896673633909669548844357560024814770556588469359661872210044425905251659816861659660567296800717406471967998958151309)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [24296978145744293104988904869122958883661792202360835397235990447843095582,19148912316904749350100104012772453,85080734143412216745436443131925771369,148219307322186890113778419954778911850,295012730825764712262677612,9318339220644875188706648558524130890985630257109990126867,1897363773656328751365454030937405756205213873119633344707430654680734753402434852,253228318989209752806616308317693293866,419088520362744059002032014563172632141249382063715710,1862077027363117149589393520001,227304325025605711818470787,1307410975825811763841018508682,1916577303738237693382446640609456393434507,3268315252937081563728144905612,139582773647307166123072249124260756808947792229777,114634503598,11414543468701693302226218143541450427898515865807193796919673591335128571297566995932,215211524946524076824802781,4364990335613596728830167833987964686400248217827969644006,2535528504486444589916928030183,2535528504485831964019036927464,128623563362609897829503705203651732124662151820780,383160425612238472563830830320508246669047592359736817,20762852689962392283127781446535813700469688290856440784114444916507948537,93546721054700220017035618974519894053678776071679]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 22742085480692919598428123050471158209622086803662694006215780548846367935841199243049005589583711892952305047185262986286748732577699704148672310968362637876154015166418477439020690640162275348612996932480085427176653705784944006701533042730748866994254477594280651639624732364107885007205747004145537097360480127270183477637642556676050889086858540355192653557769362804999444998914429545798680686946819244486370849154310939020443166039881178638666360456086797818691080983678964475939011410065458953197915614316389693291480081899715068007024552324256967766068252572141873967222560489399867302252940484930389363098315222298709504279463949312103658066016907189799051135728893613424524055970558766771220104772247631474236905878596599521483890075025831575614416685041565687802011606216587684439673958177772517799304126193374052039056300138020179199130432755276320496678567024713339242330359484793933055785527929835590428826792599471568919977421209688187102849418957921592109764384653139922253975358992331397290289842513608165922456731155583751924801574322854654784434796669513532158519162208176719350067968999432452514572111658135201848295570211599081551687753955712290116263969768336802999422038437770300274661138680346255289626997369085387576414823659976235945363684824316325900645779112239221751346656607426246317424752402840061619857936693566139704547602444852593022588260868307774155256480131768196922001755952596392222069909310776237738583533058613269110211530603522134737350838211820980725867884715341122746917584677381355117585741720063786414626888955178834115261982473756683834678705086066867311457403510521537344752062426557963382501644134919296629371056771640621711071159907318671957275738531698365638644136852911377246206199467333908144675796777589101633939596400388306446744675880580077126979104021403516757331996118814141865855835391246951389373984754544541962495210726975963715064566112601752663904929583199624878296555157598321053367815067382701049456208362645611533979478091906133442311628719835340601423676974137907956069018497990698932955012625971692150437590056045465494423442074926954409977411949198784510043600878589524478232202272871537898222554893110209398150429976952835527274800445313562299254980129008940914635750802274078808958172114267401124427249110383449359997257324565272008132328252522944676037479352207814517493035692139485203492209793376845387756460322556232488059821793084566855933248639366852789164506640617690881358260172292261979273364433553084257473902347890020388776358778085144235868168327885073561505061883280270969857739197380411505821468913426013980208905456650302126198150335144200265967987695629929404875857870198021938324283672021753642329895422725561798951847177248450734158115966526760066565015800525238920319847621223677921118722765091636347927496354772154985720676097636)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2179001769039679858728206480961,46770907227574294671499326759964745500403341637224,267203747914057069894874730,2265004514635143648297930482963120938235503,696981374183962498648047078115521352316546,2436553755900015486608018257539,178940502614072778361288325,18743006656268116523824427928139400,215211524946524076824606346,309521022045592425207641739,15701118573203650442364221067878255382579689103,696978714916476474264982386881187235280528,4209121874843481996410426242705,85080896402660028639841881043818788500,3525789856442185996880531568278,1366659066207492733503746379583384257017496,114633651865,696982703330590948569117677810396588455583,2436519902286258062873483032225,297427631382437072156178083,2079918205322091903617055209125,85080409446566175342656931329540634278,2476107376105762890976389379751,1862021415593724234675228915368,2476175091301586310109243389609,166173459780890634394043350048433977006,3585247971820222127,6130643719493089547006949089724327213682885330715355428568,303463109778391991545771738,3733781915305984538622388877028,309521907561303985727092485,605611567831868535036008148699592690417246143145771672422046250764,1584744611001624076851811727117,288967364398536516628854542,278081128271184132114953999,85080409585234804917150802399112738683,2060145019929479540642561931132,20365975771641299059039754670258051,16876549540894263308899413710616452,3397062224620361103849827088261,822207279377142393703076369439114132207499,295012731618618142563153804,44394802394696950297502485938309561213656224681035172518737834,4149729768505872302190252537799,20771049441046023515519247469787082,2535562346734827625166914172908,99064264686,3496097430124626995241842915311,261155131941134673973360626,44394802394717411409638991068133443704025215097971577004144639]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1395036128826814407086692386319965678546738336177665573891227216791036650005478267678681150171287414610784995961435402671922186169474941988216308397589121060709329482775881736445980535477470321792238424554955400599266314453907281340991128493904976864113116414361164279862429273742415329167430732712575567143267671877079032485765657000038478519477592107127857214280751966912789164167130938233227938724133558916006544012544143818803053863738096712520218675013288354933162042109943724244819271569422525786493195712580657826310743567465380838907183544155639998124639667943211405627509159361128561215179502823159005303068339677833892456004988611892736051370580824856079562231256114662477638611117298161782095698509761056767354914653201627338039790556415644923319691369188923190619735054219334017507388591514790236053619640247700483402514814502007216257970254755968591627475098240433677189013522666710814517402547258754663347778730818532156157419878721415415933976973977760182072310880003361170025239924671808582213652746064437044872937402613502565162990668724389149525979083763385217930047399027504776399968984302142082672218720240371246388058109090634220980632601000577973299034813334311543408005015172938779183713031496572752882182956884875640797405481575013312314999212900408067992495060670328644148825882525180827040165863442805123336796422569535330904612305838563565048840909423896638002393928187582839255699991797949804338371859030903285459132714620343498867103600217331558072005629905682525525270796360166376425726245880869964722007656190000190680314792492341528825262639338689944037908616722894445805091897060589871578875782181026290178296666085737013249628564691768439272466968296524033639861404528758732588284177251488102007268798039390906428573369120711785536458295445119406540825396268718928788982331531885371147313774067712297050262618181109123473615295652456042462271932276496666485185144837168082302570529539967148648745742541223213894333634304433187834238369467119516666393572910706910505463269784164683004110434262014879921324461191212771178835431903177087602869289422159367100131275877596893819109020486188127016647379507144054151024807185218649682466730687321045790698988251929977837440970988962907763773771479702416820655696931987718322385242264395763507905663008715683297192513824031797710637453903890347508618039965201921034643069201886477443004917192667872356770029020385702805878431747412685159096057613706174637127253652054209129727673590609544732084412689288031825324776043353017992395751188810476292380606742076503366707134062474202273663858643239767007100473945635669569694541520137749830305566622859374790639123540503365242489686887500921043233280252275626007165992832344074418898244309230279566664779830930144337746363001763879392862090763385389060281233492749029817321957978017793701640626744283969546908062833839498632530402004525396620495654227323394637157791030532207377297232)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3496097432190896545068362774531,696982703249649489134168797501668012832775,263574018381736817709791268,250273620558495683493509186,20771524928510009045533165497104510,309521906696472113339316412,29731492740854491992724107445723746891864504060639509584722148,2179001770810855476200010037479,383169194622062457981340012810585812997040748236290354,288967364488604090190805351,170157735154665437418877463789403126132,19482031767178800019834,227297536119247087384541564,210649895578561069550746154336356463240352835023636449073006295545,1393355174160157872925261346568764612392534587846419196770509079015409255260633599]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 103957038610450975551098608863498378671777617465259393740140335656509938510962750222679227238579510033533872425491805293338831940998724817750427393632652277564958962525503958767883185910353302981458051887314300356418922515410203257824582736438687508549676177125506118425446038625052422178602087150411400478087272778796955762425109912569414280318993971533829243761117669075480944439350851292899228950493059791501321636926968566930261203752997687755442014933297047173204642542404451628929876799218745951942954273280739114635248789475291773024771031832168346260729541841833516568219064270080786478722544943331155396761630455982624553703502744241453614979498769954509650687646845937012725018716490229620605076588530792526696185809246710299295756204782212637633094915772009473998160846632664337290816945761468218610003478837705406564603285462562982548514040877792316565972061508469622106617941201936470887159452804579530562251943674825005204987809504392427026070605410101181000056216379170875461427070998898662114803018084955442513929650119793110982768479449157959933097877125375973610353528679680439825573502311444809932779528149768627811154513412141021784213138457269990847227546702430076196108402435566481359241824525963611786690035208858610178420393467458626259260711593186826300432905047029395848171368857537086743554050834795305673955590020657570161477720361472049785986605372463016842092593272984934495279742946970553482742331560116998783603959593505003091743926343429682846602688563414806470585571845321632574366507438389272213622273573350369593412950491501601420794381579447530849380807447990302399730215238303186169607584601893098132408087306141156247357777701365298284154789283649436789222759967679398152771091620118688120527894670876987257952250113874982343228827738653825254963195310618271400959598923694875716738516077912869943117473074685320011044548226876403757068854422351431233583284828625175137880871686246540694744806290104556468936074035671037881569451223227515978721623120408446757083155325572171786065652040002541158036197037836373532963023976437407203026231753337464754225849605505980662743960726730649464998090401696885387285761689227555782958906696701552894464020284988175533502805646859824968097310932610128695551128062651778270539113504786092261701253390556297593514840154004415010729412155528484415243420635367773700697392258595697080326801075493623494878542710284479053442759960035254878628350262667018385836735616424492822649887566468143382071454774772533457181023027650759940130671978012938451848146959615795226204176414288621868966068063943717011387301959954473966951069111371421938149231699792086748708972638106184416469182798647452951373097606640921904285365344019414170527236542118726532665734245857465454853963297138387933881521323740588567443303087773788012244335463368270)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1916569993308789352867437735080220267428362,282921259344760264836659739,843988009397500809115655253608614115293819,2076159454562699464001039170744568310707354705439543998011812765809285,1624356273226525499034433763999,1624356273226471383263620119200,1465880602580131108274844875583,2535530924109241540995827776320,3138913080781360165891657658530748683261026671477502950271,128619281042344424000567982643467833382310622542720,3138889117635049865202196092332407547943110976672115375020,3138910080318498725547966586365787116731987317847992220601,15416493375809273989673173392964553,3237013747484249828650827236294130291645995762746189593591,3141133304110253102505193977855570722299104672491064443862009175096319]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 554952437680723980735267094766187419666815771262123173443752423272603220605455227332009153307285062206814930734015283367495860981928560353881302502368170790270243435258401292467125456416439194753785552201706421579202406588857361442844012447090573406561992850004872908921689845640530964715170756248517155707728163306162647441891109351539394309651935072268957287205007944873153806837908181324230978447213646281292635356340758921157618713072841937400230721807550737930577019426883658249670041300948961648589006992801842583731755998275558788480190548952088060503339740635955319970244912342073999585497176414864951062147220369570768876853589638626166071187830443613969844350486792109561950972275862059159212443026809182986944391935534340563932699066206083668144431901316540029803856422189734758722274270941540831872154480744766314502211432545438184099807152000209333284125127695108656807013863789645175851697902370066525095307816815634509993368549711677170754576159943545115853446330049627535430442096860864421746684607998240635887167801812053564092469771440753877872462158725843690542226898225669928665416376406134920069286953407506394845481868971177734826453839795037295791482216731326308316800590355192444067504182395904850895739995068234377244152813825991086858108821008804718091429903645574312784650291539135685005061756320291787939481859214339978433312656828039429669180956305935761102418213906551568032049225368792771409103569193370177319010374261810248734750758774801266793240285497966803528986011268188351316605959863491051119835110533015564531991267452334620598330253504171342955456548847170476830556485654808299168121277627081543102100977738323020556077392846624228823615413949312034660237349550287456959866579711658799838956928110781209850193587674510796466156349600763544384751392049216774799813959756622610609579350662055267347400634482183073616802271175173770669982304504692467299257059468102662907341951618750297662295948172042565842391006893400923814983933233615585947958732716796518641009215397663894907136011006395904917067802600179338308042089731561212154549544073309732670557612368148395104084705930215709500398704286360913910550600313479410494557910435321922639562734099540586253166136635479459945036735274989927900914896932272880974983486602601370550502443307520377807609629088382591527542588013959060830880487398290003974982645680260674643862201120415758909678642969780230476846402813491992397454807098113808773639417435278137060403393538135122592085551584634653527345026541912624249123438269567322685532700377907337664086323586997084705834081344410798526370688721231267083570246739120079233001566810565700159213398705277240424951675824761095881502802094269753353046653508038322898919181506742290028658186475840661755202209296600678964598001098836147676771754262404260)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [383165175492559797998314952677295843218736694421798013,1862006906713001397262152907902,398136432889968234766663949182433267401337153408908559,101555229588330609163975953,769287696693425692650326119820398772809000534562749798,3138931021809995416850666828413656257557682958897015864739,696981374021416007640461382470852866129318,109422526375739780403988162786382544652138408074492704350422338054697511975490356010106307,15543174383784107746946034878593052081077683776249369859142074350131567460239224356322,4697636203183318671228135812329671354553150782748072780387857889502482785723196678544746775521854173332553215]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 622571294020798502685954993538086933286706958359088220373467838708129047481526642598409242762250362308119180314049720473196563920899375014381729336137972789209507307162704362307377043127842074830515322364074442867307473668856144718535195489892096058030790152582564527570824305412473367090738908507417916588297823906484540735375771666204935799113343881660940520392225875596940439460072424487657309885616871247128470247332247601503304053376026915649593445663570350589706649333818726812709133316929102053195971037553638234483669606239998612606957939965341269829397569835018833940208545039869644666025480997687969368500033198334454194885993697320385933371821254585817821014816067451384042398503767108782453564447820284862034126181335324020949474370100120964472888202784531655926541890443861838970710338359971772761930577336786055867869345029094217614328214040654703628422528153447492107474649282944309965593070129363707682358983422323240567659185472920220955159805725371001345644431761764747382526517635729845297535923644853593913143382962517715891054270803493376761263780748508078761063924518207535927427252112166978042670675060981862175441449977609934470943181748181512132375394144165147668541453201388719094587315429931139405867785617161061155515049097421618770260726720796432172945060439527650163991349372650341417970856629243350041536569208404041402338484597867415211603712033266781262394038763255974440398041627078987818363103928660953917844455605620722998816503349932174008454179258194674259683884068415703066054441504320008988405252892388157613276624898129914333358659486767218996756332977941561517583824491918643579461641382355287590001858586175423878952535582583975133985649951105614816177480096519933963670833786701573228450166987467823581649461809655639110624363519119482349150533266015483209782451175340179001598523908200847241864066451468255027897038389318703990721453060498704384747243645865336482569380578516425259980737093238267402839231867745687811099372556106967554830301012451094631908830392913104272844490095776068427060305364918765831887608917760827446568410641652339405992418069828536293631097524722084809864320506070076403588670936746887459526990040511781139691096529891728376015146506322760831397815563786244562144683971888387907950622744768470590195300387371121708271090200242074187091948274265791563950335086576704391585327535955013197423692871571972620137415823594496785487403694066991204001960563408872180041325832488767367368994138906196106323278418567518337903579738525629607243015986337143893737436215059747562751334399622276984483757019046644949622116384306011661793258373997700826458822181587562382318318839449321571659719925652974519187000758714735789356379578952133789301186043006954888333239452800293973441709690190485357899628)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3138742452291900391002914458504836176225723383805030874679,238176244948203254122692152,2047282288028364849369097157541398073589308,506845536882159421460103946813624448204349006525823197012449214019,383158965002641839967431576280588875082661760074169924,2188925842863928054217504734790,309516889110017677432471111,261155132914114527249055304,170158709047117440191325819968521387595,27155877354625513438799,33913100087572523981766689873870417,85080733846266708632088552369308712538,26774038560525118978765806822112860,1725642294253685972131961834442857248295117147852685870076845946748512,1862084287410189730055487110754,2060145019929407421476946591331,81488440516912331826547758967668107009205654568552,17850540996659252407963183596748394,146231631844632595875175642670782004844,1393962747637243261255917841398660347641490,1214273716805753064185319942016451041312413,282921554708838226303336094,19229903306032594525466783772098215,16551674418184000769398235051114187,80427056746302973590760540080161865436,210649493230988939867376207889517752612542360626469155414714269466,93546676540340724245679851678708480390840759205668,3387273556539072474077889085225,1023675710514405512932405553099498145333040,36453720791757076971315,27748544975168081707646068865154869,8251972706159904779941908111781124901233639223,26174172272233736096945009290842694921319331949187293852492907063162617768,27747218061667197403060,11463280013416733469794213535717027310103052228,184557778710646652231967035615688219069147600270201431658714338395895972151276,20770772142470139824442782507384829,124960413881153019519953103207099416575]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 36275599853658788892255069857956050410682681464892623777185100913708258327974604385305312895779293358437109992908902834727742966144168201907870808909810602276196447506058282023820304686467536515980882642271759487229064480480775923007680190787053803230570689600880163764973299522865066586563382814220823082774898938074263709910264627494917472277279053204877446869095539284755323983761546916589498081222039745351598858760067256495608372761852868860270186432569727241537670245026750141135133626594098181984435084292306546256229389425982146102508080310066223819728071659963327743402768860835348060808776401115520588801946965698284403911770531820782379986871763137827468587921243090393155170923657243120698856922097961912351587874741563345601179721216708830441651246467272918114961465684676759057732654289113243257074940273714876370212592558419291433591179558718194429944643986839467471187032704377064952693716189500218609089612856909853353672141645453116378570353773834704314164078719879595765248402169549170406567612428453299990276515396039410389119724503661995719232116588490472618819921520388911759676997422431973253930905549707112917544044729232882667881460416020803600802098008187436839986799560547629594493472245147948135467640696393944858736590080757594295026572072284310331519615057620110951453867975609734215200646369339151601108941144707051873336002403460051934537959956753955582092442723126666088064763838613575934239115123706165341730689811360981195112136071122524706789291249494114446110175654754527489794367380510344569952609844428873971592736562675103146578504862810091715271827273886878692963861187453585420987956693974368139707604246019847615675455959459953076360846287364667091474064680066376717075257715909770754341514386689026724191652535274365555101787337013372535269279005350788313692919880880737624318887842978996651156202860030477106263374910390967794209788226081447186470722291269914238559999034463999075011618175723506692903969369303923809165353753751620599876948530960835696671591772426256652979661770071009877561255542708619696496908432670204867063224287696041281668778095136010178290712124112394874135642846301390747138575626661480051240922532112608405930482752137266234085020491323809300021207671242786429396111166769090568977368672264596788528760787343533381459778886552224694768012894295853189479337308354755035646203898198614628841189777108779335814482498074330201791692036930523397309414506946066048657216060882217964128911081638499491680076562259600920299110532429227746584644344492808592172346002353287276321288490188524914230649398359070224801079318790479716612970349416620163786414242270166603738340241561520045312563787347213922893758518082529891444953695275192597637593036937869690682904322413750769715232176817709286282371085401919265265933261990134259225400639436393487605118329408178690467119635183556728006565317367001409231960298784)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20771009875323865203289469905420299,288959394504172196780883980,2367161405736433252528250470413,766334008129285576809480287614196562318130034286051351,170161143778169461150926210684360343577,93547078051767582522187787124387058048439151378462,51427412423214623895754581127555710809243398301990649949208613,210643868849733359025549338403296015737986088896923542638270267547,30506011840789780536712614140756125,85080896432399603802361754343008125128,14136488673965775650778258091865927998561884808325542087804057929208217820,309521317247553995839914206,383169927915438325887851871053598931018802057270149353,2070073923553399467178153263365,2476148492572930182307738697991,421299389349075267984132935474863579123764506285719335492242915604,4197832094177280335,309521907597321788165472599,386718883310033793459107046207852026451154513482388299113204433305,20771505051339579931934955896979871,29856974733472189069180194777514400,134469569977220532463045815274796621343597138559398,1734303169459226092256070010385254262526698602135996909455824387734166602061890036,231611788668639946269101096392408612377725732057868967836252066157964685656575]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 25723238122503304747500733583047909113230131004420053327077200452731957004508984945436805864606161820230815161783790656149249866052180910304390749734606225144645259787016839580031214802401977029820675208944897970793387010455858019707015395073505493000006794464510010128183330356884339528797119713252687144375296730305505601723391810416343536613907293529811467928018293284087430462868620629312276991869026381608575123921122518474363445614961032003991705359186668510252447896519712799782833415292431855545603374459356382632912084529602490355674144479224103658290233804891134057903844763961959704268558810675754461167584241496882963605002894050743671030028401483973369827636704805302807166641406477356518440588695404874927028013628424719699872831316792135187940721387958776525790138958799026719206497023152699372683526702617480874840271057462166861647444377289646495484702672045734501008734027369895641260104442497752582845314291801999882125894186345819160206042635365598572531314691511369093817068077830533416439538926912796112784884249072802963789497384408765748413418325140648902817864602809914036017737418521374892315647031018095484357878920047272518358928549006538895922328535563499733685726771179182441187164194101986462761750655388478030562003038103908507861501148670826099884851535036264983715033732247280406802462784732110933154864962354088289167547613854385592489461156418237564297121763345822878197933966590166075562607016738432619405779612908336862524039999538825837151942491999200266874341493037118610402492423573031873244482040554286632452770593141042337141912126959178944445351187488037372425373039326272785675437262218752539858450917114762148496450273823072624483681468334791072185644103733811980719983369008615115679258234638761307682410393332271261412917608698040268612367178722227833086610196933507045567503370116340981486209409904854046115304089926155798096065092102595611317220511509490847162788219074945532723421298492132910826999379486511410870521879960047545540315054177190316937654121119648106868339132619380049163889719619835649116031225624591560442885715223240163423838901277900361036706060978665393707678882851330985931281676856358623323594830023006493995231452678202861986569307644731228691636599150484496308425928003602344554084469147102035187468805879826021131461722691464550546094514778905254818409037847797724843617567270339370076625906920857356706904608725736452890395717266881468041685739031990561060460995355042030858491846839528989091182144603957731017691044504575484996105413275399719019107545251948459345001574757227209233708215753220085320983284455391722582576115567398731729205460134448617472962126976996144296516761581718459894281249122895702446659038607954433554770152590068011938698007155429489103974951978010273132662062253872599627371685840674594867513745012186484404093554658416560217)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1279545450722970522794575584202046189519433,1677034467512700373543152785162905922912844,27586226269962689858565979925824137,236611995357477056886263443175060718331,236621487644028318372981568469512667902,29075095441968912057087,162184964378315542895138662998074639104,5689177227842784199685588382411881165428699847652677665593,210643868849733359025549338403295691209528910155913717283056698257,227305210901653616742777747,5709671410667501645775767665948793918762566550,25731436023134095432406146413445376885001510207882512842279007008896500659,90258074347936747348699676014863022778758171870162,2297761800542049828148806173652,309521317193286483294438358,28558900489821163023976310447588311,3451278014120676079113121056426590934773326114328492171294185601516516,7771616840095702198439913190733928473816671022129180511714104467369912195534557725695]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3990674268127963171312405306270860062157002039745262931443621547357053879053130555696706460332464363052870084095326423064902119259823430202147247754554286981786561450244668121037655976566529694642562065312072320106204195080271339761743654997789195599651946048939843746257021354163250111221521661275382762332989515307776450179405984028145671586353174584831963958277867098517379088119401583626354829678220312363766229118687034909269081539870318183747732700242958925777642508154027189407655486897971983054867784847253054238009732913461688695208362954595446488506618715309543140207139421090882102415492069552966207905973484185069780184863483206693673461160783894954397677809935930966041740012016572436506355074906444182528052840216728935600458084578250606914120370909778411574330772294905594402018592695434510505905060992699760020771767765050539627790873010352928243031121600045241985801815073623736175846324427129957530314963223183195847682151347290710067494719764726151606213363145214085476424652522708573985315724410136609114909081172117611676881243061326401762529408712664308167154952466844119500039401503060811024535347552444655362460361461430755966344132172876220398403271192759722409388328531113661376045825832885593193540827023963843727938791535497112266791362518141357893513556504222770486301094605589871264865848682089597439111962872663302800179673965080339882324143228632511332550523274956924393050600921470098554435862017624392587844047931868040075730457014688907049168903019575481240617492282540723454525431393500933862021417670402976006303320862302587470431118426357879045643667041908725061659554056674763748035478018837659529653055652639610147556430772358394901423519634069419878312287203455567326427240546074825202374972644926955320576366525044870695617597365425203362440876525528274349257649179780154153042699454007879746499357650655556413212024181077482041225239909030129672913188375298642130825348059070853189179365213406511909407273466327650516804845383621521907001127091761502050967917036395852375697975948597114975019606670304457064819418617872815573201502623608744472022345340595944063072859254094059406420604823140522229688399025136921637800166879861178230018601168405293366341614921703545604169725447582406587571067718874584266934467770897810525835757363182650971055655763944495588412003652839763260890521506726781874515351532544661072992183697334281625018603543692465221500247230282831668037879918787839094959856986054389679439778455284216432536280261775381772664436671277279597698247255662866952713725004896359913731178730672216230871709783760792936208247191000843613914876526947191733359704274152826682286573415221653827061305139219262840859770260922464582788210202507919017734209967514903841451819025469834462939207052337974370754298498491979287678620354646220565701686967395241461404070356525)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [8251972704830270848738650541472343243308713019,5689174235052806355339772103938527711880669031341453263935,421298182894708402114291888978387494754413793352930709136191439961,421299389471537191758207921534716280451048585208277080189729948793,1366696284591364784653412115331547983824020,34643504541972847946087474830394546,210648689663866135996375964289572714697336476764895065661562602770,275159607076763946997125635692680594710,30587141450186330066371035576190231,1725587990192200679097742494819103891308216024206917695497194594288920,2198774960039219646396269217050,85080896432399607344208680686349731100,422920384496345974424642530801563271002711925634620650826368468277,4305823912199505206,1725643938753735313318564829275278346054749237534757817623262049781176,20771663541514236550072381660644794,170161467454786049934808116672653575617,27608711027809999770409929929627438723035789627953609247200560430549747178,92969103779924364401674883523698099249936154651931271615176249853997504824264487340791418522073351673,7700008965906250263631557216972648761634262342142960125439]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 307905787345990035490764656044862160395670118803555323123372603687725539806068745189479217591863180174139102285316711269587834467700402934727743777980400877628499324197254841905876741986605077073552622212285768638985444668435061803018564183903095380143556372657410442446303970786763932416092750310800433241811975581580095016748838400683869653690601458387925806843894241639509841831663642068987826873229961700036344734491474047831151164677149250875697491451459691683324404087274251512661976072580481099229996296275498804579109301713248066917134805029887174318265576234646083775500133710593588159888147727709178230499134527893710717640825495049999106435182937215590119747955340118592299120386255100859401145773878989093017900978694984847131686781020185984337996209741173261990755653836470866595606046548089512990982042239075318487239769588631403109262727914075695198217805377275949405627758045906556645248503510331504762634548199788564310271722195726535453352652789920032471947324940266715592676165833649042216193447002312724733088564094186206075901015117714158581386033892117945030855300720828517427233586261310587352295731197831232395672350897380914475992985998431521446944160845105329971693317340040761401418129119927608428252257509609216118391161860250622378211963350103246158061890190403814720600113656510564383714475980025923949931222062836098418240842145775523467208882329999076595472490886527971516973406154107496037240405797170611516582644293476347927600909078969319572914679022143932664101398920850467949184382934585362709053415021065629714810275960328793714536886118743251077299984963518619973428217508813779380234210473874953073134286533807779621738785313573191877825806389365854999034050190380321768481467461707235308078595823772341064183833145298237385803452206368749088040478925895471730183519344345048138411738930356854296267344488607343508299295101138829718536818542409411072354711885737812464402148592845273184864496432966341408278219974412454215880129507636150548964336062958818531925090732928101475732822937492563651099582989368455463446997980571665393952738112305795244277352915271869488130922315007906053699293642744723727006707182369464340286124933581344268340966340119086729828375766318162717694168201344368040505553431628937075125924153610922909873575371184012560900855976845917037461125142500106580314771472132564947477610121808331062387379328398601066425761262678370753893844940187342873435203716027762236824015873343201004005010076397580444008155419545671936278488896119201731896494039988935266413990821709511997612277051437663544759997331273513048752553466208609706483179837890608290312362791261423537910323673110478487915367451124258473462393652196562878916903242276286147288752638514446560620438695081770315699854360199016007268901348687837886974573109715970117668753)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [210643065209008871960173644387097642981959963892445992357691049518,20771663597138697861373962836723250,20771663597139435731136911218787894,3387150241825214643048379270711,170159196122080137613480484889288033850,3763492480676610742041685411387,106350248156693229353967225722731284032,1862147413749195516107245573081217633109572,178940502614059584221759107,562759980084556590592736363305061046272389307714586349,3496097431895766654288593307377,318448676297449982866868634627646839657769451485253382799733223019753937356551,263306442436188988335610520093500272019386546668163404081553393533,1725643945181659192712096169366161867297045915308731763587962338985893,28272047042170755574913096949864866330219024355157356750040604060819048383,421116034890255014147140574105832256709936113683947322244258322120648321854112741972386717074963802015743]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 21863928814590456622101110569716534104505474989373065678526706668913435232712152301166118717502652757104268370777038659088082928298373908665043053618873576355467026264515086404365282223923826658610395562111221667136520069779501167640552907257957921047001500448579808393664518761815474937662467351144562351580939349333246203828525153472555798691715852761825211033510170139075440927500280654585848881453997460161106404236893330995978285647654925717177421795303922612331491243784052991433937148814047334232796951840497225718143407831532632346817545511050445679105890107505143206745392031089763432001207248877967472999945441896640094614381661764042282648898561892563543876202682049981518318465187026433447759836882800921365502146037981647580516228542752456149254065227139578874360510793790966957465388199559870841424044691221528100033200384162896591753260734352641230459512596260883750780485883263829108332343409118516450637138956506559928529937634046431639552797543867796444790341010174673958542922582752820761095466504071950298861645398356721843985806895515553848442383820539372625889224682905822722560249757370332158362418587872419857842921877887017678661383529333664694674361984114454838733189911619147421005103613455919206024643937503518135689141213735039570329124377387418415421879229288133420025829892717766745840360325070948664909229685646469693301472135350190409414487563133064856079721286243014858669999289871539372165326577972682492592035158374960975489562068836148373619058296637030605929435648275277624296413361082629526028648712767299268428421978058851059751428160289464307015676163712171249719968391224842704091010639560026627508518611580649586940205917352948053470409027678583357301298387749632330581629816619647823617476597072453364787528231384839568725319274249205304455605437180656734834704925874723314785550128968312712034460142903435100171663737408344405476524191687525731461752760397682346664285866102384841189271395934049801532375235655538407205918515195732349534835460503569342552984032539255154593342514782794622674948265418068827207855235705715306702621527141748731562933938871795049194690322374305849984377456967418135334380205066440708441633631124390700565764181087045495663901867412762428391492658605738659174982351911371843958361213743387249507362626537511023074132346597568980421967950860120255557469993776258975291305309719056971227477560531113418701959663932048732073714875681903117676004989315809572224714663964833697949498595730275588010152925868920478507395478069578035558272237025661762541832043009885024525912608879556776562325110068463410108342840703341053508408570271745759247315912052997915664991710440667660398841857195187948208178150715403197727871208592076350282364520190767231571661517553711699078244409452974888029684073571976187257701)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [25713264796021590815450884324191222148808166790625945775949874,28558900526089675536221329599481918,93546988843340275389030909641097106570318193412164,5709682299703567664070817273000123159995271238,2535598632220308038011507198134,210650095857254505882138172175071275386638418382013755379981666671,10061125052635147214813601842743667,1725645590485177556028194301980455040810723013248797395259854638467494,766328160159933071083741560898122004142491088207202733,6277760288030171718326652065913458849474909028370297145781,696978715322273232442685178436080498788791,7771616839188425974538617542771958033041037055803770512985956207013053168948099566052,127329623710134183858945101289029316281381762166323734131357004464653422639151960096819711]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 14652968735322983366717838140142183115698302667529531688368965501462644829830285799367503635135151803143275950974896583280353366761141124923202397886609611690308212007210543424983332115725121035842866492503001524746951503594033725708886828017833529363860333549748335259431827793497141960110025979018028133014903051156333721692791844146640793464877494269234681243212613980264218346280695863282443563441427301512252776842342485423944536068138118058647307445914135263158761344156835316872990402519772374449900839774048253721744604011298577685594677110895642724214491105411624439910899164520642161031224644440146340578610842882187065220843202875984744695090512479804159577304285448765771262940739184020812617699738391278591353875661707469419149899253668257670952301535520975087713135809895128994853609787336128680012617982866127292124339478305894728766128763340660467811257568606506624596908265121995197175127226988486292698142302112054154103829794342673576787125331855211800170823930844618176038890494239333097449332352582821453581592681896965658826749910833044065548180704450384038359584094572811692991573188243485723324141715408413789703219763119885652865344096142039121622207138223274346481853243845620672867443549395878578128333104742613678034762312850500678540853733058674285702317841242056840195410284712436947983905881964278242665226790540709151957997014208360208394632217306753879796090945787798633431153166078111066423060188961779450097607922723961709487136783150304771574806301202986092606047449091584745792446253482176440204521229257602059269858641811635815154344927026177967650209898393691460408248452524078134039282406656857345987569809843620868134086908545616008238003722547367697435592728035966480176833315473982754684671332385598873586230160130100951570716950903928779132298001369243994911205773865525323699857537993389722378375944614441333217368546793063146598449048875038207465849303663338336484720484207473173805233211112154320992055164045824743005708389227710446873399055767312205595603364407888243598373545743637648783639936740734318352531321896009900594827282407646609206544501791129326991736124988851715076462752883113859686127029684595331883709898076470246143130093975643346276588618974770175278939589267219990094730752734229269614662173383177278530157503537200034125579228977508260655117815888722754803392670857525333550581388668744090394450973509143966890933446176091646118279312332053082140895383385535072441367932041999974718006930098879837482491959919160449361225722928515086557611794730929109731388342687147022899681869304273422936518337614404671468046607389828181686708063644404180073153122463245376897348553644285149819597522547167585926455733421012066153880336186444300567973625680896382368238583034763811049807869286732234658141113925)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3387157494051966757516339890728,17850105091843567815125831564970718,144231542195280534396027303168565627647,210650095562952505042629151362281219032054203167886940483348777786,93545918293216596827508197420268712624887538699068,680631866995914133150873128832839021382473,231608033727660340671626850416709205881682784048034654936123976152358985452373,309519841237596600508762966,1725645589882575789431072948641324903448184405637233193202293282360212,265987294922151439010515871,696981374102783361977486432549151962483616,146232036858951003053596653810914741156,30830530399284500837764638854007721,2911884890148690310688958414670171055734189549832335537711533454183405,36454765969963087645680,127329563090690393773485022243586803582714591432443796876436168521276673953413334191852534,162184964378315543928678748691175361528,388386284457894010712115617416372032792347103652850954927004503039]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 679879082670807750860621103805226544914084305458659565326266962818161979980189496326565877918860363453699286452628833716124204671236003531630314418662506963881072837965787701481531765610049486605255658426979144266229831116753751355545980985254193119358130104532274978036279785166569157660526047615626553805770346062199745198264749043981291512036117383923733763876873470840629368783252157500739104986004556408256978204320484851892957162804221897895046464799595671440553129372413926161978266208175844436783097689645163651399383298175087448532942720534366983786715958121284133569396422510320159866004878928028073876577261752344284005719260762008298830207792134013725077189971723660786685920916649536749389963996610031742520384770328952819799655474264800587021132123077746007142855629584458023974019274406860669798412392902857137975526649211997517077871895726716871186789770072815963205382357968718408835297475661964943057956628545064115029115101455216041344490698382728003483877695742796384812095290667759036547888857983089226468607460930594190407354595256746821216186504762065747782767146550873523438316871458904102780585042271093701629327540053121003057542576195200396689727399569529743875855470564678861758045323273914464769051668953677806832002512163524136439608899481483815646099939245186748484738244876896760864076271734257352338539930511652144300470036840369195409027033865088741704353825207484029483030833589552970163950210349212221360325403230814765924161391417245592847937568940269281176732883033870494493713901203094877887442278312099144127393617843523618299753365621598954025079418755449434294883555343712484068711130811328719358381498649112396109786952712685277532475303608634466570821420058051291983541888994583838675274292871664833671314366119366948009359360031438705780695344693783914564348195314730278886340166646729870733387235099783075383744566027845909185506641080546083556461111523273525936074418004124942997422125928709205985766667777231515040044589838073617145221624059583861366894257395145942618248468688955367501007472268959518208911345051558328941165464332047518632058541887507449013070364955776169777165755800967263135659262460901729953262476953529056217335818813474125243938668299306974472775196904019507791765541743396607363995292270622101052115074796517488584779636843929376786079845592890160837226972371092213059758082126115629219356037418433269967043889489115235850114624404944475142522667310264295428566505633919416780728415306055438656308969785791771380654607717780646429024271305370798983342972731762798495637083597039607499142234297490037766811415821509457094242016496839203474218586514890059819039288118280179691245351768021523656501978495259311528749797183549724041863453250059293063730202346586769449757144191930921854284499487762997185962077514462250481466167314078427033806148)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [170160332115212391907878313500628929627,28964152526570973050110250131803228,2476148492572930182280358284456,2179035620733156281831045221570,4060590835221856577763650653390,252563705050749298268992849781542276347,25475964284228668315058910382181681,24989077542822864854470064651554099,29074608980639240211778,25714122993524475713211564998526426321950993284534368593169858,210649493230967980106930622205553095016257525617991260877730794993,1393962748367875472442148667154574142262774,866419994676727,22828894172512889917048042221493452621522764089308099380895321259874688230769570893311]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 799561476797424226461683597936409109224771791364379350344053777538442479221553289397909893415536107859512663783212954056486032651368645736899630856850935272713447468753468812369282152662360274185151713719939419893573199231495465603496806627305468749505857990475906600087595166028517845884890421870053312999051802078256570456027154125431129049095537980453098769844557682107011818414504318994567294378984312959696821961363329053901652463995772044135175343403745384321538340030467414635501006366618257771952132602539507324772964135998050657726826229348918898070000873490985800695751863913738843422662470174419384025338263126662942226547852629838926325686496349215993277420464613559530287671685621272206168649952440056041290733565563062141938176647737250533706907589918927161615264777665586165997099762411958041487773616094928004529413933937572601611829396763978623702029315472684573402090876756662523194210641969034206953173542717479810630865307589687596433553302181163919054364559420894204377414507501298540920845671679114967539711494276205744259923111804980317535243780183468544588493561030027625226345174063706725998667825376927911224641576484643562550940978036769788985622866266164820451543151158267418995562317423061518082442648158567304800508024871516898718645468883012925338374050113028310189009763795095988209616157030965988236876621536013463091764283428433014464182492820340417657435828724277007389454854576170910773362248476579071355579683097129848422376108024921115289722153723759143740445590503998881709353873715286495903343766021429460452242930468273479788863928447600298707837557321786453365000847648579796711610586938244996963182485993619928545791650037917062376203082315141406145171738841314421745980564238308544264898314509678625676225220345482495535505519898013353160712390385011622387128698569161843795990860418841548849929116992599896965633735670385174867901259901615380591664306936674857781118436867403317276341443724245271351179948348187414135255744713636241627603832822046373769635230267934650135636478288102448672773340713023584872303679009088225012909134328508703801215399482972122410738782330903944864224028571629013878492345948281358540671074309867798634113727438247734523376813300862491559966284125626605771388307478457113944169206003094361354128048941604179870957876686462602367519508787184737016422180183709846317448532941558612211888615522039068522465267594098594194414543172329661010207066391899205935102316242797026065635041918980199461555117574989655356138496525260012217982668897013823641984299052688661207214211009881366701956269124599023809428981398806901982808074650179705899294351615182007291194903111152622406957179292111979484422624282247920419419672636274816846183125880464285365435575935706544075616654420425425706805792992747713575386990384418998606534803394007056892084434184621510820945336885128484)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1002340077676399148151757280367881810009336459990045200052703077989196873393109968802139754002,25714049433738514150546363797869123107110179585056503780265606,309521317301526822622416551,390022346267971227547361694280516707261154214608796158883415904005,312683632073874543566078142700321233526965628924017905306031279954,79291638120817755065834043360287882895715547533147,393313355382613639631671632645631408271119686340063318610113122203,309380569869480399945711734169289594514743007807480903196226277301,421293361394080479831035663316598868286227707436955870281477967806,573441919901468341226118799515566292602468733194273345211259213191771912131764593029522583320464236007381,172804271105890443565645050155888006154179015349313693389870823137213231321087]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 13543259263021974804152982073599948154966127738037180045589097194097647090060596007937608195556832211929941514521266388381854410416387284300032971115180692473288321995584934160135067375923056568903788888294268331727544975644977109989274014803922801050394102840491817856317163247376640205317220294118967623406555665110329309702035849214551572958285139477353483602222743168777329132160991651342355934387350387652274928267927526158656642983971745101108430458283938050472239434841268474670386703273852263893356600037447903276887172300123156651579012852668278982819893988370415637542894960262210886811237956657553181011831012585234175070461341186891667703219138692322321415283202075640005062721253466663267267175172728870500211765322392600326204163019588359306260727623727723675540057782500440731045624601089561711373437842888811989256769556282253153468369607501308646504555933256604636774853673998840706761653688015197854831204506699955095421884878136030304164392472084794111573989195180439334989667537890364631214316233149063707171429605807848249747993759021785233518525609718026309717584412419887297169398566100421624346869745512220616403974842570486170794789129507764941381389315984785060356384624427179061173793856255300200486381883746091169142133524263643100265123918491397990348148901672862914799980904714693172393324295029881144732160168810575761590944640537678037454411299607393507410727608514663128755166725214013155273250871969013716733977504121899755546036497030837227150042699796343996037072183632382178609626664116143457353809774535291104497314082821292329422781433781883852574085463648785541774535823036938200990005064430386010575060784328893363756443313518685722893330653157928800312311816495107254646874102676478618357995919290623444720879643575161328334277965443179837762841222720103917549033217652396233145727693559284009884412745177844272751498134515086360254338459742499637322092245217828212072867823176537785846534616106527306850918060937847092723893419722773692551423839101689037990352949137579396919307225289409346828567004574840339993967976212969926388595573912538857134663687316654503269315992816151664440374785721232273512490154734930730454302949034796256783250965985937100080442225914131802818000721793404937731195445171603488409456383932151346229516091379087639809542379525491154909770691285336046699641105924004508210426623934420116991473605948363919946288269287644555427982993091808237361722019288588859428736054257141492764874201750515626431084368007072251795936420216990105292646550425853810295293705111275754719830314764755378932849110246202680616931129222085346319618433359367900579911843712156687143997957547472279006992318330220778263932750978574954357744232841480211390822566070404466523313193044532283039078172224)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771544757308350255089959535923222,34388009956583444467959,5395033893104598703617467942593711546035294537277879636247,5174360963117194666684139170815886702287147289,20771623995141681014752196869378330,9946818448224076266951494919852163209087472006,25713289315950244669672618057743656553755104690451900713587199]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 303587887079205539709570553143070328102823507380184775302317082515786081994674551113335345102507064280783845802336088082251902719848014497506509017967400284489738201825755442504084666471630161904315061699614576266242796952417415153752800498963315835867081126062559831122974152478417785888768493697113583656422718707515247253012229761545186915666670694148308058327303757310454208825895296973463255187004467133741579032902152918319203057794546666672104266056683838265790457888056191970347581105189732328616736733101625221465925230522648009114752090452693411631287742011754147549182022508184828891665725622608489119771935639948152367754889131715982147658579328682600817783031490346888237954161073406110735337212909613498202340189804185548135270261481579241466463781699683536336893511097103385038779024766544555282014871655096336224071210060640975932676979189435845112518789107912592435867832195775338456541680719771208805650503797237805361155071803818083801234690366325390675910671369777296039617572333451565743862738744714290770889860138099176766859135192885982500280564449695112342505452884966192757188895801704367517545906983065599799796355919687268388978787770533569807870975995601634420126808657305631474497921881027176370887110073928095855626185482628714298305516031596894028670764521489442084105159726177929287618344487523042034289046306315261658708038076814193219547590641963503011175134912837062025019999658971538355553646058066892616286591410467834127841339673937695201248290317650950258592422761511119171978503214886999146101456288853003880265335351076700444093121089878412051264777963009957637536903716984817567902796991008822267321421104551349955558558065292080167760556938970320011631469887186392283986037205208343234373717594084846883194229774743109549130735083780832998659602747749653552046174350744236683144661779943357569432727568112730201766937028983593608735366004944035201551743386967225772117707437703195372364722272198841533293172966738064793804618111882031778334838998010210589618028813311483715190716043957507205962193522280498713598089559669891218599483654672588713068263264025658872601974817215762481149892871963595465413897182463444713577542629538795280715833513941415320970375944910744551045562019411574552436044764276092645104166043527774432061181504765607764521218309807110262163515055491895586813650966948195848083398223062407451632368376163612690244396278924016811945204080702552146397779280559062581889281673583158769140702749671082121451498971905582425578815866789772718163412999303916488597266984016256722932124850338024029997256899565179038319800900840680490602860018156341496621418346045854497148488046170243275595071362170722586621934631699566074892575187869845938683709229652759464459107438366986403525574634851122435953325589323255311909183632460113207070477198829779208053046996025117617765705)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3138805309285158761905254620259086542683283835638165983744,85080734133479679407415410038395654674,5709671416650001142848737750096235078928355860,3451278010908712554009607015840528161818478425776738669916258946175516,28558900489821162807697973338231348,19482031696802539786826,550787356797947081073721411858653736838884940675732043,17526081796417994928203347501470383,1053669611143396757917007701444640738124002889399325365,5296687736504520183108395923787830199966311499716142486250,32141899807222149446495024984208226095701700505450138944590611,5394947063826139743259161181567091753800799887677807055685,5709671412660775642841675329738924394325791558,253901430926938898808394568,2535523668783436422144662131529,170160088815503791401106830765908251470,25713387416616947559335377227321419935363489659543169400230797,46773628245196810254692401023944452720708388115343,1393953442635812761000262585382408806781841,4100244811620358978593323832244,25713951389941762972703698981433143936157799476816882205905872,7181536932641046921678070412270321456357725137,25714049469656378389590633915642881555945551076120701956445172,5122653173201867000424539696477879243434997635471140081911437009015797,9813509487316266113042057908172731292008764407,121360044800750426290381139208740321729774912704958978052403863335072483098150323962172415]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 60997421789739091869850633356798029875031901119727396892756997049122009756836676868431061266505413672631462335962031781125811465825020296152469199971062970048207361495922516809117237682368441613452164227622723718585700431474515910391798322892223053258840036000853837042222756750274883363131096801501724382113677911222170464014918740199172983709930483166990646497352551153741824899133152499640429479046700207630855887472109843748840159489195430946756574924369224018031855100744283474239183808888246694364591015856807158067928819701368905213516420872213262834993873605054051501153517241900858049567543973946086613079796106257478896358735710104777519334915168593726625592809885957998431935955084725827979046298463952107171657000639379665100642923472036720768818762074634352897349546070270333697048032010271659589550253492804337683539318469925770537354586989574477286641798425585160413686485504599984512793976165147346187396410665924722813105110629669496428137493883855952583562542448164514754667011476589670074765874657545475446355898839015688458193057726424610155359173662011538867902727037658905683010436323925848823118849066260497320189935965838246767607904476868596232838312499600613181407054865214974098879522210166134884670700388762089432578593498369813080336208966182975041525234676825599004216091282101955841961344588556982291677811223350215082318493778492304777346440604513942116094163237734192126617756920232070635954368629254215020345295874825448336116264518222271932999117105228024243483353816281604911370319122935573560241215334542909024368844501586553767458581268432420535635065587862378086602249839809343610254547292239114131876608711446470396188411813064723645963360068929676403934431773125040327063144148570198545231244254612576232873231034012825629818871769426903149971574946924643560656766105598473604686765099283244053267420901023228885692397006841775367696016893135075229485927866680460849564173289818192626397210255405616949799809491343339753953912106933069845903271660927637216049223087171314319655826889470887026382860580779867142732540617519881217447586216630689861196231177158131187581841895036382245612279052162323826645190540917652690701175429477529220988847447832533459481499903572313975017366672443178482636861715420086778304723149168576190405406427561266532740889359567985483833965296528237087234203030953388814093200066491898571139084825440092480446110862131761169091298928383237036374057228964173654085755057816746510167874702380174299103248654637786148419267858596493518602231537259774311399913259006025647102193897805367600784497353366863361722591642348739643058037238057507083416264451517752211374398595329933277316284973464185791087263580051458901305487561163966653593329661952586311813636049549205617048114404258936280788048296035223480299610346968358106021989913620575029777891951902915914848177609425310214571771109577)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2254111490804156874202529509173364601476127,383147272008288621948597956361661379949093449613366481,696981374102832879576696538417925685957847,10385851615283154761030480879703288,2535569614457565370476894115109,46773717464514480085734663698425381218877042087219,658570182937877378986816580942228696264553105737733432,14578213926720745317255807395266794501566119589510493156846874234536252894,263308853848701179965322437420490890343820868518270045064673121774,80391868034418165309226854232020382379203283670517,455783925712684010339980790,78930366397092579546098076381241428633670866458111]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 753865137748632699389701504479629830250645290144251270394317904116745667441140377016642871980633749618676623660556761259796401598692030311603614963545250166186160193454899696127213608113761897917664834134833559990300643852306952206395108230091838051258703360252964678281570551340449861519250075277712327742725045773151129062013108732492741759370250104561484111780129399876185346114585880581662911063220287751293975537830324698885986182407025020545423176755149647894040869568967209835608834058277563928303422935045220335711200982898863283273485433206864293396406363053418674235270861031517364958545510031399202664422630283249517919824599394948746853010773262083270693915875701499817884534770788575311182627866355062907955454572891010156916944822877015724334820032660846349205598317732118655669683728363802976089352068487501197922167139046187511377959088407494553426337809392774467804238545851504092202103651878161019101233976252978725415160341471706597180431701098526496704529653088274225202881180621585547754257541836633988688687289503369686252594447500679818509392020179087054842355420071573843116051071331531081445878549269847697855720487114258226523157844276440309305617024693469227098114399180599642643732211779220961023350249175624511442330513302724120133556128569980364496978267129060653542126216173730397231672775047393521797067985790114297311014451934782451361625854843746846894680362588976166145440164660945826094895520628954828329094368548693029982298388713436583360374172525473489230309929758453006002015074285515617640312160567845222765238992404305506207271277114902579442090073861541626368371029070420352315773729799091867509025871843252127167616161610515025646989192003424951949592981860297760736072304001059782476267159836191565773736745726465056168735555933147074082469706443450929838002334558572192208528357245154789533432518303353841575976603908314000236575360610956485750732378996284255766927562652348743308270233730276273333518987856910265427267775286730354532807970184399672789620075984038584245165173959980223464898683305157124832942434567803517817787340144963530948844084441971816381755557712977731991304537105368649291652318198034229762569687924390022819556053483669832322375688705142149458905037208663529878737799491553440437130746271907627931158428165548652162959033500470320076630032734768073305456740703906322457537654884979873816469461014886763089985846076910011782395967907160655890170883751013054314436864141945750556338238735416377694622252669444335296419302601183701005848600711035905429553734022227792963476327219586633545508135346761485840403543921717973968115250321301481649794096770187558234705002140959229018304516225758932982980719288849915269515911943110024009202378827629335740055569245550451674882218213373659307749650492738797546116870641110849)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3138913074571093255385612081385767333475617066963538728456,625323873681868530325261193398435900365403747915530157770704082548,25475914766627096899847914417215179,210649694711158871833812237395136437916273458924852781057841747802,3138913072012350341906240149308625179263143311242900723547,5149659193996671700787746692522007792653471155100113520127912719079288,25714074025502896482856637767293602869326371649528718965528464,2534445636808704060976560270908630895059084607981937627629221948348310,2060145019929353439854069307288,193445989334196404470044571,1393934830117289168279579051821067371829159,25714074034482362542617705296737042481535214522294768509573119]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1179884769077184450718729667273145221033547931975628525421166516417600412058401437979329890159065882175770354491001326680847596928651535741329234837174734093000884708508580053547235104882055684385418707485324885424389348121409678045172965911759102928201864246789422532184463324819061723005222219609994773217957951002080739363311407557290536564709921460836254354146854552052944598825778303164396180941722673865622814300518068429855863111004316658574217872916121352314367831972025284781693322397215676909399239210094901956131835392455121458031975912317722851678036965489842400673483638863889665345828051444348490007389712035687334535386924715329801664298274997377245196369317995226486243651929431287349404921363501083259480925928385917256590104926950729171047014556652040140543276873334916954354343478631209114003041214588800891602857794796303434211380528948840183424198734040300996325383369290351245963728906278802861553233961384883554125402169081192860969674633725951982199598618235329742374135279763859103512502041505364583742125744572964432490016051699107598510508795337960060866505944659882153470091159246866839995048915080325378966620483229379201001703882639514964268095718136716589926134386776077633250046723860913055846930198629340514891165331586742348456687844311813516494237014135485062796115458911670192063214978056765695071550459264436189771455232363314743719012785740236215895274771227607403505771390724349409033505281450326017847206638106676999650410256241465373704865698637252732374461890827433345613872287663896867673586749990353890160671874227946024838016265895490687868586328728601358003757762083510404397061230630721724268716544582304238991926838182115542071389960940237710810830787590424877358253386983957276928478842846705901205920632296845613117267482958025645534949000174876523005245518789167433853732793716545641403226212969416909253267818149413290770290782569690574486855900995975525574101930512891434723130120020079456328016601673586216379162824203909472396213514959401655515514013572191913086168192255698603769133553460014890482343888672996989715650811859571896822924328180807847227279958093290617867466329162898114050241356131500783414650554554457906541152753597937002333726037835416273258206909140532114915342420881937731523946031956290509091058017955472222371834238618432409365694152940813439600832856562494701893005326321794078828243807272807322959529990285707383731928288776301892059177397970955848630575528032598631246211436634131889569659237850304924037171571319248534013242538820283366603793952572278453281844793652582893421793236346438856796984382062447537063717156163489848486819828246685624145914110770019755138311405358417136221307505053121786541311116928019174506859965434209241019976104449640302063248892417291544384966201512541918687124252411342236)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3138913072013286984094943729544186590475940595673608935621,3138925035499288909472314190649042259099436567495981848813,285335421148453955318241519,1132582019070772789593884838958237592606961,83968790560857883665128205353010952274606923972343530946844925,114737691882038942499511123993601401563862595950900,383167734547792601836480748780250802410310831054444855,1053644765793973547315362121225319403101574807970929013,344683153068706837020228805051737219431837695074338957017063129206074422778303,3783443383625230885503444670913,3451278010907339438004991179423439082882151748748216279662782438627782,25476241667431425252390277324102088,277816521605200270749173371189756320201,7670220970943010739614827721474060946825057933704506305929008246900932522832293572948836094115806700850567646,42075620622174305374691445033081301998090754615325056407919071625214351849,52913619058760633828012256638644344383128335146345410486030326219614609141535556520552351649817680875226153900543]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 809312807587615344204699307122949720532578152107245168629036975203952716448927066956655062341118789792641648585066087486976836961936939991883398809306478559297496792895325778695812734033023203528400503564457771389938898131782203890509801255097110510917544445039285201691996502855309585703894587886313304227255253206043477550887963470836955718258115258713752100147410089787950227540755191819330020222802777146385173909078184404714684145772657824055380633716233703564332175589721964271273397791788262431526049405863457337294022834761900676523968064058229769233595828404221307102076139322258178257943595710460288332376716849690084625754846513770581995549566194157797066762599805865742296063114932990222754763256370307004729345834179033928861705927735970195262234616314758697081933566857744753554655100801806305595756844067693145138717778348999246887630599821976687144183011919050605844211818289153382245277428647332004355984658037170573150433497949581210946525385707878801463051643775747624161746986856935271865154878093726839207942168460879854583117816187032402939223611460139496068371684794041353286966150728510947308428965158955238566614535486965832844033544259459323303890874233426670839404531873614862242789132091329953697820953298089439378309792686245422584162406967697172944210799061157128443426485467891526080396447236729680884553705179566772540484416225665283400322495212188700793405748657936510930218979577909156975405100665303716627164148643827096527676237585495367049612084631258761267254849822946422168939308545275037057713447821323466030158350089645474016591026073257963547011283317235637567698682181735750770072545296737793048904617112910710062098338192041199105510188284780295830740101431877400397135104617681684994693203457073408299864361532483714439699526692909980381739399259347283780809060004160034994671000558865129367564045540816706221545945232408844940937889275096399691349028768015268426424494358376796593608860048674481591866243813092992251106339540441703871475697034232642420732963619109845420393501076442127817979907067901911723229210211466419302740472755164719085174809426015049704899492259076469182262314933466114514127696222977879179361555096156638365358437756845134030452854011900814451650897250694370305507192785314788968435858037192402230644932446081398376984678673749624366354462745606608473709266413110623595429499724974174414253433042895263314254829704285092464645489860465407365199148847614779868515308572302685978364599070864423101578527908275253800361086358933798774233282572224538287132800007740758342787380523141303132686453297437080739793494373066870258447446899661450964575693978308507261986906632031837517309368785610164068869467155040195744112989352213722754897989783849850021980130337608427092579944280703940827591544841743729341980408018218248135302837239347472636285387910880283307497938)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3783414369405650210799482788441,3367337155829680722554127014562,2535598632220019807639113587395,19960030355466986186761991059462855,2535528504486714880661361875656,5136179220663047332054368695574662616270644930523310510216536524249967,5136225294790652325823549034711774222084784447127548250452710285302767,10616336295851255660829543711008426436040612852,5136080490188740804159465612980963913697700641056097121201886503295995,20771247518707045550486007210073087]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 16088111215234247966681957345447852741375173669807851869094465298195822153492810836097387707351935346919548756173783340465934388105622319861051050033868713909738616209553759410146020854700361298984118984598228308389034275737039453222548909478243324242749759465321218938033850976276439369069162626954180299683577172537031077679031619349984411619299355316065382166982263946933205707774490809280846569133125644953628750754709561194744984121765063014782641553648051527964201239379377951986389951812003935212083051101995501223969646367308379938446118972881676616228930741488405882977020747577481814275254154262907345512514766021026727630163882470960328118109972691352787375031165019638047926141875224639388516074186758859709191534340054873271078897979567758923709236157039221098227408390563258724467844587332480798784216181881088269348054415619796205473652740094141995314963799381678773413970756348756897795519180331044510073751732686454237919814163174446939879798417342896698397839690342371766672759174326090998488048380810071897272348952503293701480789233633883973828943076009111399061735716409267079485233648465334643064316441079712982822093877459000908064235686416128195166403614453433650314969850808532521496902160975849290306006755598637167695987743698422801142147241909346770627316638608840296937261587255186460909381601016935310093989792681673215041373812982720968034906315790865049010651346886127963947034985791827627808783326716559621857240599729744651617268875343493486102969115138302737267837595118072257595130986846560501546208911649932565604646538376627860274949643462428686619471849412477190106221319268481504609718817293688585863572617698147318761795257851119738299544226476652971224018654390560670792857297403042892132583239785445149187894766452487129941910169058066331859986196837317418704956188062169671083342534093914798839805871471370176600570652613113526059864819992247835523252968579018421922986471137735590992626560175110508721912007015058630980496629101990379214620176379734730014233167983250203107941825367525248179717978935688182181698053612327492813610326458548502976639687986382948635339907845806396570026319382464914055467445998782162093939899049277241353006411172628457545174849064958309022797627492404031166236598962861315806593081312342591296556513730650911170660409482511943218130848271233435436701400968959180757366059819789182271383508208245133169508619077448531567077026313617554211690335583781146438730093043278744960430965529408176060950763028597425249587814396547098361923191118980751289748101532824444653756056986297206774592102699986807746465136999887538015118096046452188228755379161729328211326611492304144773508989592217409593722857341242371295314788988819560599354912128881887612758847132034594475991005025939680533119556860381456293)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2535598623364970281461831851258,30992789678530975202189394372976012,3138925035499288909472313866120582661768917749934036802958,1822441188097977417226865106319,83565927869654366254693435583032465133173774312646450940272035,18824235340775347997534425465773482,265995558306801545015483821,295005056259517751550959023,261158970233154638063099313,5174360963117194696409209141979780315047681460,295012141034357510748790198,309521316328595364503641528,3763492480676610742041685417401,34977260815278487690683,345591312190401812982887006099947725663047585062807531551798089764341371297235,196324096752018273597529317329317290572024128123992786521586586533832778243567,2178996933336257329013024513521,210649894891916265737583588805699041857155913588079673663228927479,4129955372563208105190902816248,896369441440620390508477806986721683248625488147093135383778499599778696291896639327316663807]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 51284999833391379102871369029371876067679423149775340200243039716411418525257640410301687841621474145704590851732708124125743199180993566248342633376309447091393221645272320321263713512006223988860362734275354870044987578660188417330577644255038867373257643820319088062962380781742773096287005391139616518530703146075824164489421114212844739445801954784894377409021318116329148286735024640779920199634491350570421053536297290745675912476670821777670429353432626762241767151375992049929087535982593686911022952005213893333338014202660041579661901787539200971681368948331748515008417123138696172911203890980049458087339309150744791988427096375641934991572899674077225245187204723821506511815727052073564706578724431858350761551604847377342703008457351740186252078810069827365970957628811704277306185535023386953339280688288589354207041297122936612817127146623708263509616613571186636873725057376281119058568500910364997960525638051649940141792670350382760888671109723483316828089719941232149457844791329174603522428814805706308640523772019589618853136847636618395920678071909053716852623759417353690890672322258358647646082906758357301475215716388103779420153899510803182401620534285397986097639617693088196484133453005270931026345952097303186226547946540210615218627930426014292057807492502328398838746835298143507820309965592470425631404313610683060074960748518586360630042857540855479085936018037229219788103885626154156575181752985434892873314771028734225743011486251702637391418246901997300366042318956849698274184053425308439508800273488026602075475239698823315190510734925630910167191036716515411322967430562050502956174656419750582013809969835424285989213012851117097463854461122104115984071739117631681515521403677867667618272461994813080516183965143222479928260074642054794025655164800798560103893363374891390778609026059962622389385487937579293465916057884126379365501723704890947454177795139552256648054345321107460771010052261401022101698883866564239645361700416736863347827095247023734410426798518677822339441116305354606348173810826809757746089585107946425777355160585523351912339466180233462013771014540468136448259998090190534543329781254965590456167764972360038073734204677813786435260088203745895033133254776671715042277837652155862292802901029088538255257700003673695747485037090324427271308538849233566887819226367076336156260879850033285900094514990191902769739712422583922067988417391959263905590351941853112286796537999905488520452320003216511616312036587598228497572160225415485192897295033741785196706472688874315256056337467485107192594534554977496980447199565336097556652227828116621171001602215157057131680437116484094937735168028407159914801709045026825250585755653471974920600126632877272314374411974849964376024594822868202841230792901379529322157289468966969378617911617336926571632526328)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [18596551996449538072078,2535603466890064579184571407907,5174322840856977451371709639765039052998991445,383170293290853103796066174689722417140712127477669487,139583219716643022757180121281525983346585256877685,2965804783280751149897267929865136684085305522608088453674667763752670,377182886458134060153290605522074959534712563228499681,51428000662048423869508275923213549414223577615191784708038404,696982703006072400959157512361247574580998,24795396738501280456455,35126762262324090003210,1862084285050087471287615643403,15497504150216197642629692290260748,2282660128310595799843307165452770002195740953251496487150167566979957764779335495,87048562294651247594200907,357111451652632730801841672458676847855544743489764563116504833940,34536232504480978460566,2535567194687464722361937256344,730409567712768916040561104438254665990005277121863591,85080409535697858171204295729114800041,32468539656637070860204,20771663601974991489778396503760813,85080409535697858466352200908467625903,2925364862276179317103517205203895212302894266548836724625540303478721,2925364862276473556247363455864700014932107125912091522536999555096529,658540951299449868091886277734930964181363800974843870,5983524158168349081091899418852219038240949529919904833523,413071063215998856677245122562330101593358897301262317777913929727]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 8411594585947438274058642924296017597633266259729265214795350923864150903371366328733757733270696771892085188058658939359308312973045361305776013833787893907570433097243892871001262240172531400802812038807400990596066023586193169572600031256875669052735286162801704834819672189270866046019536150979628149085932853784259949489295296167846491519461245139902025457568237142472907254516813781920944345159191285651567182792505831287042550538902595961942799434952015826845519400423766545834010259118827283472411232785588331542132382406700101727733799219812613969879249053684479082491398848623229412365234455143306199198772809175214418748020558524392747759483302785201717921731260629357604191244959932747958824679701547362778843496103670288007740228955883902549099061706562813554207409125021282473738647541084543706092720969951683365607399626514458210500878464870978143020188950072639177945460621144213296231616739809280568385784262586932181431182087054270341434182615224205926004613430098764081393348355588584125080343225467122461863739566604301625300304769511816231008638879655035382985636598846419534595227536477531512734579862183841299735638540920677198622438422381459818739994578525767679817658997388455949645820550354861557256665225023004539409647032907432731042674448207859731613739800313022505963219662366988372334445646612605540323238168998573899955577342982180856459850397665791886746841868085537206288088413634531714863111853548977701285783840760564780108374033075589917478207239689192037675042951110017302198170944317509391735239011492346471214191468898356078729128357757600820882310412992032989362604515673497367386548002039798688612998680277853728155153950055403910828076174912738519812246785140479522801012224308008354625349925153391399407298926761067391374777008008736252546186814865065999759985290762454748805016768836072625552804544702445706575604601386836605695575260983344018635427272441283653980505638097640783508250061774887832501556871143724832704876817385726261801689489733706765509568055021904054138343654909018820510298409466338264074581642364859561905440448580731819169720101218948947863028018463495842951183048291327662612689887363297241260467096819942072912261760834003159042766877512115079814261322010149041040910006752521718205294400993500922243712207810548207713730045040246436807510650651515669909067419839717189067257025361138562538259391317377686585364185642010934336107931494715294543917442153351382492857800391705525798118035769238718186550233641622019581695992419431353261605398020860802871755295025804422476142816514956348116751992889642264020065342284493631790567627815059325848933326307762180147828683746163658344920491281304175241236840529972043319821679905426688430610894732018183757210089842266520959638947826288613765890443342098568687700766785934780120875734672379257476)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [11196161130149509547426120221242460339930947588,15254035992299359008612283017781253,1393921536620168840063261458843944339660819,19481311094466365251604,1465890276201089980684429844501,40640852871619103051616832219406006203455648708587413039426705831609524252,357100202914512806706957822877860646797820438855912153913041019006,7700179582706016511412253341943068754445467583043720863889,42185199317173407004378601839772713417727850742338888492843753513712804062,357100202914539745835977149507424497642697118017545045089389568324,1624356272636175504723382133068,357100203037283060562204435256563354848517194193008431656782455251,6277832145683850494371862331554587062983114811917546086875,1043084276704710899258959576106698679466533899216787625639297647103052872826304417940560699903]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 192664107614543897020467898993999477811249161405696713545876081643443061223018527055263667900616320781973390743540836960561743511755213634729221166012292960517406410829384000031888909365649539553030301074198887147613111300903742865650986780917194613565096704070025935424337383908452750207877759722020770061699063344566453113016823733067229492179370993693920936074993510095380051661191897737227534299886765398154482895529509485808314255997378488139267971881762402988581070109140837768131297493550819877739175409358203179158044774593683403345671678577208028676411232261669076489881781306256710300504573188815377647945059173551881810353909290650964961649273970134408685747156424541707823485255522372314519169462647867043456754001665174781679811499549500865647860646333632179145535936150274282407211642444448466457379197743542711847796888128084161794542024719143360215179986455847858493227926132708370285228757907031012516400238174006920799715209197499958784633712331329000787149190034767719977861394798548758988617885352291757743410022160343152835663711065182206797639558576492788684638275771276730009686417312965490060280829588459559402026958720050658789580370227628546585934158186861209417347318694829799055302927528155595711207881182255863523062517364390690345853073151321242322620868917427667807464084222208443124834315415373899758132085951468493873663304519900804111773024855297683448190031220620441201122919473314703300342954967145203668939925206695415180110151639451241056889272500674742897264590476572368298508751775301162723543189111914810105554098438396841312720881065833363353027155565593305850058248035608243428710662596147026075572090240101237117370639630164390915039667131708772477936526909239886871931543886703431775182635222091919120659402553925179397859492138799611997839997978618718287268628713933993445369014358703501860114587333757885496832804548635953720655452619069841731532588034268821352883076129844465857695856247703218251828970765222835880396483723840134606261357894712709619967072642460723937054395792170736245311632025519139483937638604413008107849532401545297275059339814196356211249050100582198927390292779574396822802011127160901430244693496686224083260057248497410391710644260696689085579475446843446043126344547222712396879252794821323411260992634515064104917704513793461214117172402105091880678017291946977104310031132111466883180990746765811748767183434816148816607719962155057632503199713238445597483314724135844559968816708238534870286517088102864751503154256772904858015661114518630684154932398793196143683605042754280818105907069106707661441670427448042621015017482298599735244561173916456413550946964775293764817672188080807078123414156092901997267094719927282373215047493306296093550914468159824317130139409807617748493719989928468)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5983572038788865088123161797606243761160524830465726407310,43591333363587989099970437362695570026464734627086790302294800,10385792179650617452506596967998225,210649895578414404207596680139733366563706316263775100376805991257,1862084279737208899713297310554,210649895578483247511561558417767953460106636692147566451026748345,210649895578414404207596680137074829422684983472957948014461641712,2139382853850444941243904975859,2030448966096610019133438321653,93547256272584989620323974671766487930731791672317,4514136157568999086483348874954609933453183982757926563950839988704630607792169948183524936019716669134758911]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 13107009214881403440376306918783723423285031029730500715340069108269718943089107429925331985716397158054829790388023047568690899257124541496595161016616014701118336453452352901633957744253848854138588796528350019991764021386378382352083048897054239885845603171555267946108717562820476482749664990428468647615432461862953178885269555639601831156857388051928702660995479136555712115301226157375326981610415031903123209458739253687714208320136375552100554198665390344462146310918109334532063106534001024123085811307133069397212614717070754359838314629483450295580622826930133127386918311572323953960483179288273196992611096558260603442899556275462695409615384615353249940586648952563230394067221671846973332465131986525375859239335592658072290575398875251166217679974412686361380254977902522904774746666280358356245975434636466666949948010971027522186056424027802901883741093814959034134877470976354880622586011244282888415250501877470380920038830388246347243472482598075287316928723182448584645064317082340597682204973464044144272884043700046657429225668202709817232037786086000680406915534110899582747657102377678802546908473244122025097202816615923867271352144960540760237585422128445262765941659430365177194238525658636641842629386823432729384908500491158940593648720098303703880377711174537252029522261629669319630661728841525615870911376214055259952434638967766526865736211352577233533681983310582696483445827001395634061724544414382404558116516673168945096731417612017684328257805134970415171051612499012731607657823672503357572810257210118879852395067614040319645595294486125182087445082198898494570588468267778175810771046634076402719876193982300693662047249715329317522994387261489476664354252966006846247660654331682023380245796134504816487562115722421468469456684043210267473694772164426773135547405675588146844120825456253111204155210272038677910452709563266644678908441276471009454734584074015071338185714123045478989272446030412194638437057184669793713492894112572386729795578553604483437938112409137764139439833372927372293469955264203057311462767902797688385196988545804057471239340018232484359386383907481109937283403139415872411470976899091377217397957502988409029512570142706649898329534762771765302621668889758435594414513300515132114394948823417327879745096679449881994377165462124651404683587341671810452700724016965681312816365023741802777101524982316111365083365592919553501225200365807297727433865897089153942777100063997979203632328566735862831268312663391283981097917064416337758384531198044048035021460934622142708102768142332153559710549835941213297711919872821776975067617642151163883894254506401998295441768837437743381609467229156170413020293546807962003409979400475814254483322834354394555618659699162610630755190637)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [25714098581349414576122641618295267263511350521601310134297664,20771505123888708074341511910155329,20771534851374907582130056791614532,3138931042638668626297373859382048810630999862037098980441,2535528504486444453575875585114,30108635492477640696930,25713975906877261473671743538504431803702970416087789245752440,646568329886233642290372947367375849179129173879743806,20284588605422479766244762825155931,25713975811095559329510260257050075545423222608171204048512413,25713975954767747125730770362202776402150132404173386813990376,7009720254127083333302320664855535990832875484928996046654057210771685393248828865815452001602838286689658367]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 261210379231898716266602740732489717321551605166304613213982612652073136451189858048099405820867426727809876870172561845422532297941518064900272032203749300500431633150888475361166536210572233402534243383220974139814754720532725112636546853591301301262967075094622090322554634275173363477564157760272719550646063595184815305952263432978163524369231771117585261865558692071369604788126618907264854732175400183694792357611760257197993433780537038080344447817953973530125286483314611451400788370519421305002332514875680221390960433599622736329189867644612442691128229082214825215570858886480730641070370446980559138916441388443166485233750864551239008925378351312055148175013443279284446441812276227710968689451130565529558086918935881184938416983336938808658252594704966121325419406451931090320598458704055254371656271564948092665377831278838722253218019387267024546586048384908265425958645283700454388348749710952501328243910780790529247721232391234710372666212551602706298360742327037403723584848790616028030003081849845222013443225616372950386902450621569444992302341071626314074008999920239084052485171126553176481268705863805387225720022088869199718395833840654593547936867914851202580378423476229182928555343086601986031475139976751014878323186366980075013085028079476127577066090177050339107394736075007018519240070328612814784237634480158743716964784588449709734531411392952863357509753287131846282676372833995547055629021826599693567778791572864760587453401751998518980967348901192499410568001901735974112596876865712494448407432071199493427054133863370160021322790992685516158564970598598262171063135247023409110055057687995792334851234581310344987168879810637249813313443750243938558861352079846645959730141372593794383945670582987406929791057288875799726950002140325298225847098131013148705253552124851687470433273431675392406292413786745477577040683979576755102058894915684360580933772088181120370898637814017379176699575556847952597770129132689871973037486570605342830959689489719313993830407603500644453713930141021295881103598364926822380615553515430314928362797333170737158399194019697645793293346382420231378444286923139108462115611325326053888601996299239886710161230107005890724033448661808547873078385240061619693659208348426297498889024438110243246292492689487034011616043544929377907479021017324490461251199077202357976364881014562898595812023160505604176502998935760976875698241151640032832393322880677257883335635329463145604077066727486573124657014055478410126388233424551252176042845840803069145521899639738493195988096438496181601415951263742823381932223861719084430105657419622862507050319199023692408413814437801288787753205521676672795012733453386005181072602022250267068262605442641225863601017505349935849)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [3138913062877875894715607941534433049978420728534644745756,3138802316129805508216078139112549140916323280590268196412,34536322565478410053217,1339498958115557432478834268451795490367087,46773717312048705250148520818883957131351186794242,3138742452291900391002914458514739696540006428203247134647,43591333192977403124466727327749691354444087029938821249034193,573441372387720820478083194036737287242334492032935885962404853473074632789610573226950492711887326078975]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 388561424304635705769811410491664849236374195492803909476074917973433967401015103895402421077397467256094511017199959313472601633860466801422097452232479684680813487973215343380475378564576661548753162831228744182515135316158675297774352953325025354867651327539083345209403479604875908884098765773734680850316326268438198396666078911540330938899194200011365022423857297967160641635920072959605017158639470947319698665738783180201911989695302454317417470627927309560498731774641009766405348905104230934980552642540604789483445437149905406359895242430660329969879600516928978268049118007936069702237161207400662300530700513517122576980388991275767729803042809367415877869036466125354457601605464208578123404024524973720352468564315956210778310526067347768517883625490531731155871648385244599155726017397891455042910933334427142005760856702045731589789473098213984075560907100672293955412311216337405412309499154163231504157071708909050639344212996174445355317995429137742531384795646556764654234922814528264292338961078135542776723803466178621797479281582198920168544165332944549282263576068335183952867217074933112283965217079340115527986334311698792779765449477573462960530340819579625958389033977315388083454110750679570106525285419498867267924154556352764809301093516185003292783430079171722438320648653080553308815808149436862094062305327101745622401233185386770791162300071091790979259691395316792517143222059312448369420536532728188045935180674775077879299420324174332167653728193702944522657561302939173293782109023272347163252978717253282325845106894371154005008099718921871720913831244351232901487751285912911113298247354016920741568121041108090567520725890687950214826360352490167006559214123353290160397979118950848267804313221372417624458695422984467318211420749234865549781488454058496442210104589089230939315050395829246554362026261710797582743411506065987177714098431101927753619986482989401668953920448203893789585041911242971776615059650052495318525748521963854562945343212971105314375484359870160525051895502109897477491098870871123784877303716274315874034321818362475331765261197797576498477804606208613828782516880961481594393523718986048566780933652106621932526269709918010085609966203202768232816197795481863502151730628826360950781967988895830911445410832346788822025775026641057680209082669144288282815204430210070957830647394808564412356039908294751283948999912432842636594334905506723687418478681713691423840172659207435439798072044641471627983224214315653309482334699420271146988460875947147522783570035542534661925789323402099247534978369841747807985386691969226615362648703190630728476547270840844541209670371407806226367514740773396967291706797543388303263381666720889324089258696325708418653009185111311389338900)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [383147272008288621948597956361662560612793751563593754,236630168396481928782963299904695986222,16714448743360997212434284463810607,4340533261757804347915958766114208175348266254766965188656,4340551220689923870051017652993432593034011786866053277745,565753132672174828649608155280626292482167739964123186,383147272008288621948922484821259153261848365126576179,383147272008288621948597956355616750851033498147809332,4340410536542314397336111366291435323630539706799466407989,4340410519004205535492787378846031224759120214327432767546,4305962470803564603,28927161102461859162172,3723878399419478584238955849791,3451235228192005753576025624616749452774831839988642729450764023294020,253904972629681872006572101,268403669200385184256387146,413471373767621662277953611,3723985993964926137249604331596,3723985993964836027870440351821,28558900489820425064035816133421134,2535598628087192530390775523407,3367459261469784698387616655441,2139414281789306021509197719634,684574292339903478129565853349689673115215993514996773037126641747,30831451430294897800409577956468822,4745241893438545873956572743234002783399162587036792183154607804311639,5709682289068445435367653928243667139820316761,696981373615817339213923635121848692041818,9679046146374939158731400520604048405415127131,383158965002685397439787751089412298244005319819061340,302804980446912144599422940148037169734854558167029819670828345458,34536322565486464952436,9946818448222453565214255593264502373018429581,111947933840,4169529558678970041954773592210,873017064450195,30937186684573605237287984791925628386315967655580396320909463,21842746636452204701851,411420333265261085063220101494144201334608973085616902482554185885,297410510623926146120345759,10385831803405642486952454503819424,1267796893830773849479407364258,309521317301386068491069604,1725640651762235560632986509748099371812883127230754824888189066864809,2535528504485832034396907989162,33945450215193973844141,990405230067991939520802384046,28640030157249989430477396732700853,309521022099574049157310647,143572526677257799496838896751829084349,20771623995146403237001118296860863,412262447948007033103247552,124239058352607228393562359410718467345039623874757,696981372074324498775601407787229225445575,421298182894708402847718807958027760358333071818044658799748769992,85080734133479679112177364690332018889,411425154079573469624190843109615404124504205482656554626759190732,2198845085706867772596064839888,2198847497065253061516075755729,20284727295819214663316008589945042,4248764971648702724182182488275,383158965091953712448359063840540139259225665339582676,43390466123041855334923964224421390335895423896405338120186172,18554916981897254793003240806308420325017872704,649561485373487827235755832063880149168137998030137668,5709671416650001142848735684060898821847705925,3138802316129805508216078139112543095106597557929964398953,294996496465969952686631275,3367308141019678125708656044396,2179001769923538232430102604142,249912469606897050685832703600873990515,152332475609761617923697016,210649694122743441134569286684548190095986580086109395354548365732,1725645590887770264595826768615731885496565687754717569076769411492347,506871650189336998226184310770135802506685127716537473043429517823]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 3643237275668632228160427210848100899979880544711509040502389489803629228038691129565874329259399791273949675622972589784953516294955617497940253049940523417042571740617710687563312707232791060289376760777198407165926949023246747862437737462721903420535355078419338038257928226662983935769872204553193005547843154805990207409426817390923867355102626850499534538671879269629853616844802105667037768125940902043566133924994700830644228786458215527890159477876389334902603721625057103722450129855551294880778368130891649970167397020486221902672187065731210507439753521174367155257769925617526811353018168283844275167456559098048120177249208492060943253536859501293744877488156958332928423849202171773939123794613262367037853979461162059027321057654307084772628122155148690118046579470668789950487219378296159292382458772999153116176085745448743484150431631655712297428392765533685201745484609154242996373738344433158544913953799377208982164203394392599011008378498679411659509196335586549015029125749045757472358493160815833146882410364136245732005195778936412766993241590402738603972187836571278942206358209469870190836959175713067739526425796196203805636337942383726025226197537228732938601563977638018215089107107140076253131822544485154476006949630269641662733246313109051815311110401011550889632419279013598416035331157967006461400604017928521489171333401319793204276288787542922313011358079879825396311118981349745384702095280166562738580671497994345972853000808184827315185953504921465155523043676153849371106296161983034733983067717540079816271099445708076843523730945042247506370848493826499861636617793971436907946420942867951280585504975883181905332967166969403512931673787460563308968548651074181323417808014812737416100212754674280585762849522720013462553355239171792685779683629271515874220400960954804877919143905932437421899000023029258177358765394451699791405385074462467111493171945483976450951710689912150904111311063930871664025815700683656634464300837665746274382682827809561251760726636115291846648467453887193052363181640916696625107342617347288653131754050685475934599443487050532174844352899537795098322750406667160450668108849186141195125801681141189210205788099687229349571837656160330457683838622501196018674664625259850044292172570379930488278624642646023683118645965350247703370185633496339971816375735721911225583954123812014650340931323335251864541362619395591979027737998248449589927961938718309112065280684768870298571506085609529384584930250004173273651851850003145427284304159844395554955141105848391457505617979776623944142627179770263292661950752309796097005433711167553677311268018487577689916964206126849904643639406928627738115095260733237367357789516265613811479665842679106551854998700688951545931873786565161471721444868402265715283577924690432333112318016720766147217963526291300928030511856003815502932586550675098524100257628461981485864363210996246032187676334938908125131824230529516042938121258293490050601430875150182676469730837833380520747859624376685121519455508837032438778811045951431919608504224654669553218922296278366145200252686842763278281983284279671582951019262619545521645854034008727199741957940236)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5040518369665793692715454110888896775879977578,171899645273911013416563970713572787205949046649110328647769360478355054848821,309517479982376745077566392,383147272008288621948597956355616750887071091259796409,30992789678531417924047163402218427,210650095612055219343595954837736156700686961383009946535123676095,461828554846790351815928769,24296722105250441700461333371540686685273563874196474469097814741309909960,14136488680552614792212716853470957542015092911952943322492052997335870445,3451182563407751570350604026591274924947927121944639744185536371682286,153543359595014648491129821264591252463,195420133622499389621074790946416724185607384802022142109666280025855244037119]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 508790590878964940208399611129805016285868678142977956984225443743421205566757348890155973766810621317104457598667198324130132475777219537195504290389384587277829492944723341144184136030318681815259283148059548068942811530430182708343420059653547566892613442718975386173272710885883777511450771675431234873562925299543476811579774356608400966044703547610800434550255763016784089166898452282466096676164062269494581026097870167092052856417895117582871454360013564804509727936292275894560777406463065308506113197479007075632038300956581463499579441208511159141279831649176784359892096388586883296773345179713066048087461507267958321505923602555244042086141461675963057571678178445891098404548071642510455924072262333514553539244004139069855662774761935308195013830941344037022133287228383245691387373948690991763459736095156021897444615235968384816681016423380525667364289935842466653393781919533651253056569503035558466484004631272485741581726347426892612684290848257283533824594966305011208605288284789039010631790833014778463262363743626246163209407951927059641844850381927783495066772085937991717145113254155693730138997625360352080134143090520270448758899971001398629718419008613550332463080524602289687312745871542997092035768337967239735754401496836079968264906077930316895447753729107273848242299433043147534808485508638626022324077789054482051484985627233292212314988624353644351436294990118583695915284957844276297398320397682533394535846424945541614514724734055136684102516444453375825839112359101836211773971667951424641749951001921711540729709389279502295100414253431885741752136263699262638962733200653428082534843422383040938564105413528916049953934429127500168335981576899692979676223443564124114438791607572915416044589525434364761403418909743340074203420064420122985272236035217512352692241061104994113969620789701223018746214160080391612017811928508736853592940027125013395421620320179058059043646155048573786671990604054784651435169661746198397120433484109341467125973601541986440172901350682084907192778080688128959070272494449264854384063497019549002079677751131719419700234682300387196330581919649229868488735380476394725898170441690238029383565822012760931967188457528063679512773340692819977646051647169822877778752143592213627510067140079995866734245998623261458785712479151718029214674360897101278062920761650870911653800887196341900979052930861077937954883637871003984719453804454130541218513688227620917889981852572465802884578615687569085567442419236078122815236255695635019656968610396110030687826811571171909236803252849995159008709924263400304985634887372204308615503205593278642375060460935535889873174664990827111277567089847044940922133742741599200796546953810232557716502572127241569968914618961015626694750463972991019537693954035460554203433)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [3138910077395495450886160749958421079257543809531193519451,5419287402429832294963489189862814477912465226902872419681,3138925043172261719332043155691108093995665086280433593815,3138838241667017362345925202441523408514561681134841163250,117305239089675318161663195740111540380084880693369357872152679955010902938652676027219044968444653055]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 335403159234604558459489320481732064636909767373325550109558822985546388904683300888683308658058061906500673799605119335519078773750116659018972391339248030968171583983771327471840115930885055636887071949135747243500376571564818243699796706523107849848648303822323225659428383829060623344568920019783461048950077694291082409019147832981536763284445022212341988246805805039792121231749172932748480701380722800111324749988057295230037132952352427713247620920815204261047914273925925532838004767113702778357430052536798549161244609746100888919777311098431995099567565174028887975615642176776781249084976763288975400147978295017302239205888299726113688451842118857122310857342587988678327883437691034962342836786650124965660545476366462239746536915481561501611981461345983827900806531554890979374804357675032014007810389408848180403743204906236165109733382438303934745289341960678007264122611783388378572405863879097340318076524535797867202000277876933812842569015811326028547963965794334954568876051939827228402609076467999969703995005844951761300550835967357088075666005942680196958526963487964729313358758970355870018367632042275146558465066049612393254929390996995452693006361020521985795768860082755256416209572638571253486024393864211047595951637553845904661789015478038616839782807170659499927099862012419761592573006864679410776015905149305887794911725617742253689354996299666062654885455556330812204275757538093993028385181056728952207195379723452298288083438345150109526867294126715984944409559080486040060133889022443331346015922226920961302333508408362586779782427642011404885896702838525483108932764808765811916398492110791608888679537989438870621955163279595759633923787800501610253162123248207146558480775987805769484297881824774119668311901856111539223088633596535429360210389622453903113619183323885618313304979937133555974124691472908648070147560910406684277563817366957259617603796292259728640300924804457103896610016619923197943724668439919083629777672579903611607699208387453258061111302130067514123842883310111065367214659704479344211185936345181464233122768062349395524029534696452582133881769606570000079099820268412203954322483900047226457150547547194908217435833485072222318759270324473135751439388038796113242770603469599140513196797192412491200349035080059197398598014300763657318522514153735433193397837112232722085921934823114890960438913394712048503278886807218852132737593711928156291995956187784114331907750415074032674643511219431775730336855989660792073236451420896893406058913343590163318859160151155967869877382438227817371011545541825953441009098996136220972900212890504367421630289775212524247060674057865400808362019077748877854120421953499122669960251496657600266101464626288841153211480881218529845716774859089474)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [383154944981098481677887526887094787360130097960382035,3138925055960401045977443689973350380263141508269843345157,3138925047191391221992026180751241383965443390334248087319,5394767451119937070043330133525443943088812730389751066427,362036716684556139448839617361131522048274846331102327405153808383]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 42518093457562607656937191879089579453548974107248605852420759933434940695256711839499257410271532001227788018147327263599936799987543600329834113925221426642915428302003710857097364901798511065440028517273808973281536989787861835465315193040501970827635029970899688523618481425484937923548976342641009787607665068455996815526310904897860977570749930304991244579146275184214362195241661501323457056909676892769373897167106096889220854885634638570904504837272414511925734847137039315985334603551619944536548845869041064494538843339334094605588336108961400877784640843192262243737645335870610671925542087613243659439786407640689477517911131525795892765670706999871039192257191066608114059403598880495969426663374337876718240632331900585103744312270078489250680619631198841714338112370004220769231746032288570834921343438374344424658117356844086150179112737774148479753388592597465249740883577986115705385972057798542984458751820379494827297670130331236081042896747786696041789353643946813416938115633822318824379734743707712883393305091237293027908845843141357057016267267839450592037659656053619519890928122324143058226359437300659756064785186822799702460599988083490110689217914800225494730394837624756611500507972624562326190297431409015055659361968322427882576700820299508822307671592915737005848106260981434586688900368933758849638918644962624158406382442281250780495399917495972102103591674666378855616484513240759889124939804247719633797224896044674534450018971226214104879993121354507153564473829653953919806160021701982561868849886625030519483354909798846383853509997407023684654808301393479262954850624252440866130907459186304882645552694631267117447009328507630112326397427399707299600572921078164367515336794786895825986374323250600264970302670299910553502913807430496084008917736283250391125509760388162340019072642057929942991104109629369791998468375502316196175112837676478040757832351103313612850068787671171503785746125474525395840378609477349088304297324874985434036033706389394710321242779402835119001386996290134990335479020027720428416853157909696312427822585263461011737413548888081931306871893929654445672032307635417721320169530446495832506429411540777808021506906603834321852648780225436030887661720959959860216731432956687812742566520283251933745444280653943738985640953604382040087996747499903043421127676909369077794046060999932997802566405345501864732972268631911216164869492780178571259926212562682792741938197048175734622860663063734296061960944712253588229975720194436742287124822546380550205473718502399624062693624319421595882941111477725995466854497265315658081046108406927665873944933951257859995957203408958644751862161239136882387836384876344092268236939700891293024404406768452505042715321080993195849839250938791584938878178622082519933)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [46770907227574294671459711469191497906618689319009]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 98 s48 28672 (Replay.Compact.unpack 98 28672 3183295319393770696190993929832945270972704723958309739084591708194385205004468226054428587390146439201054657109818825092333139457450898119345234811814953942303192945479917755614468342354988411351884252958497214148420177255934575338095939066908359778242392797600045188806490647268499638985614403677414729164727609997008597784165756498054401288917298420237218274180192133827428610884807768150980939854536920810656111053920066532928003784408110793348937630035549989948417923955217517028212235602781398385199666218355368141)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340282366920938463487658439939090292736 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28769
  rw [show get s49 28769 = 340282366920938463487658439939090292736 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (340282366920938463487658439939090292736 : Nat).testBit i → i=13 ∨ i=18 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=64 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340282366920938463487658439939090292736 : Nat) < 2^k := lt_of_lt_of_le (show (340282366920938463487658439939090292736 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340282366920938463487658439939090292736 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=64 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
