import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,59379265671181,59379802542094,332092513292303,340888606314512,393665164447761,464033908625426,340889143185427,393665701318676,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,389272487235612,406864673280029,371679226531870,512417789546527,406866820894752,389272486318113,512419937161250,406864672362531,512422084644900,512417788629029,244104736247846,389274098044967,420060960624680,525614076891177,420060423622698,384874976874539,525613539889196,525617834987565,525613538971694,406868431835183,420063108370480,406868430917681,543208410681394,420062571368499,402469310664756,420062570450997,3268289863133344099724308058166,55572860983,58794086456,63089053753,58794151994,63089119291,63089512508,282920816622902522117689405,239714206650430,486040249208895,521224621297728,486039175204929,521223547293762,521227842523203,486039173369924,521223545458757,208928418009158,459651433074759,490438295785544,525622667874377,459651431239754,490437758652491,525622130741324,455251237245005,525626425970766,490437756817487,525622128906320,490441517404241,486042933760082,552014168559699,486042931925076,512434434576469,525629111111766,543221297156183,512434433658968,525628574109785,508035313406042,525628573192283,525630184984668,521231601340509,521231599505502,525629647851615,525629646016608,33021399138,31409672291,31408623716,33021464677,31947067494,31946543207,31945494632,33020809321,33020285034,33019236459,26577834092,26576785517,22281818222,66311589999,67385331824,65774129265,65773604978,65772556403,67385397364,66311000181,66310475894,66309427319,67384742008,67384217721,67383169146,60941766779,60940718204,56645750909,302267762492004626020765822,274910391472255,266113224183936,266113223659649,266113222611074,274909317206147,274909316681860,274909315633285,257312835670150,257312834621575,257308539654280,556419732115593,547622564827274,547622564302987,547622563254412,556418657849485,556418657325198,556418656276623,538822176313488,538822175264913,538817880297618,279308438048915,266113760596116,279307900129429,560817778692246,547623101763735,547623101239448,547623100190873,560817241297050,560817240772763,560817239724188,543220759761053,543216463745182,279309511921823,274910928015520,274910927491233,560818852565154,556420268658851,556420268134564,556420267085989,560818315169958,560818314645671,560818313597096,552017925607593,3723878398533908750322635641003,295011697808224143180173492,398064284766394,398065358508224,19797929666750622442888318721102020,305892473645230301950415047,468440545136845,30506893365331175986269552153202897,2416735833167861125340178550995,454574999821002989960433877,468433028944091,130083280804198016664320581103066182614669075943659,3763492480381300689685440237804,36011917996005155180784,28883389355891336869634975299932401,345287726633207,111413072120,102286266617,36750057930947762262269,113023029502,102285611263,468434102685958,111950074119,102285480200,111412809993,236619865813851644096680911161841193229,32470161148251430588687,308312981921943310526550288,228510151053491476870238483,295005647095979992025796898,696981373615926283982748220930853237166372,1938453072505124126963317885607733932200230,250568889313218673551303019961871634730,297431763849446150641553707,3723878398533872666546276143404,3723878398533872686337485443373,249909873983393047769216939650610630959,2416739461273719718727813075248,101210689853,33207976841616005435712,16771336546733791791863159814881778714424381769,4100212171066779974075084869963,2828570663971066189,112486027629,101211738478,3733781915305948501027127824751,91354959443790588062777250682542507287217298018682,3477198968457204091,3763492480381300689685441286530,110875087236,94768959877,5223346499117536678998996032238415864663461242398149906932,32470107067667943395830,30506011840789485334709264214954488,30506972598331164416485742591906301,3909597323735077374,3723878398533818623346989601279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 104884222492554851695478726999901992230598623389011366550543157576512384725762324394420934211592331974948461707060845534874563948704663620812324448302856680773263013270893170716950236186892174004579627952808371820540037198438206062390867279002606569806078626001062215656315838367769066796015720436319820410008561046800493677969137205032591419481386872000685119215688841250967369240041498020358375400608925955517968936979862210144400497282439239403526978524998110761838377015461066518411226760613386261355263313840665865444824056493158899413171698989992244884403805176272383812007760633717402288146735694162772031265217207265017537844004413080673446162528184088026131188079164761138477719510769195733154574940995624458964082924830797733550754989451787015122827303979174631760226888407648424375970327272705263008384177100873749914273255710511458763341295730074338981481952033640525365774456505750435981267430021405919050647360817434219962242354078893131888610517321806946034959111893517598907204621216377142078641750135968259559777180217499695692196275074971491237735223839743071273134053001291659710314800182610571860375119080501078348460921164839238744914344772148767587227838460726487922190135296827407441541404069545649245006352726659191424569425289051172767447441232766286220206706639480321971826591328213088947392076722072856829378080706208563294459558497310149228144678895198209139892507831989348176528383137725363217859785288610810447068849032600201158248492707090224683164810387908892959360429282505931121688033348688727401471797186298049386023753884779857495477189295650830246256289768451592027639502723948076514747828418791650025942047977385147654011785506122158636940637743250479585597428429764239352151340495698975514247946104029252029309267320842426454046688692381630911682373965079463315621897807840871964600903955627013984229390446475588653625750567979606433664193763288581983871271647306518476930140684017516260813233977357603306765263095528725090982214742989361641713210423206827155579945908248935073205887142265078872288510741133704552957366488373531076785094968755751654438519870709045260237196247015045016302471287444780560437503540362169367784896788376855574944257696624826165150831903645456131740654244980303662119803045576670723637550228348666430086313342569046674446662814905895528968378423430900053541496228814427420901219178424601267247575453656604320282691817956309420943574520108342279780804204637488592463395390434883175434054324191018486605481592930129012389695604296042213310457184743867796579186368903405110171564838674200317741412049246504124148331400229916341301445437221890298782740755406148047515469290556459156077931334161628254086338160981240038127943523391385681823824014511681909968608797690447156676257820389783958590721995314665944721629481633970626308104057720996194213050681973370640976395009444234806221567684377043254382234842110666376896296544417983384903785115457412996431961649770657146575209478985085012172695824148186531801100171362120176177570093554937541608606566577929615696973324598281149124072137833845547209196891875674991526320320301706066270366186326180480006390577468262121843423226399809907215090316988956988012798449333664391665726948170695602830635152585746365000794813869120342415254321560218490248839160822495937822998758995800252864513084720475651525629061752857428572807388982202794591781723166048167588909410487776537020903965568731077709936583097455928763248300061699811942336251148583838314583346144354386146650439584215652915602114992833279129403802078108239985474544105443183135170224843812229431777809462770501008168547501238525427366330476777146135339086809865555084866890512491247053049858)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723985993964926163634930586112,3050483746679072898637832458753,3909592900726428167,111412285960,3773395996563080669823899800073,696981372966780231897218115857675073884682,696982703574168056091517481936670884893198,1911606726309908463647973577235,10705577402895226992347561985749063910454366942,4110115687248704104596461589220,2228558062140731386156382589670,309521907741522755330183911,3763492480381354750475570647784,2466237714718169757560147809001,257530126738967899341624044,2468265072335000302,301055737060873274921718512,2828570663970149105,2416686261009979831326678323965,2416686261009979831332317598463,2179001770663443881926211048193,295012731510465797989470978,2179001770368223919152820294404,5223331519090638650491416203917167622998791219565021729548,3603145811899355917,4107722697297138446,295005647204097169408267026,1377623210552005244576230093291337766507331,33207976830610420044614,30506011840789780536686226666984263,30506893365324092436534248543589197,39195906897,29517817253581004346194,29517817271173190390611,29517817271175069602644,30108185121534821667669,30108185147923100734294,3711348761659151192,26861305980577678693209,31584104822205691007834,32173968282603196322651,32174472690159508329308,26566410312165588341597,33650104160455031427934,33649960036470056162143,4143711926126646113,4215751927441757027,4215778315720823653,4215778316257694567,116561923380072,402469848453993,411265941476202,398071264023403,411266478347116,411265403556717,27452034198080779260782,33650680691584670012271,31289353326164871091056,33650536567599693697905,33650680691583862575986,4143764709665117044,4143782303461774198,48701314078768254817144,4215848693592888186,191337842971515,186939257492348,472847183614845,481643276637054,468448598135679,481643813507968,472846644646785,481642737668994,508035851195267,516831944217476,516832481088389,4215875087778288519,20771713134087215073809799312282506,2047375332365407694500056957029581749097356,4486062474086585229,30992789678531565876379095108883342,409780054101425289357420254657293197749889718538160708276448269219,3763488852275532137509664199592,2069153403604909313644324564816465576989609,295012731618618168333964202,2416739460830457272853517996972,20284846161028590099909277398274994,2535609505025602480425011155892,19554154459806832385871187774608312,2416732202847744546635873948602,19797870205724148533510801257305023,101211411392,111411237825,102284432322,22717170371062338806867943487706052,162183666115897749538676589819950207949,2179000561737624267297036571599,11151712096894279737106813166867458809428480988,1897358343031315877392189457672053100679444626350015934536722939449356896965334015]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1013317347596190838446152713579381900446619155141049898916222075773241339397547297500354697480961313407950179913211817291908394634661850882624069758354629949950699568103681119703034429390090381636592715641657841950248004411984629015688871260778290443500567198762447984931447981070158437561418460727760744542244205027040143673794142352189724020953979928320825993682341910731241660045864778868384477663304156678915525925990620587401154188035562421472834238164659554607717402076531580164950138773205375145542292968076678984815078369579982347940074666461465152165417370811660210358637532411987890316803705158569986975737083615266802551861155628324011983307503892343451348409031376131944589452482626110434249742590950942538863641295027522299247926511425881957485665467159893552085267749168747924513318187769587857120106257340113867848055605521489094653507272741281925113484657129044155586328673751698805559018384932891754340852324888325492756570484528959474409584246142205159946561745719411644448648069671084427037066477557087005367632693154832668536466816729172227863943018679952188781127431385936189153862416501290424047964170187626115969579153741746650372372778933394366972190916930684168362583113400782275887428925040870806938438319040789715704856819382519129187801161358485525796056810841370090950033555017242297511423527684713635771885509143009466008691030767179070049620466996348681309617536203615979538273628037653948156490351163718903458304735785333782100457789600521536601707040361325655645138421954214918025498556247498337436245060375805873228717740113231844293790942464506258001357051699000393052807279510000960959870591921242074653557408663743342300545083477017401769417913136791847464863305605031018964673001699069456134679548677033891286747810434714488763673182716875305797270656772267529290606838462630806951639817706793622239022759386132539078732274839997591679047903781437942665260214555102230372997358398009514807888403529831878322512766612419390524779692511230446462338347965450399943276136402261690303563286569860043219066169908833957199727735778857642335684247129046887216726553744846764807873074296536050581622470122277329511772774782801173064352433433850729074683196341719986496218718408385418602749728665824429407106150530741711885540539753092671304947470633186850467064441322830099418055863318549509076543048976433426875126788028525105613271986768016652196274882430870114760051222760651248760083947040257442947027854524733982203586969159434213436867003063692734248923046836006890419999351037945245462150027748763031272857509540415721050309566885844116878769067495370060247887067716644295511864950509943324025987980313438085794833219401834465659815459652322676247193309126890298576721693162246925018156702615825672167652144437017049544900238424889173643552307586334997995501764321103119879076794997542136100679596496203873525768818078826713907077891624406772410887731465731479378162864503777351432709440592177237808133289488796675925564924667852007498192679255407929921204917669069069259641601838888031805847854108814231354362952772931440175643614210978791708448755217993105517189509963665520172655072155993383571115935701318334770593604)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [26947383682535592334282139125719564523168006015175442280418958048412406785,37635699906033354150915,20203696715578226576055978371224597,1137511580746470614783996993217666788812770241674646553,32027385062549857801243,2416692306082340262381890442268,3289475547184520524669160821856714862244248162447638615076516194260091,1393966071681323238699775541481266995041411,2466271564641497293737410827397,20771713129250330392972684065051785,4169522296563682141103287571595,2466271564641623431916009690252,2525698738683375951245570020495,301058098604371898172445840,233964330687431858985564340729951556757,1916635794394976446887844935023269713548440,28558900489821458297997672529564831,301058541002038669656855813,7847140514837791645316033302692898682260385391293930411277,1938453072505124126963317885607733932496142,28558900489821458297997672529564943,3763492480381030438512956445969,459410703171527897864082707,3763492480381300654490598872340,2069121502376488532259658396730630276781333,27499846955717993708409846586920618280652266935199314994578304860374537603,30912660341609506204669650474177928,1125515574950397651098009421534073988658370132133549461,3169357424292756897252252849558,93181881081064883518744266618621343068156102383006,8631972789051608322764595488724853165201670619470664570273,15482495632725364684552175789640362420964400387431218646949440314780672112382685320630,9318494869475087276313826681906664571736508766345911244215,10385851615283155049269660640613820,393640733709758,249912470448704741061580530212209956288,1181601951116881242089172329829217628231110,376351237688047841662508045304182542579081237153780260964180276083905159337457,1699011355240227506100951097821061829610937196808953236655226569535350199510720677864826050047]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 122983045735111400491907470038144261082486569098166817358048660969859600445711911601526763578002474531075930123753306340944774254687283364384608604709311854986936926318705350736502596444508957697619625011576892167064914657534117500100381886776518806011890419659597153504447850463120982544215503769804838560742562371206182705659927638621956763548067719989826545681341525867934991529583275895285419409905613349375901186356287689607759792963026267472446276367114190457936516825694584759122114215661080983694833846943384478833403584653779128892202343744333447171774692279798775474703268192072067006688371555500077366419956447496788043618799160826742674275087700175748304166004684803197628270337210534945401017338442296736770948619769123407449575717610998816774210085635864802077021917176511193446928420909517012510690878529250723444921545068286109478266075293677585325858186181907769625502406891280642267987405215483292699761293783821816223754655681358672024666256958945729645152508397406662901771661009646923894179887495624192847073668889043655226144285544302609904870021940870456342948258797720228922729730897690676647727147163938885979023498262078316313826126318529933338389618638200588463863993503195113995464487136144298717047043913650558320623245928917661767653461900358584722348826548623015336244470165532620980322939052072325329586840790804940031629704912578115891191427445982350979246139706503974600770579605980446933863669721021764518088614865731616675147921988017408916202453269374517849605323909811725207161459009988227087381077594052229634755756426395068427692941611806673345567962199566514633020080799853882110055727048569402761464202394492953120602218721446262772211040646151363511095451097143430781103595879642723331268494342335553850228085318756353251458241026465502952235055022850460054926907942425934968340358520445485109726937719826772729139642777315463251793964312613029742294841500782522852062334667501089608197624386511283014736926386046943437408440754537723321339144413561063433940105582299502676126467986112003682249231608375695439324190952585481488172680622081715703896955949396052924224726480489251015332560525730182410671551224970929927224233425535765148766611309483942212382504252154237315348861699200277461943746459866125294532810476868356344141634444368358836220421551230209541521364312230582258523824025367809757449708301759612689518371264126295217026412527251821514176288928238021028577191533106370439161863399082294624435334903642894265722420063689559796593541604334057240897722719896789167390164384963451932169255376164719446998555981917113121856378626624781454826852169318230848199981176105131346758615313453191157040767951524304223642157058774433513456271284615671203011820576631450038828147719838856667489721143109500458319656726556879955954275916970709620059608601623988419111235098533728912524601676328276262208979498823978501600733459661848)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [401545901518178664796700500701296472636128558463978298596110472803,2416744296976998177242364417636,30506893365320402961618717065877110,36011990053599193241229,547623098324622,4060598090105047969224826230418,3981650504696469278,275160580959274943604685319674409391904,295005647258146966304593843,2476113429001218344078231377845,251482546378110312668207030,272039746142385536235870137,113023686586,468448596137915,2416716486811801317281138251710,2416686261453242209024809801663,36749967902938632198080,2386998669362771676685198956481,3405101791461578690,696982703574227489305465317472948042209226,2109658994280714175353414522831,1388496958548881500465190639003944322734035,401545901518178664798306328581491931347201228860443614160209156057,1355847135182857142898348645723139230046181,4697656368543245037258117948245586136475866633807982779351997012488042184950894629852921328299076834724255743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 140524614111396144648597237901765659578011613334075179163255405150908408319606027653175742586250538771458271725094027177787685050295602849401838796632333601797931438181096515212381746955788508851667361383444629699457731342388444427710345653430085059282191454447098743284270449602978145464072719043548653602566933285197530958280240786862739008550265453030278670748033030781740958437580411331671067914183148086291078707462173733603207755916108421549185182950244382426619963387332885450261284383776501578530432969044966883118869050840215459133800263276394138672456594789052487511266079512952232327490899067312247358147896764357494434844471523247665951492846389295202283102826800047322251263518892167924693524030499185911805034862891524318926320098162331233920579365838822563715312868889460519599396673849569487160460211204308792609294929090256956601154671694833178111927133796088496173440561550193996075200109961448359900323825209931802135534122565424947382840265401462012668836345313198201996702640931571211149690811983147103000471307671109795198721114425422968469620356902421379142660417417274569134686678032135254940978270017538008171243952669930402301741601817871347763448257043585156211605563872843516907812983354500105763669342793913858121042366870931443482473641979498537204742474085961816161255926897771423804835455513281718142545146967384308355562482333917014307467499223432523380941543668561857468950053208650701825309240295090420272899235608950578324794103067564514619816477479579344135565779032471339031563720585758902998244798754284466558333606008342742637074820855403297149059091865958778271689304870041151638991313675758372506576992685781218667731017341349359325341072362498185582747554442412014352414549617566185775145346864478306870328076624559711597644014497399524133560679160885592810386261154722638964175413699442386534179926140156795302929016199236669448631095827909066173508610207827397285709681658128233592973154945218313911980103621098357795464505595927659492318768495751445041724858921666067586320404063504943139916452208418907052156778996293792584464700326669728037877976196551759626239450593639251309502402987428692801211475066045583093836231274854915327125750067034022089677593529660938822642637671263510713266071657643837532152359525860579289072919258245426377618495286816628126513489507383175062067351662159388987580515477384289849585937147733722911013567973646013098055486197743206406889668313754012412095303111835698728517625756037376358035281100758731674583296095770399604784961280985101847052386343850564094901317654613209975468655737118835771630450815080873412217483302309983845829955837450194938806764579316887471807927662155993905211222729798832423259359764872758136112810990575711000208166731160009036208401422002562174278575129407099456039415550040445242236469071521617007514971985172001451282488490597593001227349887249406200797125)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2069121502376488532262019579972065099388970,3050424501049698372590720620587,3723878398533872666537954482220,2047343430893508856516154993875841633622061,3405101791461775439,309522645683396082896181328,297427631472515647007332439,4233764126655846561,4630230433353636002,5223331519090638536135273108270192912720377305589950814496,297428516934245611226208545,295010370129103360006691107,3733781915305984529824146790692,362053791946310293114183986486474309041919735693349715212438706474,309521907705489559727773996,110339332397,20690533973234595540424794495195438,4110115682525797128192438311215,2535609509748563508814213519664,114634299697,309522350427347328759077170,115168024883,101209381172,114632464693,309517775202462680950511926,2535609512109710710468713060664,37783526058004213340474,114095855931,85080409416844732296273599627350251839,112486947196,3733781919438559667069225146750,3525797111177821447951516572048,48414231845978599564402892245819423233626290207139177609927103,169494257635361510844028435956245076416,170161711675713076072135289223885756871,2069153403604909313643881680776333404281288,20771415992205140432098727211342290,5223322539624578775067743664830580703877504539540406770134,3451289530244303698507900294520725018950117268323658406853032687540699,26612432974071876165585884099516898,101211871715,3535711512562530955135843834340,2416692303573204730794384955878,20771693319789193640304440762833385,48414231798084093489397983924319876292817498627144558880332280,44196019524696080389910579400641069463049721712289594137483773,261155133526665655663467006,295005499576070600296897023]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 157057275475226406655942381089726083600848614412432461733328612759957088834556120007857186694963309412365085183418569268339529777849212622439137529242996575876106944183215776372873939057563238711090213228721128735374704920390368397984170908368809515257407817716943685508236164250748300663598894077483243973843916378280318695712253440553982593201886470755488639287531666491833290962913826858255220635346172678574944802660472681139764008769741206801795744589570228078410182197771989471038684023822756561853612278699071570630606120694610843420437172043005444296488770986376810786330104795351743962983644991373094395756555558241003708769806863997124004944190154986656293679818139419853711543644975974777691482110545419363828685953484669125490011039408314665168214906541215710171952466502051370618311702515910896798250778968426209691451768315779700832600188615918951609902088515259298928580685740976630470550154725572375809840548207984489561914733238056088806514834150072515363674212371841533661115398678190841718493105676469210962242480650988275027105623810229445593091581984378486386167760575372652088886031901219083394405104694807741839498263949128823691020136644234583319684872152833935728142590831182171488115422024239913609835752986347431530517899382686439087805112143589867982942057603111318038871564946876705159349622921148120636082630899178858671871294076909522185882383636049454098268152070141815024821267074310881718398188496904144058294447444408647553587008198050506379590201801455348056699064657737935442046967949265627148328539946090431076019891239396477094307484144771066528151610917716438887636487054218659300823302765033106510961961192276924207666673896511458228685505185654823677149650101321079181734236961932072207842764359001210341279541536271745456332442169283880290896898228413231599450583776665337355356337934226889022934591294410534916083979271769161865763170101996597027797899971240526888640092306126007213897801548361649267558418626664870896180938270556324321329229256358781470814900975375322975261434813969176284107494985903967769243705494090472479853119219394124155736412616796154748818645044995870930091680916740642741730038229032288653442493941422296308110424999984961958956122672168686472972424836909697098906767978102126412436352682549215436003487795303004405470955465230980970736072532875584455839830889373805183980541473594314858177214949804999710155735016029040732881536915907760910428076062181726250336156870954562581206896264502783591863906987808978140718432473502675147769324772384774108586352819933013195298246498647142232984637715027987177963335735173093815261670722090414185008803737761087185403042236173442153207272556140179330215299920693845554247630270328944709442017107510284776287544544727196167203015327017995060382109943772593773364766987881519313696661287402329331347854282882537399166906916132831466231487245459160919300506660331514177739249251372326455650687487323264911469011194676793413484541)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [95841589810,113021459001,102284040762,696981373615926288814909220071280999537216,309522350427347328489658945,3783299521305122741461758974530,111949290110,5909940405039562057395812755924667277091184773275620842198,362053791186159568442466178800657707945484143367965242823224695702,3477194569871596499,2965944664628510177893504853749107802419793669998980301667850756135913,167502200840368185860295686196086316012,2900663432448318446,167502200840368185860079440819627006962,3397315333852926924418599119040918947243077176375455628148179089333244,228510151053491476870241279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3259813677732124218403432885555380429655760188994532373529176376515672563093484163440758736362569991623732617848545201425730420720976346318316925863478446562301446250693694454561514575230913452558865375667312363913342986352251776405756668651453740527995867528469326618616032239666282104903232139181736362397874034664218861152250852680181928608633887697349105290492963365146925149878611248067248725997269235282943427401751729087012752353291236962596046040592654613708354990936192069265810589987741813597248383113719611137021847368813743078625393596917527065112708628869059416478501084007644130825149788497981998138544059539491496398271527255219092967954643276221031905928174794158529045101347897272845357724687063733635613095273223321887951048835698170036797472331315698219421799937887705945523431349930754766656750626480271534456500025136606567422241867563062818542878286868033471948122359568823537413978369733130940598031725381132667128600053644648366033092217010273788041499285799615287913309307236558944911466543389484048932801893571868981398227291498730461591534245601988062853098702683520728363289204859895049310522773795435146884017411942936129652122154020637539818248548732175104616672342605841296958756568845213783796692417848507578459243668734625166250073188137732448998043221511892627006442296386836924099111626833118259829248016769815398825744653042631132023159675475877468573692061514117255714126394544399742888037817737268932681709207933727435465518994367650838089057245910328771749654778280101481001022070098948526330333568763627915673814206685021454489666399296681176098564630483279576946061405027634249295718620504618380028290626582715618260681374561040847217656680546897247045180372693473892696983024449604383901112198537201771601315568004909283000812535506303553274135950922206577472917689609576410169637479198695824762038071183921048143450414381086238630020584798381603579226658836951469715857370670360451665153769232038403496708966342182890144662601740539301185120587028537333654984407773927478656631042559810222237830089725836258674971503841096044520743260938935969623670872547279161383000434104543160980964905087000893104574268014180293172480211819448662054918437241716174636147814564369345001532607577389595781944211820838873131907045033594020029515374412678532047362731275890466056088137329147459148624343292966799473505712417566157999812871485235855736078975710648809392664972820110975060821723305182329627307720303685111952892041888378637758377287989135991819548007301350585269250662384819099170910963441608190692918734548109245851547958568897582421463487105019865226863874169495154011252611721236562743081672977368882193637795251506087447145204392197747606076743714888692602171703004434395150881078261820505494163024948733859976298036614823158911195280027209958909)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [233964330687431858985564340726730333210,637599460694619566026619233075065057326718135650851931,2466273990020326953752115190877,268413411711560619584592994,1916613864160979947011366254238125171448935,302259202013680962824379496,1911588588438081488895001271402,77831965122798444663581309681043320867754210860139,2139403405146746744934171712621,301051014243997462827768942,36750112053307322604657,295011697808224134318660722,2179001774795568617424694123635,308312834257920928134241397,30506001942105612290022095569296502,3763488853161065929439659826297,301051014243997454774672506,110876400763,82955902076,113022508157,3909566521305734272,4149686241715012907255869086850,3441099793833663619,3909566521306520708,94768897157,3333000191993846920,4558164037853518985,91546623117,111948766350,101211348111,309521021829358088429116560,2900667845796961425,111946931346,279293744178296237845060762,111947717789,116243078302,3441099793833467040,543216461880481,268413411711560621195205795,413470488450011326327757991,538817878432936,309522645665377284733541545,538809288498346,525612734586029,2139419128709628192471013137584,2828601454055201969,278081423725371495029710004,393664624467125,372358007887384040822152376,411048357058066173695499450,2047372673909416101696358834950747172674749,3477168178373074110,3477168178370845887,4630195248981482688,115170385091,3981650504697388228,3723869932510838033847187840198,116241898695,4053699299419364552,305885389230775280165592266,309521760131528172884663500,30505942512520507894589773817060560,547622561389777,305894982708713084797328597,30505942512520507606339600282033366,4053730104537193687,2525703575124884535462131932377,36601799413621196594395,261159709220025824889740508,295009779743183624014011613,3377255188124370147898277371103,696981374102595169701268721568162486295778,309521021829358072054553829,116241767654,3477198941342080231,4269795122701573353,308309292032646041167404267,393664624663788,20771713123204816301605542233119982,85075865770822368599975559560033869040,696978714916476474264982386933970236349684,4110115690790947402684741459190,268405146561409287078223095,327668424645881,309522350427347328490183930,305885979526554850129714427,3763492480381246631094869957884,3763488851832684163550658043133,30505982130228542017157719531494656,2535602259293131199588933606657,301054408372735064688073987,309522350427347330101255428,116242685189,113020542214,20528274693979708235415436524559624,3763492480381246611295070231817,301058836167914263832042762,301051014117890070554483979,229719520333741153487625484,308313424553731295431007502,2505891698054791874441326796047,115168156944,3763492480381408740888366947601,2466273990020489103136084237587,308313423688925805147921686,3733733552221550857218802982167,696978715159736631650144885105955707690264,295010370147111160102133017,114094939419,4323598591941188892,1125508632103991030462686182256869025419969172814437665,37783417958417406106915,4159633288820155353187686030628,301054408534926234663263527,2505862676308218940559023152425,2466248598445738116050577988907,4125695326173928750,3367302095947641991225313729839,15659842680596105442085650321677625,4053730104534048058,3723878398533872664338930375995,4017683700299799868,2139420337929748923379275767103,3260977809439726912,455778612383807453159628097,2139420337929586730020476230978,309521760131561166825889092,2505891698054629703074910248265,115708173642,170161387157154585189711884206973066571,2476164204180790063686679862604,3763492480381354750471275683149,2535573240645719407059767663950,305894982168248144163708239,229723652836803212342009168,2228553230421985696149980945749,696981374102783336584288512231770889919831,538817876073816,25070296340731645169339422460747103,4630261234711534944,3405119383649787233,15659604969511309263837104999996772,696978712888096815043700384670390925532517,4486062470865821030,551988664081768,3387186512698874105117072891243,305886717450398385488665965,170161874024146978508079233787874286966,3405132584231771511,34399838300349620723728113476443515,2436538037502888989450579156348,4630248025539616126,301054408372735060392058239,3367340786149004507199608331648,2047364698541441415170712255066095569476993,205376111140952779020607747143664016775,2466237714718043650172706364809,35274390528624593083786,85080409565408419409273415886410096014,3723878398533872664343494794639,137391190420599654524171460926016194129685206801812,3723869935315049426208776002966,111411502487,3773395996563116707419159272856,276875892503038181134441881,272040188053505202720513438,464033369693599,3405119387944754592,4129922732009881355036944899489,32470161110855148248482,3367343204000643734258934488484,3367308140872104142332653870502,2466237714718043645774659853735,33945288105427861020073,3525793482629348993020049104298,305894982708768070848748971,253902021312825652406754733,464033369759150,227301668694507496554765743,301058098532389076026006961,305890112173789270858407346,253902021276796855387790771,1851340786573205404646491160347910930570677,2228553227175755047148752346551,2505885651211994240328923127229,261159413819881673613483455,2828601454055202240,276872497293144161027923398,631625224633317973171051116414000811089352,4630248007016652233,3377240671420984715371491237323,4485992089236020684,301058098586432271553437134,165506411458017094789034281427580100049,29517763210385475902930,301050276302176912354680276,4120019211105230444888230469077,4630230441943571926,3763492480381300654496773184983,15745023091536398202709564798879574753651924446,2525669720921750189614031707615,250569863037253999955964889059223018976,3981527350535790049,1203342803647942690460396748613150670855659,268414002115584923433704940,696962762638974782829834699979537490386415,4630261228268690928,102823140849,168167706273830821572112055185643937271,508976661703661302822215161,253897593932113977211166202,85080734143377154207030551772196118013,2276013180490536603419496454391447268498943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 54942972151142858837641840954448138912240346206205675840510251486423501731430384064492167228085706043047711208846254849014310496089270746479023577552058767529771349395667536159668581385993982428570584862121833682456699203258728807786179062169040608735435973991495523607760475677674028931699409844900263108589663717367049579259764600547038741789019916628527832289864889838752882081041590502751797715838508371173423611888567539741812568159457022662514150795933979569059723776743027453673474469076946696007189275810086592545519893662871442771773276658100118660152548022237032960077358706149036038167227623643534108999970802593692052941830683594514612940006486322746599817699889505478757959258810490725742859304502913391172118126209950220826963850824475919966344015258856758971866971776638193093893992265039140982096578284062699324410556349688906379180299344051389070302102154308285431318776609063840840621602717797892237100579042049514409402226721186205451585741192523261360787827932995809659284377507406937389969292167133874295913633446307721815411890841291995799690987240785887846723546486834096828636210468506901134453392749367487344550290986283921420597632008244192904077837880242923991453553216809947675486219246642234440542340200456206022783476681334419582892411904229632388884387702690716853828286350211089012307910439330843739894194909175783681053339311748324814330682747942391910311286301115761135569087336686768725528335500906676341866374557090897679708731297825163878386656567710287541721985770426593405490437341758026949013760459736899420686401575728765065790078614127526605195311569551349183711635923689794566674837531385222764272059632336676480955865892096334916140831415624621042287749272131280888193745868761576051148733653193064262918896188455485729646700172120225174872983460589797568028554167670622575800937310119428071954848590421934265334802995223975760675962506727915333700716449488152632563659076812196697192889971632424208969320683678879655936093640997677286744522010333646386937444439968528751133295692285934697491749508524233098275256955333138067799160383474636115277015501183681581238268935873866129248689175189767868221752068518431201517646301295083451121608989869186144541124696017211866916922285706871963344295223503977829506377588505722442313483434738305425417102260851093228689579867605219006375938279226851260837164663312998754187451339111562585338939579296148643010647591363299285311072259199664232822296861011016439315865235729249721200098045430381447684962685324650795875977509973650886680330857460414825540488241271216644609154151297632718351736664920382395054686523530570491084523189689804198698296730673239012624704152506141919923341205573096161927308262782533878115043197360500215490315964632732981680674357575533823777316251791015036349485715171092570675793556130092613834270018849683233313447851541582946480323554857631369110572898028148967578412156285457936686549355485567862809449060244408250920171544868644594003285096634435016179572435998305944727223799658089519305521657638902560636498616016605964380444308511080500427072458385134023559810137111090013785722244522366329155576675607458484958259281283882446458603590022085751941445083328522503653117197000050464782390084909411663508142364180407490468793040236924680929412427835008019121585760301769263947217763970553392951577073584490260274427398090219136358111806796532628959419014229095481737886409608010338704295218103767337455545127975495612543399599656371340293985367349549612140331444380849683153557305206842058014508132588527063956531237826454331790979218964161926637253182745514334998040970188538894028203463161113478769872278030376849813615819930574716863220192131540198956363761)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [305894244658814945802493442,3733767402735228284338795322884,4238846938763663436497638006277,5174273838200919420804549104320636114019163654,276875892503018377040207368,2069121502376488532259658396730630276259337,189425375231147869802389764286326644239,2900654636356607505,3723878398533908695342758239762,308313424697861878548536851,309522645521213707139390997,2535607095586705494855033200151,309521317409670403855228440,2069142770024421090913625362110526580727321,275160580959274943605189786606227824155,277154422952952317414545497196648341020,27586206572935639493346091229552162,85080734133502650473727616095751118373,27666474501114692461457323891498541,3369037809536081454,680645160006108070821134200514281959726641,9817686608908242480069699531578934,295011108088938316237151800,309518217924320462598315578,170161711527160271948743985524848074301,3909592909584801342,4125765703511383615,85080409446555291025315261403993480769,24989127030200700483504968248892995,32470161148255189769797,3783433712218764044866279120454,37783490024808610930248,2535607091159018465829089353292,4486128434318417486,469959007674893054557520337144733687605446115190218321,30830500685096632955806388292820562,295011108088938300935806552,4594096082679307865,151276125046607164623953087647121260655846116400743,33798488866542830001773,16771385549389606205713556529441638531110542960,696981374021683408729886701797839614025340,10884026937243248534613395312752691284942167736,19960208737324494452344765805174459,2387020436816935488611519831741,48213658949332362991185637406048792887774232632056551374954186,5885456414713423216696800889670157359363832566071601766106,257530865419563517665386215,291385068013400438760283880,137386863580520859698360655193359660743264448585449,10304702164991478401066422056656620,1039985999959138825356941495696395294744307,8519565311665265277163746358476585040310443769,2535609509748473419240485953275,3367337155829698741366789119740,2535609509748473419229479870206,37635573774458804379392,162184477164676966329528653120705011458,20203587728492718965585551045697284,281708053610262798514528006,251480184870609704674926346,37635663831053085712139,20771713134087215055784415351217934,4594166460012502799,302259497341747723753037584,2900667843649478504,37340551996411657494380,301058541002001273374515116,35274444571820121530297,37340191303813672116157,3367453216250228667713392877502,3367345621852282965716307156960,3723869934872273547238477406178,51227354412163313617513019373365949040294387618098181893922796,3477198972749946861,1377628529411347335304421583871005737787390,305894982150233745654226943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 20654784744157601323404959807605462150564190934206869964567099297912254195664014580828183661672523418417265774658685588202765025607617212239259652069090869910362291515510807531640138310303906077319448937156147018909419983552610086666175800615350970605606716833905022507530606785328699444296700243576506661507167588967921749894862447167196929471146464262764848972655143055688421482624455055917940064901435936568272763967799901454588024237814058585479815923117860361570450819162908546562419559351576583693621539646426616531019548857040655197063913026897640139984569652758917449162489924117769894517583349348603395906128522529144176514482704467371279427185205774290635746438006802778171946707871946816391537170371917885316128796300453743586471253535636960617541578403200951425286904511349726066743920609885041646736430852139504772446757009350631691204412991683516984505808274781678953785100381377320541073756844918911382843410075361855527151185259774593089888843523821913730604767882586069844839541641378881494427144181084063918767232555669008950770105608370629588567179803229915168443803116271203236252039033735136919091129713556028352100587674280977421278905169402302238397524020645965237113686454623003731816238152039623840651639222130533484536613576509303315301562894583018767004765555961654382991380292544937417261966360613164294856342800046299143266598265001868792808604247302642758848469182529145567281099666284608495582736333567578835896774435515870157286837192535722488592557597801103187680017771822687529615557401342888541908030692212223347870681668229798250537793785686250770856207993117296034725512585904386556669388903265738403259763983247633472128357317168420540678399623254764636595077080463636911933384398930889654720491925716318672499607669445201826242416674430760349315734475221073557091387618630953382561764891893360987045350007484455774264144895568735019641281760197399907857099714678003619496707236756154479308818516902922630115356065809571102261082932850505550357112284672107697999359454911632441200570819648341631452878630687993089257086113277800570622734770946461538820742804441252994230540672389653898484433895786818754126565480862457318150559513656953961857279286729816602888646222720950769206028323611913590596518210880967441555552843772865942920473594181643387414835277794526749282031725445994835064680957384441810598275263906750332926670525752396349415070405464870567842435265125399927397495158459263559837708745545558827100642877157274427149331162099279793814451854936888105922501767134680739560800548138985305694603617141682452652869897645916257664186984759337416496575610921340585693948433133613245371936256549544511494635981226079680763926404868190885358242818475180497400216294905331003406120759596196317527751306505271737165752899108375927436561120151611913076254399613051925406018212017994000986729819730987462667985321995354666036830058074877620889695215981513857468526325734882284437559812303234204870843261018515581893953797810711427859815458785341800979873445871441353467189493720258896689450924513159816904393361756)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3367308141019678125708655861765,114096775182,5174360963117194696409208404110017364249681936,2436534410725430145578361462803,416360263961302281967763655680169757893005662466794206843705368679,3410823282370031923874603601819970577199017934506023697335548335497335,3729330174547206270,302259497341747693687251125,3410823282371012813808573721553684390211936791874916042289591129350385,472846642585933,225993748123297664182642430146966593877,4269801720039973207,1916598574063458242582298936233043015180635,4558164054496518492,20771653705711036570010122649641312,4486062439458414948,302259497341730127272026498,3477132993998299523,3410823282370031852037046819426183641830971022600934564977888335372785,20528264790460131840080213330141684,302259497341767514961322486,5689230036481037665644133714637286984884625662036056859769702693085695]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 132338598789621365384391485223055671454280794182379766964732787147469767862624490710406260053527319837880217431754747038805021225506150563076757566483509545402848044730462173119029245264256672675890545002776116109435490136214153365530005046859179650337859783620160359601841583890738378559961753238898969280442740374323098536340750790778351308231546216070186857548105337234921321820408021449256726421922507007783240311363883856834749067134760025907798629128509653895354999469842541659501828047106034965012806017099431274012392174442646056287015923213709204951591692238611584395840911197895888798143319410220575320496625953925907848301957740461628746938800652283792482672331145733093132074454025886388103962600791391084803470166021585235815528825931923209220974078568193959399702187857401673302500274250868797203994073063519775763067043679496564748185626201357121344271929064781618706115756726063442242455274347599458233642054686954808807927087168437253496592365932978885909452255987377870804223247767462977861846519735870974939051591593443059905070333501810366017091302448971451452388167283346160045141198824649695138193506670891120649209588840868873914914915454804826890373121222213369930261762614576726998222281879996178973803712516053489744042630315059646260744524787853727576752580521229640275309460200374097012869272822765789873855515954381595310761813719715059471804246750161377359057233097653324450882157536785961546167496265826631767405033968484189308958614327736242023464541623387202115991243891708784066226105284932579295282449952922004754995407205000848671312630019661568208270056948658745332549466536148654051041153138621191030032361323239809351866942118751201752222134097580873940939002774378617419686385876606544330720771002756758753564150464193504053739612245300562817960438492216020552455746420875883115620298417821268878393757993315629229402444351765408591629710817213670719696333322451193972231499384584723733940662668559642587704742465032451450402112480724963956436310232406593338091418788086142761985381225050879600305973065048028856787786987085507912284257187134357122845431618130326496912509986361452425176880427899523818183775460088056139374478822622530231611501691628440986794622406662116397686860618045730116603169729706711997035479424318775524830762587531390404606218671659238046248280547065618617585810574332036070550892836683174931862918420872366312642036195244131519710615455013173979152235138212771474290731800612347719646182835289630119314482900390753714554152584503332833078062223837230245815593081538473505794944026821676193558803302163875336555943838149821763010098911722523538656700170536987591053961254494425222579314920639670169058543290176471572225192600346200405298184144814891928650033165892057435291073650725830531083516865330694961874527298244762415984939914278976195001806277503248017958648599547247313726721232602109)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2476109802223759482598521217570,20771653708129330787032541903135270,302259497341730101501993511,1020757329883428998073206974900524770460405942543065644,500954137036049498684588010755248139674163,11419337388782780924555013006094598384135021115,22717170354137377332263135310553660,186110175648617515027247293419416592960,4053664119340868163,1393964741804221002479084519859043618005574,696978715322035523773821349377396588552778,115706864203,3050424506805154581182138688076,3152895787706753614,112546777481662147083346864021991273999884108833362,302259497341747719458071165,416360263961185526984811761577785487310682886494332226071574225638,512428528083689,163513948826715592325604758328233829102,2535609513438380744113234322162,35274372424054317785843,35274372443847674569460,4053593748449207029,1377623212498373719080254356883194757391100,33588581533914097254983533853287166,28558900526089675608296530587427583,5397422866262004092265109251983708565042504448,85080409446566175637804836508893455105,4594223630059447043,4269832506096919300,231612120114239079951443528751530875620822703045148796591608974237038304174853,27747218134252147843847,265991427100954327112655625,308311653612226236653708042,19797890041791246993900453969011469,2079954478262363281442927649556,3723877190198438995841274094357,261155133526670056931205910,3733781919438559667073520116503,2535609513438380717723344642840,3477168185889268520,296222099457449857416766253,19878871016161662098754588254839610,460609592719251970575704998,696981374102783347463882910898697907348393,2179007819424666690570567656364,1334056433762129052774040854433851935499192,5397411969249352907061276239535308956682986437,4110191854149645906175587263430,3050424501049698372588841575372,15421757584352821811272789302481229766676130656538878463979751999566417949700354122731,51428270740486476262608708395785849092281267565750484852483071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5131252403481532170428789925678654907660543783696053270469392774319749345951110403108999295980281682380395470493031938532944890722062066307611318121658196017906315807757857509366763790718944254469815705523577300357508338937804998597185892484524131908869818468532065615971414531497141955151665418181721831107109653978411741387743214268368556605778850119403503859793888894901398761736111858010602441475240961519416062688926684166128861300063968812263281505797823336455432247419873898665707426113987497113301787589511647412569053276365789990542957867915568990180124628187897535587479305776053172054824610898112774026722500498321164283920946041560659380460610915029880245018449365408657773723414603790487022326488719304385563164166218694545264266449521210869585194051985680281400811684218445868176039201400766084187569713262810583866786380970254301262098978590003791515955086813307559253241973605290578469732616794969350887239662747842449149124449675336286360852321537512050081749961409492580806056281573513901623231309528596422660033659236411048333959754234806513393926701839454278912444871967736820082204214183203741627401016230864286559200055256338598890647916373710138737813284935592416800578443523270653535926135928650576806562861920302806848108088950079177841324855156416152408926979059178236340059062806765673646099825391066463943706832662089341581268728390637963528354258735654738779611008017129294793743588641845046221516810711832413107167764382916297664082107893364680970937319623528232407621159463411239998688024003325270815276003051893039351317648853579955660387045738994420126221368359871464120178015758532250739651549280724985890102943412415566671329666407190798052240889131325557647673351063732193814615110574590209133988258046115770453471077995794055278155563376576304106486268971657175130198569578432506491572551526071933697763824672923402389678752090186027975365395871994236239213563381342911584226667895091258279955238572603391848204737305331060384212139467845961491409511518689825181427824413950031693358160903721946396528338418091696798293944048723790171861242960189020799977084446232140743061966523896102812572390308148020704865525959645086560356845770003604085717017005841443588427631825283118129016877460199836553217856751959504327724408073046182867487781691852646549155807195747947293263135839418465299954894769393041415728321629637405851126299918592380897343121930408601065706080589805963550078451804375275415025407255591500440243084254942270892720776293786478268727807741434599605979511233157343713058717320941978552208481582759310839165366814483313574604065750231135552446615295642605664233649384366428332458897564716322668139373628581760288573593368782815022163313501689480075855372781641924513529272279347369328664966323477078265193491164032769733728624840396288014693513931617782158789346831043104733540624797084977266156661062216549621677495682419221050426382731527025122174136602513442990676514284)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [85080409446555289696609179166680163405,2864621454982063182,696981374102832885625458337764288428254317,696981374021653717518251031100181190550641,2535609509748563508813944890482,4594166460012504179,85080734133502651802055275002784916597,5709649635920062280552764076766525960737662075,733405280514872101626728885879901806649103923441935703,85080409327713050205361769213288129882,2535609513438380735317409572190,2525703575124848464879370052965,11374757678449827597987995925163674898116814241,763347065942240739913346668974536561639179691322451395,51227354433116865446421576539489835003997253865608557932520939,265995560126508718927521262,28162535929707207224224645015067582309900497545751685569960813985444537855]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 239859146155832942568807514572911981064414745896901688884193206974296045949749143455416710578753517656902939889299180242959259302975039057380994441549982317754064097074678173742903660081640247513143010042850034975803758446985279662764383436677568463489901310658415332464902034054994509412390032235581561062741177482066280579757668523700935759512911589457746903343373350642116084005948579179093195121045387429734012874380391470546057120955524722565047129585578936628446071513409584956350309721218027195055006354619250375544027123929221353364222378802085179957018369688273352437150290064727900718047096898465422322771103576054732947051725084632777186708417684403560294454563971435730822981652401193172244814906965828439761885265137016976338352063074929697794437415711089646515961064566109094380320455818416464625106441266301145568037850733074685266255410230421310212853359542951949909124147403130257932258684349777572505033173534964250640484578370238455790211481154442015706103700946697667211510463911963421469585765179774385871478051153310855254747342902162342926738249967377287288809269438621874488860108879571516096096156943006958865498200008516592956850393050886373432348190878206396949097544257414038442532041988522944247650558685218092463797795085111712127873679399795270188412577867354998285419963440107870682926596579541848651610149236701076524644639854361776073394445077535294442521552983492996333149857889501955504214848594799589426173862519002846776135566300647280692560086964500495603620641546060884456600511513177630771996256750380121371280471456258515856357926489218087581757836714433443455913336079094667097792803389715133564286887144505211417887758277480294029603650953905167674578739167809541917101240842779972331865438975703522843456431401097110948823158217316245278030378165495584117436762400125701095601841146572515584281216070843447699616549594255225295633190475002926691984112441202237554450923272417826347501318950142802903877195984391502989336783817758526004712399291668682232384946631746011506123686420418550424007200423484047763952727391478111148388047021058364327351684658640986414055657414523956150296825073312749421481571956767411308251881978812122035388630501968483448903876959558159260056786361030912186912916930785070046401473466389980203396067210797362229902565437235865653008175613812748169784774272438940005933697652819614673094492962572261387448645454724735802696747766403246617324769562424777149285112456169585002754590785831620473267004398694266152222781949689304165442547075559330794260812651409741724320800108850159389617638652544222106083006580972319728097496997380890394114041655624069874164943666848449357241495462768596828198325296600971956841853568012682483746065314353664986756369692850261739088680369919120783395073513380644493442691750398377167700524)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [308313424697795897379825249,295012731618618159744034402,3377255186353266526451082471220,2535609513881156660471224084280,305891440393341992135468864,3723878398533872664346716022702,309520579431803472500271024,37635916048028336596915,51227354376243619825158435902015814114195330297039739335092148,3260969004756772789,37635663806857926158263,37635807867068273141688,1393966071762452872272037522319671197083585,20771713134083672740419935598290883,1393966071762383533127007692584784856623047,2228553225847157128276899801032,295005647204103766478235594,2228553225847193157073919125452,1225160092468410973509402073984406895634384,10883988816976061729350993405046926068274898906,3763492480381300654496773187547,3405119383647627228,16772022499487229543104469770582475816322148319,4594166460012505056,127330230831247239947769744988414010315014090436735273036216076031095935432473046732384233,83086567334034467470276515978724124652,20771713135295107641551540827727856,1529994602086104729265390968916284338382839,93547479535958560869201202890858441952279188252671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16082280406575642922268406749810525056292573847495457264221917257360341561380674865987059701492355253163236642865370813709342208233013244339025723942837305279068442157122966593133161822544776794984142787826619176888761886352660239150157243982021340400021629988330585786627558833788348568069866320031115616108256346022775363815552020725249332458298489738344020099033746601236910156497804502132126158905999399219558789149154291174183485626664863055444845345918826402007903525479592071861070332058295483208678983817339840617700077461096820979698125755542269833906604222493378186182417143903140632881112540992905669369259359458447396757585796868686108103914730428154173292801202691644744756003599354270812324822662832473662653641568971271229882108642485523260856750755367564543250268053377132002175643457383132835497225420153667114686755330940873780988723263544519425608583508013421370321138180472998497657188843577680801693439009078426466877338286574641176564702606476898582744933729924493537061817163601643503632352271170535957302598161604932509670596879206094391034192407318355599002059055791119061744579129866102430900769142952033119153572164833579741351713304343758488937159366981741578497921796279559556693221622140367884329940251452253199803445743439756157742243139747321880725003990379612227724625821504158481379786990674051445049970772643596366392401695713428062693454513586388251692942864129930483245641218683883124878964635709611840161978724917571660757878077071224731982221439254136525677878147356369602875746449713409173417151128972377380573876838398684999355078104330093249576660333958139455663912811460177639317316136008229004267692803193883516970449385143012414428916426430982109834880435259040523411679353483511169803772052843515446889837677817114362845590163183331379060933186397543932654473056021544359534505345122782478092589330540895767576925505199234159567122806302628495019190709441270270787772172936180640783202555490294901089631431004409333035565167937488569607775151988976623682644275455943337172584570216633675384292420727422066270423020896135463929862126117156853655755238686617343339101043154062762930447540371326460037185303554102738328781058580405944685007816418777325859014909902780117167501867764636194883286817348742778444358039656359495024344872833205055973801886673201261372779328856744710879611622778212036421934572479732066064451237882947328254445563309720523980631380217110744494221569584578373688693273108127015520070446642196174302628324752686452577486778388275521993488288094710467798127600411215332482155301302581909794817935787614371698309194349161659891941827966921066865027914464738109428666116558998840001729854111707198101461506785645324549750418249966214486627669702046359499248329988606783045000146515692383658456934360973132624153243898428770200262060800730009473485416255999780315520644568279075027623539626832929144079198165995097032864829437)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [401548312415811247080607815261108685971093234690573345553757349923,1128513115656149547521669260328633063972963357056575648,275160580959274943604685319674408872110,5068891273817662316398268707093436846171802016532982515839997735184571,15543241068267374917143160691344924201001563559755666208271667996608850133428761667788,28272990831202523395654980737137973340011227217870069832442736729114683674,20771713129248412454085742837115175,2525686645587860659281306331450,2525686645587860679074663115067,1393966071437825365387176421834016080832972,308311358410295443220343245,27585225991437814761618774327339471,170161873994446093104884662605880502740,35569538438201992587743,3333000207026235874,295011697790203145453447653,20771713134085296324112199046670825,4594197233455868399,20771713134087657903736380098128369,231612340889211072862997637625813426657116851800811768518786092290999467780607]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 911362172172612458182458686394992767376736017094643223428809473308370678501382679032933574456533368434002068980568134280607421030439954817116274411701033489564996972477074094878291990061834947604648011838597874943487153801099649138774590946151780548948488446497378354981605107329522560144476548386239344442842418618652646845231050519787934092796201370521730922853913891648451483296688776403405443031200436099929364756876326526226409121017980655570490547772723312794061419700086039642708566047698024349599882929779187865094808487427594051155367289144038701040243059104154694102040742049865166556147960898662102454556965304973271594540055441012676145175476292384148742509833172856208990675898797386795092667148754592550640954293498750459661733628220781464097622658954252196285864243367496689834913659640464418236646255459594765514099195536669062792745649398917222892599857912416761944862201250962075578622316485618851166051696883858084781620045494518954505858919515780468706990732843557588551167751758083229289113504008136167712331457680251251525210383669647470585186087786882857577547740110978697398246042235318685529889554395464947866820253873158814565414416611793286689682526415528133899404809517224802907448056958399427597583091797168729708512547913050172768063804703527440437189767335898701386347178708173695419914994740525110606468638380431998613345549458503144023931522841292042686986028733035221615913008435377578365419843782816708139487164413713078240781841126382019446985070791869848536943488465556199649711627745189644438184049555487439749342549755042726362095080189781597835677663235903589931591470786820754736544986889006352544034819660878593567585190075461232917956787239604772941293837554738608837977752251719579365802078846828840011075231506560608258276923445307433571189556380706120489375609126556025613274771118683593272794774192991857986943818295920142948943536017273854078384612762085399804763618806399978514380231085326694049767316133200425062725848369631768838039197027011810611738063970065106142867340401215551794844699390133493342600067758270929082966966196852282602008032389864670250160308887673972923387413555606633985466698179644364261763838997190081153807183144774083322692173314970032153374335221703452779486583015280032113171575625644572045059246971630982215061956935305711119670245964913437696836921731478159938459092415710281248347910049540496538055886152252397598624310405157556375058819064889833141687008758614541082927972103257122260522531054941336083772694213027542210744401669660820755349795018347200112775286309063332862286113457544753675193468265524528831913753399343317514624379381243119011192436395792055195953455114703449909493446076792814747835496685070667447365924984939337504887264347261796388623616307112671189967960443850045633806554649840597384164069326127668585725385495937798896449246789864040496251544)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696981371668616879535610481117577068816905,11419370059213399892184681947863272733923813912,295011108016880720856885789,295010370147117771401079333,2535609512847940792173610347048,250569863037253999955964889059222497833,1361274370817997264504687130654354963311265,309520136169443359844510371,3405132584229153460,3333061792829811430,37635699906023689300713,3387244546008696476932430703338,28883300214535773545686455465159403,2254115479218380338013271559651699272362732,3367337157157936372267916503789,696981371668606973595673671415043409423087,3525801946881099906468215401200,3763488852275532122107911187185,309521760077484973330574072,421300393342020040936389953438038437385410439844981941934097836795,5517630546505467809750613888974501778757620863182349904637,2786624400043946248936208729233732600320792514713459454277053572815647975752182530,1225160092468569444342278578163607980780292,295012141214655439283825413,2416739460829880724130621467399,26713858069393739000586,28883389355891336869634971273407248,130939343416618824950044408346765568785,308309292032646025866488595,21842746550680366230296,3621195402294602521,327668424518428,261151591571659518334741277,538787542870817,20690543876752105810274801710050083,36602664210315654474533,299847991454552811915324199,265987294813891301225671464,2069037098021378679838237494041271326288685,85080734133488141592878647091749595951,34831632655246777527090,3405101791461583667,332092512807732,419648862644433228820461962445604489664965043568562865926685961018,51226667791294144717842703356708109830058242785496916853926718,272040188702045547884981055,10385792154261403776670171677895489,19797969280835569518417393873234756,295011698258590702987815749,3723878398533872701730648795985,230704402043743882996240450589004066569255338033839881575991691942336188001136,4594096082678393713,2416724952245188607386301279101,28162158444377326945432685461456198459958005286531897466211596657842596809,33208084960996975356888,230706168944738427943082436368204974109889376623922356217101101928873544002551,35569466310229545757688,15482451147753945633023139795094621523462330782905959492249565766348430767552513584127]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 118246681563487796280623110990943688641305549676545730484035634455258271252666549997971488204085350064409981005328251348083348258267220624865433467888492298852810691463727880954130099595216010096586386622237293054792448715028270981206517546870716082471527572205830170755036362067785914537238728470501876997258674891965707202658234686256401230819181095505229333180548913471478449157190623144258418241768901025398041213989862644273129126893442104876154567638273764555525759246884797701102756537321168039583795467378525908000270214687442161793360747621821312462389247694995538336552444531470482951125706845762739262568959557432239218179688787559101740293496434207249112670912360949959258739416866171686759359812315560140069312559904021591726395850773155940267221642288508817369031536477489587092659559895605715869501657345481178872296970191796752747409647596823100343198636374436003395067363421720751474543609744868251933199182526792809617662638063359409077833805362235646121802737015528436641884702929338660626969657573878884350576481198932787141441061317649247385913254599056893325055400340891313865979523342795263077593881857841546388772819504968588296442312447691887393611517955734758629477323970897205928674684941885914670054479472143355074239285363509420438983947960597363543323173269859339207173659044583866286266394988228448811316296827200528270337340413639204903265706782812004165463927154277049574233100974741145916035424640336520877259116679688306245125413588552336179896193222208008102254300085907015369241294753311364645726189620797666306101163153286146894398749250849527395061407727656214851401848897045447621137902958336469540920275607428114114446714453444971648754463622141254242190874644902491867108002230453924055028724534229615635838019810548748180144607449503016154272316142278456862041705086226148622688644449129097893986531779572181991590285331501617207031816460037125628803780687299097094144568387138469091863665798428195869262642313460945575416851812249505102795890799078057349035368693349906893684567841928668506400582385269420278136894355717265778080871216445229357511658978489444336575564690074600039057132547092882239144569978810720827287915812152708051434953301496223710130267316565573429173895638510402493594985028162951655398770250409666001084684632858756027757216927849944091932098499095189571704408130311481942484978051372441296181003811000558581507658793859473017307024235760554358801069888681126079586023875950348205330021055226638613227321115292994912743043590353180453130616010669304143819107245713987742578829873279019490209376856077187860734106637864945926952625063095802588777475609481782519720727386169944277800738233824949474311270632927510563708954126199085004356472080064277539333806227610322802729656958982067599512709413775317075371396233357361396788377622846484547379264982162822031431485392644042365605039174163376666494058681232546842386430629091537365583960271747083021311572718177518774757011079629079459158109212616941983169948570447748457276291955170734156132612755483927644590)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [419648862546344500388299882602976594056005733720126878060831452281,4594096082679311482,236971303337042981392002171,30506893262560675186602127021321340,30506893262560675186564740404751486,1181545458683631829659652038791913268489343,35434114176,464029343231105,464016995134594,36011575443127452576901,295006827147071980487453831,3909313615108517002,3909335605877943437,3909313611885718672,295010368921859365391838355,3909388382436469910,3909388382434503833,3909388385120890012,481642735676573,3909335605878336672,4017487970317315234,4017421996933459109,2720464469087759528,543190959205546,3909313615106944172,3909335605876370607,3549128999011888305,3549129003306855603,30108635455094245338293,30108635386924524416184,3549129003307248826,33618284510513744663096297175908620811985851362492,3693384928871460030,327677014584512,398123280267251174216655585771767942646773515637337283,538792912628933,538787543919815,464029343165640,538793987550409,4197618765568027852,4197618765567110351,3332927621004274896,3333035391398325458,3909388381899205843,3909388382436076757,3909388378676407511,295010370038993982719667416,295010370147111172987038937,261158675986180504375536858,309521317409705596817255643,538793986895069,3549056431244455136,4269685152475917539,538792913153253,4269929250501569767,4269685155698978026,4197601170159840493,19797929617176841428231210399313136,4197618762345884915,253900693057180352771140852,3404994012745968887,3404994012746493178,551988125052156,309521021829217316309445887,309521021829358071515524352,393660598136065,2792522055609625859,2792522055609691398,3404848873453006088,3404862071351160075,3404848875600489742,3404994012746755344,26861179837989486636308,340889142701333,2792563859868560662,2720464469087956248,2720363298985618715,280499716879306876570184991,297428516934245598341311776,3188794843964255522,14929438182671795784527610983099685,3404994014356581672,4629973125887438123,3404994014357368110,4629964329794415921,4629973128034921779,2900529283439930678,2900529283439537465,2900529283439996220,4630107279459364157,2900458905568947520,2900458905568554306,1584749446703605406305039691078,2900458905031945545,3332927624225500491,3332804475701964108,3404862067592539470,3188689285478362448,2436561009454662877050690350418,3404862069740023125,3333066162691517783,2416674169685748197033971166554,3333066177724296540,3333066162690600286,3332927624226418017,26612115992504192394536138495110499,3441027209422122340,4629977526081432935,3404862071350635882,3404994014357564781,3404862071351422320,2900529274313125235,2900384138241256822,2900458905568816504,2900529274312994171,2900659049165958524,4017487970315480447,2792522048093433218,4017551756753841539,2720464454055374214,2792359320372522377,1862040760768021310176846818701,3441027207811509646,3440890868369665425,4629977527156747668,4629977527157009814,4629977526083005849,4629977526082481564,4629977527155174815,4629977527156223394,4629977523933949348,4629977523934997926,4017487967631125928,543192569818537,543192570932650,551988661923244,543220756852141,3441027209423039920,222465965343991384744144305,261155133346521670568652210,261155133526670053709983155,295005647204031185825705396,295005647204097173703241141,27747218096864454389174,295005056800169633320152503,130083280787847178787715108692435880935307416841658,37783111678449780796859,309521317409705588227321276,229723652944902799149247933,309517479982482315373718974,309521907705524752689802687,309521907705524744099868096,309517775202445088764472769,309517775130387494726544834,37783219778036588031427,309521317301597208548683204,309521907741557939702279621,20771663611648759644268030440975815,309521907741557948292214216,309513052187373504032681417,309513052259448690256653770,309513052259448694551621067,309513052259431098070609356,309512757039468324679855565,3404994008987872720,3981597727599242705,3404994011135356371,3404994011135880661,3405128185109556694,3405128180814589399,3404835679313472986,3404848875601014236,265991427100947726281354717,212794558642941571084332510,265991427100947728428838367,251482546378114711788465632,268409573888082164520529377,268409573888073368427507170,262354761052225871796809191,34831632582670418062824,30108635455098540699114,267204780931709796950388205,267204780931648221076172272,30108635455098540305906,552017923550707,552013628583412,552013628648949,4630252431102324214,552017923616247,285334240503034159461445112,4269929250501963257,4269929250499735035,4269929247280344573,516831403191806,4594197249561996799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 561136250900771918613499592781132290895062777225604075749279231105445611251533686062588064310711639918875651527689884121957296989144994829520910386774305964950817569653016640292052191546468843883350901528004980212991897570670677232805057249527166936816188533961070029290308154838594063876383581803744357842651780516702193294773702885763221138685036528287195961093436571829227826837387781935079158847878371593371095991880296939094734404356066707835748508024764550620126846991274587827886522207046163025810997312806099649686561923876457914249567078615363647390391554785481104393925081127814236516808530206698554627211625435905202689712125654388883346171556011686908549754321047414374196446985349058163901442935117681326041861196546294150576417243515142489495140595903865142027178074881553765154056964406621078939269952798433025945247668594192516088976219028649304127976545001016216467932864461516734410907864851888123650955151741919843352674759967681115438864404940981654492811668598340015934608884298095160833129937964914182593849757101983186019584055452163745249392008681015096244686280827277000416357808375533596030906620905825132165844517807220271695595951079386957499583218115427262520557495652315293292311979740300196464469498686230205394870069177247470235664444065292040167962046311026540233952845942407251909636397333665532353017747195112899067524943904537420598759337979160256498456090509447293280392459859943938652008461746919290066719661064529843593432714372063384277236603941625628684078998680507399182038827364334355676620036041499912443435199823532711410286210825235011509069268203023980261231849427239768582327595827049278818282735020099128574261837043423091221848996133346175307000412960933858329213268872208831434443748971749405037567260181413200233641049784540308082187787146102085572330060482559266861097204762544198455339390989256219923486496638581750397851658933673196809184105046441733332255340468438127930033189301851640220141614039787282580800702055670191041017747738952918093094861650742720752421480514899891823324251948547580843818242871633213531776201597201381078430745147646340536006823550570637339258121633781728517662019265962014925167121333842047599704494674719643626086355740858222668017716841144811604623332389848411547727601931164267700281502794589042676672357341373653736941793552960444127712854375625409787856539340030371161806143612381421338287817658892913083232824567516240514110335684858457888411889019730427377623931294998652928956075995554734133204023172402914683013486239133135405982269158950178158101456826369308931012305364056416597342805911338799122691533006029531435429107825588589419447064523187151546873487655299449313354096025565527649440867443051849435025472859357275142733484383688329758261104671658106929950025338528450058023033935890831258297067418228446064127128233351941669093628988924075132608421508341997517993669415640015808075195990659604360792610150469198047726236188029119930648339039411532680475497451232274488921188619444756309711270414178459731531788815047034474545512573187075916878989172530559082041356468405529051216310307961069365685235305405652846895192851403954135002808551417240457887350521462862206877168352038782192433864457351586935067391912055623187462318349036158669008387553827230499244101320246579907280609805127177323363271610072643986500363783170494761891339442214555715356556713271434500661702589855381170685552067286498501520809785926059916607978889665796531901704936210544345194455920404507513194644598460864265105180438650857492768065552522766667910880)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4305958048057798144,4233759698275675649,4269658764196851204,4630221644776746501,4269863279804296711,4269685155697143305,4269863276582678027,4269863279802068493,4269788524017233422,286545526587043738820193810,4269788517574782483,4269775323435249172,286549955228785302861950487,286549955228758911361658394,4305962459794517531,3188794838594629150,2540322667446677023,2540322671741644321,3188794843963338275,2179001769039697793960267755046,2468265085219909160,3765255598414245419,3765220414042156589,2900529274312732208,3765255604856696371,2139341748600321390945778544183,2900384138240994874,2900458905031683645,24794892168196845514304,24794892297952102755906,24794892297952102493764,24795396701117885099590,24795396701105000197704,24795396632935279275595,223678138114639618760289870,223678138114762767283826257,223678138114762767284743764,281713661005989285024935511,280502669871779273676959320,309520136601859309996355161,251482546053851139497537114,251482546378114710714723931,280502669871783671723470428,2540322671742037597,3693261792425684574,3693261768534928992,30107626648766975487586,2540126954376932965,30107626648766975094375,223678138114762764062600810,280502669871783687829597803,280502669691635288582139500,280501489100014571170836077,268413411711666180753927790,297427631382417280946876015,297428516934219210062245488,297428516826132819005353585,481642737184370,3981663682461052532,3981663689977638518,3981663682459217528,3981663689977245306,3981663689975410300,3945494130235158142,481642735611519,3945494137751416449,4017692487531310723,4017692479478247045,4017692487533145735,4017692476793892489,268409573888082166668013194,268409573779986977370615435,302259497161586142177209996,285332469507516692287598221,281713661005971689616748176,281713661005989285024018067,4143764709392559764,4215875087505731221,34386910944130993794713,4143764709393018522,288967807336567047101918876,214005550966207418919857823,33945342142012089970337,288967807336567059718844066,269622632606972250365341349,309520136673969689182351014,309520136673916904034283175,302267762383909433500446376,3711348761386593961,2576369085911150250,3152834207538491052,3729294959841914541,4017542958513335982,2416686261009979831313793167024,3188924607005863601,2416695927988831702742238637746,1916593254474117787731016725012141701082804,267204780931709796948553399,228505427822291087000514236,19797870205722967851824703669186238,30506893262559937046592414670401216,262354761052225875018034885,262351219097215336421568202,538793986371275,3981454772028714701,3981632903649832655,4629973128036495058,4630239236962791123,3981454775249940180,3981454775251775191,538793985322712,262354761052225875019607773,262354761052221473750298338,262354760872077488655478503,538792911580905,538783247904490,4630239227298983659,4414040056906133228,4414004872534044397,327677015371503,327677014454001,327661982068467,393665163964148,340888605830901,3981659298641620726,464033908141815,3981632903651667705,3981393199377559291,267204779508510738827095807,3981632892912414465,3981646117386989314,3981659301863239427,4630186457182514948,3981632903652060934,3981632896133639944,4017696910007611145,4630190858450251530,4017696894975225611,3981632896135474957,4630186444297613070,3909584125302157071,3909309213839208210,30506893262559937262784987995090708,3909335605341073175,3909562118963474200,3909388385120825115,3909388385120431902,3909388381897633569,233961733657485314798940380381366464291,3981659314748141348,4629946733313404711,4629973121592471337,4629977519638982444,4629964329795465007,4629964325499449138,4629973125888487221,4629973128035970870,3909335605339500344,3909335602118274874,3909388385118859069,4630177661089492798,3765255604858531649,3765464512067809091,3765460114021297989,4017688098882203462,3765460118317051720,3765460114019462986,4197726519855427404,4197862859297271630,4269924863460912975,4630212847609851728,4197862857149394770,4197862859296878420,4197726517707550550,4197854075283451735,4197832090420260696,4197792495115186009,4197862857148477275,4197862859295960925,4197726519854116703,4630212839019917152,4197788097068674913,4197788104585785186,4305953663701495651,4450068853925097316,543207871754085,543207871950694,4450033669553008487,543220755541864,4630243625345494889,543220756655978,310712384565024142766681967,310712679785004512639496052,310712679712929322119507833,310712679785004508343480190,310712679784986916157435779,3909531332636323716,4630177654647828357,3909531339078774662,3332995813542211463,249909873458461736281574923807824293769,3333035391397408651,3333066177723903885,3333035376365023119,3333035391398719377,3333035376365940627,3405128181887938452,4630116081994837909,3909531336394420118,4630107283754332055,4630120480041349016,265991427100934532141821849,265991426992848141084929946,285334240503047353600978843,285334240394947768404553628,2476107382894164710101504372640,2900529273776123809,2900529283439800226,3333052994590617507,2900379739120742310,2900384137167253417,2900458903957942188,3441156977833553837,3441104198589951918,3296967002833039280,3296966987800653746,2468265085220171699,2468130931916418998,3333066177722986424,3693384924576100282,393660597940155,3333057393710477244,402469307428797,402469307625406,309520136673969680592416703,287759176700890805498818496,309519841453954130643529665,508035310170050,302267467199971058545209283,37783183744840985620420,3188911412866330565,2972668238117613510,3044796222642991047,3044796200899719112,2972668251002777546,3044796222643253195,3044796213784883149,2972595670350180303,4215751927169200080,288967807336567059718385617,3333066159469375443,3333035373143797716,252695900208876782455664599,3044734633616617433,3188920201175379931,3044734620731453405,3188920201174724575,3188920188288905185,3188920188289822691,3765464505623523301,3765442532841107430,3765464512065974248,4305900887143362537,3765464516360941547,4305953672291430380,4017688111767105517,4305962468384452590,4017666091199180784,4017666091201015794,4017688109082423283,4017630921591042036,4017666099254079478,4017666099254407160,4017666088514826234,4017666099252244476,3585298547746287613,144901511452565903712549018749294817279]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 33581346535253465334169917205422835793121487097340988565975080174900684310139532599208402133809558658705139271413968548416189854019000005310570461136971534418478844135692104432861386182152432808241278294294969100090787757867965817374666467273729983613166566064418557157116465258872531588057614528308764563520370555746162593721096369415133944105126079910492361375179090455911198824741537837487606330222197683588404003336180185212307606044977935736057503851682752001744913971463571652386324490186784987378927469181640620554331430170288343775116155421964942980626986566477037104063367104309337070612015074355843226634233803314951710924337587583218829982824178422513759101206300535005780837096418502239224945062025514094874542949222952413487760083354239876954646747072222532551571791105580653551173122522253173079720565411858501226484094549607834437602137159962340456644773187842535753878739164777994675569673173138914767890865981110004007209178570231942065812810817655897489288392325274426056363014165469958429614898911102376223927653114039147366839636253560044159542454892027153905668516019389546255350806446447739678564325079311548392283824585553150928320019829549911649841336564050017189555556066372077153270011913755436231965385377124552813261987540881823015314559157675207245427704897873073800958792279487073527823257884181233954771363589775346338711970921344968433494445158804850586706412893850419344434102631089963565708309004387734971813089258747327782314670365057663943768443300821108934594483145205292336558099410529778210666076915322727603634683320347153715138958991691571052362308057674325013542181784774070959396196057501842186127067945277604840324262141996225630022092709692824818299007802506209699413440687711308525884485297721744675983494107631037889468541595757093469298521319645804814453218848475774434226479056377097401666132169790667658644896218183262830560083012107610725627535902836718247201905035516151997890859004117298300543730959491573250533042751426866682662042976662065839259993861379086875531006609983144645592263433019384612718666663827708322491164766719167228348257466423750362232425671143047917372165373423115103476044296050390013286827776019749944475627086797720840791806013353342937809513441938553364148271358327415816055902164039569522727043073850285978561306029727279645923142881873391832764517860798924395017451271994996124430037586878899822841892780594396374872366749486453825809869594073599106202498626877504760971974073735940010557245421330703188937335087046873654522242488400445215993919383683588538099871219855139341462141533451417380424984591776383220635862160794952439742610779391030259453140487016616738098142415127504959302634321916603010210532224206638710030783318295082444461225869356375204578070352610207695056180363288799720049633618513232885130035206569941911886163743016182334522105047432733802880955003438383843007536844480190579942817045953483352221050146685575574959021317758165768402286111052203223124663978422181961838467314093282825446352641998811881338012885185335224039895609217710792609627694098736842487244493340259034728743385713582052021695343522256619757289596832578681931887204085512930596801854440086132614916346548367146816325629982042497032481283906600612031221106188388168851172126025419754615281670041976583021766703834914629868725827346163021972034335093758692260423913101032037619797368606112309842534378295187111278411122755814033745867001272140691328186546191635809864341942792346076593457462773076912361976356875881088140080567454565408550832567251942555803820396394119999819659067616682338478773004253733984862811300316694385267697671013556651094673407497233914263399790052635424794382278010085833001085240947744789963728276380463786939324854584350450411004015201109996483118278113705060662092367642811207485786932728628407205244655923132180700091790782730763956987216249556987738950798688253)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [144901349133823219849134191889670352897,3188933395314913283,3441156982128521220,3188933382428438534,3188924613448314887,3188933382429356041,3441152570391801867,3441152570390687757,3441152553747689487,3441152552137076753,3729418120178446355,4161763684406013973,4161781306925723670,35274102256442300444695,3441134978205757465,3441134978204643355,3441134961561645085,3441134978205560863,3441134961562562593,3441134959951032355,4305949251964776485,4305958076243521574,4305958061211136039,4305826106662465576,4305896475406643242,215211524550189711525490734,2436561007091750084027724607538,278081128469113808173674549,297427630913880183925649463,288960574339203587943444539,309521021829217316309971006,309521021829217317921042497,2139411874859382312565744087107,227302258882196275537260614,261155132968157723046752327,279293744088092273029689417,34388009956585591943243,20284826289905448847676945359843405,222468621639056402794033232,227299897410698060177748052,227304324917506126621847639,15416216021622506637667300021317727,253896560878381844193488993,253896560878381844193488996,253896560878381844193554535,295012731402221048802193514,261153657138559822728278126,309521022027578026697699440,297429992673582371053252723,170155463524823686767427400600671006839,215210638998255837792579707,222468621639056406016045182,2139341748600753815682359767170,261155132806010540784627846,2139339328978659500904604512394,261148049256180663871877262,143569605772624238988365413941470867602,280502668286327467560153238,166828499292906827820227497280958902423,2139339328387931393361793921180,24352170440183073255582,2792522055609626784,170160981231656687144048347234068344995,261158971134057100184596644,155969288980203687767847079,261158970233207414619779242,2139414284445511014554293711022,2139414284445529079530338070703,2416724939404651450613618487473,227305210361248067991777460,261149820359863701973774520,261156904197888751336829115,14929438187508089520926071361908926,33945288105393228624064,2535596211121753634608466636995,1393962747637560196879402538445858148462790,1333970688738635159968650272878665302749385,733358141690244285820240136669079572591065268839100619,19878029173412437942420289149645004,295009779653006064391696590,43390417077189467017988652628551566175959278884072334557589713,390028974789345031892624128690892365852098195925982005187051925715,267204928253599367701541078,11017771450274985278380591025676108563549434073,261146278386880552751476956,32470161141624292913374,295010370038774063212277985,170159033932141251440337205470414123236,28041321078955369509096,287757109908769475543445739,20771623968550035493797628031807725,2535598631334360073257549312239,2535603468218824695829374120176,20771663611648611601989458031816946,37767555982359567362163712423993526874970396702986814987284729,3114405127674107891740769392948395734864376407539535425790,261146573588835516111663363,193440528647535644902174984,295010368723722972020093195,170161468177813165923924059079623651599,288967954964510066754924816,1393954106114065040293544507804626042171668,2367204931050850553443844567317,35273904049691459268886,2900529283439997208,3441027209423040794,295010370146974803480031516,20771544684763355480449786313716004,2139382852079269301783479726376,2476109802223452991498623004971,309517774391616823043764526,2079954477524385385892320915761,231611788749496740767922537157084022435921059801378068193074156180714935431475,20771663609228546569633141534503221,34536322565486465265975,34536232504485276037433,11419342826653051267887532238575831983011672386,297429992673586770173768005,709457110850014017378176800633736704932205871294460245,2347304792507642404501835002203,34977260795473318555997,1290433157317732867077861960576318361448799,2178967919116730649118830899555,2900458905568555365,4522067079435596134,34684058707055683252586,3441134961562562923,2535552680641041085551484875119,2535552680641041085551486447987,309520136169463166354862452,2139382852079341359376980783479,4017487970315481465,265991427100947724402307450,106348949735820329192693754849093497217,2436527156282906741717714350470,2900529283439997320,1916577303738099044098046678018667691585929,2900529274312995211,1393962748205616195613820747478534190674319,4449939106989617552,265990098719082874792456597,20771623995146403237001125813039512,20771663582629964478425108410544538,309521021757291681923477915,2535603467923100116571523133854,295005055701117575633973670,2198842661361722366229431202218,20771604179638571621174652308566445,163513948826649093879038051512513999280,4017487970315481522,309517479477901026290971063,2535523666421370264075031687611,295012729672812405223928258,284125609867331494414266821,309517479982480116350464454,11419310151569971976482688010827401681598788041,275392217611090739038869688081699613559928306182762954,4269801719767413195,3440890868369666508,35273453658931121893838,309516888839801699788665297,421292557091222126446093118518745236885381296844595336378801598932,5296591965764708759161134178995356397466911731837789909463,2786616250902425889251719522988115461275868194815897963281043966662580176488608217,1176138162442231762207648442828957793661404,24351954225629182439901,281707020430324315832627680,2069015164136825735363048723402710308237793,261155133094205713235587556,19797969277208054009418049148826087,43390416993379654421007784063507609800915242398891361557688810,3441027209422123500,2416724952243531265129094722029,32322586938345965367792,33945288105411483808242,3441027209423041012,15543241090886109733218807111249470782699712826779583784071610729999513607760012784127]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 82255333663538277035444416903867430742789182015626834353583431970320759041782849726329090380617101456139542399270022623911762138373625628179303322254156650714640515046986143796802740958059980216217198996027056300156902156288010717323515117681711792088385650957789589570967580359449418443251289209971876475712751532056321633845462373257117296237940301419458086317124026780022706580077709645753906768083408523359590360625542047833770138597564770620634086411884257340998644106869889235372581175429009739383115512853156316573800900222599332711837575644146162222549566629079917956955942473114475527835733101631117602047684172237810838491004803119545673619644812391268335721987253877352938791360226278638374523630434533812281806134382174069153716382221885747830692304434251522292656903426616894537874610166388045593676977132294889092093819705152469032627985739501963931327509969581473877898457485809334168404021161538302228806413229385227927576472261691644854047302191397934653108842378900576717248911240019596603540791322257095399286919506556131305735351301443300682198086068548906322457269481376932535952896617680210548902609443419577050030030086893660127058373300119224442653558930677763422952324160480589426795326220791040529426436297142726432740488085521702581043033121522915247273697888118742766226611841143139983329999754013377266576879898381998273210020212243362885898801015039285989779562331503315293349692738679180624958755204544845557943955020673766414767026822243487105397061485402489198973989352765964906099380109110891587969983453562442625514735984291614194215390781811670409562636434723502068783397439190638121553705928973094763931217690857973561205757645290059114665877305103380309948746251579958899367621441225162279758876218285734977276575930456409118814544421488796800401993926706836617293907740409324666437625477992506370243873832052638701890000601323245628482757087409637232065211864300971957122775249049996288427843502502631155032755253370320249607477980307786219510473690029987124887941732991425391962268759588739165576461691285498122606959340660080531304493877640480781753427055287358430978950100859425951352135700671222139069850445662376505558409772780516853991065998455908772951766170937337688919760413609135138395346474558031581342218234003951832085787868324803920406727625743321940357863946481102972537144228596991321376350016436269025752618768253398440364204002069974046001339636436492938209186878447065575480888520618690241831388780409902098209887736701544334887384533262441605329342634246028455478530642034686085684772134231939085642767551046191166224952258141881196493989840976456576776236243634031600129461634638143750621256941374131303835286445026528356075747637337127957526376946979338608333689564406986775246335283089428531872648724135738475581019637826271595728879320772284811280788448251546734921541680810727544096675667549905177721842631472179368108630362965073758730932900988641507367667675337220890043057447309659128359373173476137415808725152618478833730388729437010127001176619181438310313426616775557366698769511526109401126617751470974517598871222385505654041844841773841716083401725012228631720679777410854683299550632215051368675804795890302723402279324814013796497961024289537023126630074863992863311436154150449992819312757934086035234039268460595750521231686803285957432194976003258490174096152038323800127159788366298627458897468616070702279030526676544965127712045910332925)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [43390416993379655268436101607671289179272536759529098784944673,631589397821038929982185015689197857338690803782496802,332092513104419,340888605995556,83085188219319142924822189584050434749,287123064924724094276169424281807762112,297428516934113639766045380,233958488471912458624851263858265830173,281706577618392367849550666,25732689792307539703641282301015264309302338048054137061040305202331530161,20771524916416913422198791711765426,19148654818123022965204587353256885,1726891579626155012073625436676577124992753130379090807970385668714600613139592144,151275946439168501609433335517374969476940289455062,1125511554571938906509871372653246660087122610445104102,2535598631332954802822607352808,28558900509164714169729300489090025,83165321598590399109282201443012177821747502048393139880375282,684581323576842940913215292644395024283590436651045634708377187327]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3384822948980258996454344628240178344269796282295480454687136634730219631545393605811686607882670994731768876635771140365933368295937512870192829906629226468647766973602455231157131532112680671461825517380789972818148196894977164690307610980355805414208257828777107528223592121725032099595085112449680399052144730952768533960305530654045566664043327428705432205968973784843746242744191271166514933339228725419966344112592053472085290257963475355019836924545270324892402534137384314281418612317554859887187471855505169001914457439389051418589353269684897624304753891740325420291247709021495515163155751888443405183590915517794620458645093956111465685155238901523355778564161523429566947139951916478157033043558844520553839142684682043890899546154535168020374136459363114918878792764782441960923155084656991214793748084575200204851889943141503510479763435217783211621000209759319263807908878094205466828284034490985522874445103406578224947248461536992114060994546673941128363310079350250153138583896258099257786374157462560988711517444637368235983996841248817037016804261480271384351208523699867933831797396746804967030224961444525467493707310081249145430949468983736040527531936850970452895318353283342930022317233760761170061725529802409813703633990164456005860052504346533828199573731302457661831083492622723904221124074013218181258948539898254612997902805841627914185702668712919681483194980263340394197915948678554663704467190942124548792140966840612109484915459399802462509894781669583370152583856195289789922378395703854121249460726924052180820833402622245062833913221624994318671428692544295874055477883429537574314264934079008699338211315031295861410640080189503487549616694969613773438715906935604601623416193300920377695209585777722990434521750751678602870704866870375407474758611927347924629043706168275233786775449870166902647589544017379381784232779765296636786588480592738235355244895306317744082454959384267189420554107124813710057094331900351606936743991794495132408698605931565555657438485638674990193162000658682214918126220917975652821681287748857582360766828463886905200849135885105588890312307610440727980853858564765261817153129648207295247580385787418785626825343736215127363025389537395348780850143563523306864992375955511472078826874113316375894045883458284952083891388594219800523890686507175598884315752457948572830828158236090516963053536092326894257581554610628900399575403181241364962232035523765588292581332679364103823745820862518062921823820181028514232250958072502452378531967600786494427982569397081709583906227164291404737998914212095458278484152045028179603908188184361285372752386673343374857794931872142974348482640158176637170253011756046824624645251222694584209772522448146512320321964117872529388838632171343571983796817657413852805507210876200385737867529635754191473162217703650128649202476880)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2416744296533735573023362299073,3723878399419406515654096598336,3141197484412541467729648718385652381506633062506608527959020020315547,2297877871589615669211180840348,2079954476638653215677201790365,83164831188053105138505927034417794559520295452037753188562374,28558900509164714133691718383449543,13418076344950629332318965439669302656734468829111900529885151868427641120917585016271,628653451958045754033700989425182595773147213514265453644674250209,8211161765694236952355780152341746220276770287105778572817190265054454579418085534150081752184319]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 335892922947312541432711622001895905930738167523420785342906469921324521069023833074428409853778890783994932893463336372551871742523212382728021880808933878336278869500560640611989256399177041354932007598416027570607217754465778031979923353303686062756422986364955500428866118820932513653462887589249897615793425187605535539468018805648336328524528785684453103014397403812328636091587972118018443656586115016181176769558731300979019218071426633461465119914009304313447685443279030122985217922539387676457125292684031294501656486934410109610691778140240167777436185383922035321031400577456987873079683182183736634972999966607378069332470863617339265781360283876095631448103044568373959878226008396748784667609152140785958377484042492982218302744440843966517698454748032399658310789902523165528309418923398836700352448825333485270218981639167835846419368979517000658563954842418873520966297501485399083254124822419619480542003896759148250307614749535633939001391058141365471621341254613493837085789110251244687017679729804849819135175223923610712196450467550160766785928383402546514315007921730976405612328639012880878871385876891385263575637847169283311486104986575526546892662694524134850106981412428504780573953588169675575576100473692666650373999438239564819660736835384816903070129050508929780114288777153874580993402021275182581772305384462986046165851737496796055803752940028473250649611166233865804870456690666532558899779058440198968935648548432488731782441524658899104076125554913880764226262978766798244327581242817788801707736914354230221894825721712241609680918007180451852353339511545787860834857813110967252777252934751408130924218744823912590254177185498964491266337258518793000490427581251166133459079316095286386627191347125837978164883179339171406308990558651850646365361248056407282447630994129894595284604826725354077111837552306820669464405563412314036043154554705582614838278104864367931403597971300016391582308038672708637010022538542866163665063906604621728025831464701861944614395830528481026434670061620839868019724741619243965574640467506778748208530683202404474567734028235423370705677296265082617101937267847932553251221788533635795440672569498122383307920367945125464781603442637388210703863718196642558512805575713203629792487311622059444689990224239313173258411989759975721793496448341952363801893457521024983812022369063428534756578108310587259069499915179776619878433810881724307628965277422795811237345813726614038027356298332640898384549243770705419986691024700506304083391806975379183090564236598418249892143383790891444026603791816100084314912013627892934456945755982857168787894617126929645225493232232584212707766298185394916015643240867868966366627545910430751596465215062749418434802701641033514829214906734053878051424183499104428937970001175940820615763562975006224361064230191188284432854967000956)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1637948778871414236089163518464949087875554397253664796314073875489898842038875676,3367337155829680722555200910878,766334739058591863637252520679912258530940036696651308,2535530923371389792445954537005,36454964027177931060784,696981374021505145368362236227499430131250,43392354223388849979724827573029365823215403334752502349936179,5026872750572312320090065102216901981150013644133647365685,2535528505667036074293286876726,28558900489821163078004112812979770,227302996751809671010334268,3723878398829110705291095979581,2535530924107241687664913036863,1257898213499792208667982181955,633895425486290583416289736260,10304702164991035805320445764056649,1862040760769246302469631129163,83086648750906405624236197271744296525,148219307322186890113778419954778912334,309521022117588448206272079,295012730825764712262678096,20771663611646397596335467165922897,253228318989209752806616308317693294167,227304325025605711818471001,215211524946524076824802907,2535528504486444589916928030300,2535528504485831964019036927581,2179001770810855669714056525406,2179001769039679858728206480991,267203747914057069894874721,2265004514635143648297930482963120938235494,696981374183962498649080618253984299857519,178940502614072778361288388,227304325025605710206940870,122302606976210525231227183333777127171,227304324917462142935250696,4305947072536491785,20771663611646398244932978344474382,2149291208982562845188321851152,223676071773181737152853804,2416686253778423729694073829166,696978714916476474264982386881187235280687,2256013046670055328761902614149112480787140633761465906997,93547078084425386124579238983620977641053162780473,5002556376946000352811540720803510617968274504895884703554,114633652035,297427631382437072156178245,1214212565989171578701367990889923564484423,85080409446566175342656931329540634440,696978713942881193163225410263440180164426,143571390723706983691033610798794291021,2476107376105762890976389379935,1862021415593724234675228915552,2476175091301586310109243389793,166173459780890634394043350048433977190,3733781915305984538622388877216,309521907561303985727092641,278081128271184132114954146,2979278173592447459323830356178909967090047202499326112950531492558809,2535528505667036210634339334106,5419556814913761577557957905693933529383617576574552651759,51428000841638843867341077071442099013603888666620277179168761,20365975771641299059039754670258172,1393958758249236345826536916216661356066815]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3352349136610708957381444494923924181160627822996166376202293870227242629376301125906935266165874081068061532441253461742041694551118272998873276618941857350298999457155731140805858485187366522308963958533436612842124425931325413827151736479649247096820189890200931753591635765874886214544227953491932132575244068288302092005272709498516310437020624673200292431975449731354161661355218150712399637215264815657637826019343168141434471881690415891371447845426107217472376462962589621644920986076541612690359850982863747410049756553337638469122221128792618130117930247886612743810598677590337269625331599423292919706106397566900135937678074641978670314241514788291590741947794308445993459452625271287386386131569337886894144058642379480685962728982983385256419794642111154603874328762374029836727091820326676623290074343949592386283220473071835366825086956673943045188834832634308155563013274071764292195468665360068414149630220372162627005066007525037516385244782995823992229680075991232153210843625552479725427119777240465245922598767273460457034286725072147780353448543046762175023980016949611834855414216524975576692543284543892026643535143202095033951033217076316713204169346024122328353125648027861933782560144336305104587319035119187850497414485917773189877807087537045737522482171243795952385757198524660452034283683731128862690093043607370546078355322099936739128587812512431476523792130030259181322436447529979746475155004823773326029839168502488062062921469300541177831490989149497953658097258443868671031745955737445168084133083363574770710794151144397145357243057232484360368164450518142120936008754472320771440592053530849418211912163566173748756666716672869378363769263767887292364908007795713592381991507257012678745910076783144235452344907686069020098802980968679117700806513948210601279182019688481069352529754590809642898333205238201292262657804990955183638863829350241688440633215782502271814590058598628999988920187887950937334700875150628379662210582518427260833817504103305400165917136731359345540059203079002369114064467350287074126215781572168351328645479979052437919528640652499129620660986077767894004353941136461524087850253469067929933963901713933061762742412318113091318102602219299032334509433520285553207594003754544427481664643110668204604501384353394820742526611394440468888596276069520952559647519138957780477454310677811189367502265878495144817041211628339817151474754238140820285355711733473222861287534275832680239485858643828021910567847029601961261244975863081892721259603494661033232793564039110813874169564604092006729316445011615242740013859470930589395518960384052870861013514760236931298966243229565517631143683566420868221806127696762347791007355296735899418573467755839025210657988537321421938905442916024360276222040078670110607137181994566342438693707750636955775514081902844071813043409570089390800892929386334274477961808332287372726778645295431757208866830198113589044604011800923068380374328799197957612356258834427541155902139687592454893043557498148460)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2535598632218290407782499497987,3397062224620361103849827088402,422943688629252575832200926762038011797516507572002069230580938784,2416744297862549735053052786724,261155131941134673973360865,309521906696472113339316450,26122913731888301881572,2416724941175538743136236746994,19482031767178800019704,227297536119247087384541434,282921259344760264836659451,263307447483565542388073959370629829809574333929068920279644354818,1465880602580131108274844875013,2535530924109241540995827775750,1053649150298885521412652913815288491067893018866235655,15416493375809273989673173392963848,77377746213712751279847695,2297853678904484611162687846673,16771336503528364846031643914741271408909498646,2354188551756715415034701118569339949460075079769623476511,207357680647324390980241884146523538168699546172450520081476499789,295009779274655323624323406,261155132914114527249054032,297427630913871382464182610,2069039090078490595482028491952406785702230,2256013046670055312427019530440521412934008920785698568568,212295199244043958668130327030108561335993056655818196835547625852,27155877354625513437568,233955243335930953367348563517127801220,33913100087572523981766689873869190,85080733846266708632088552369308711311,1862084287411306759111644625297,1725642294253685972130500154377782033269843658382877089886327582112149,1862084287410189730055487109527,1881862310573683169057360001433,81488440516912331826547758967668107009205654567326,282921554708838226303334817,80427056746302973590760540080161864106,10061025978741212257629338719533488,36453720791757076969916,8251972706159904779941908111781124901233637822,709452359586872241134230074073388288164591258030356962,14929051910315671976280786025200109,27747218061667197401582,1399324177317992033442748765508665617562111]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 89181420083517676687737299194685429320456572932244797803017235568974098288469369377157704916509918959103440068048884496167238167048279586978809177345675759859209145795080228096444205151909521592978141591001110526855991134407297317380761526484674227524977855964025684698390150495929282969317732783033856948456083794046672777656286880322453792681165408699607362207281947536490902283752101236318954958157243009814628571236384583664432208929658113136747466287698009974017913534393127428421751746376327295400075199330572943236487519890772082610441966123121444782544549844691596927769745205049079740341507165290078526560475618336443785777078386342271338409733195382955665484634874294753383120264407204520663264166978412406056364086984854667832001151930328131535829944275959069768318912223169309808610983553406717656971157475284187084929189665536542992310464357269671338888411983356885019838339612819211457637606456447965966439367505152073480552464425949764947373948814355902055348159188164252651005235701694010594790036124752361927463751446252968308505347244727231854615689005018157578534329705683081612372957681195778867432964822191266033384546808972991159191566392583330527141171643854496147229746292918645478143360469121385319249008286670252474009029494181404333518037197226767106138303114533349276699387575389131905572188747156189036237413337481447332888889917270419435222563823200976803918168575594863497670970139616931464279442743460115331341446475065887246996914518903361070099529952349279215871665437131659101784912543223623747747760314147585624677723431389377571711820338531186390432871024826451767843689298599370577766051039043927599928749236886985546592437648875755438681963868139637539407372162204104541414082211115546041774940498593117046308095581831285990585854404954118547441248477705294643054253379285649024123833208247521053514038329482362697395349071293873920974362436909516874172518904026949781257467395830904667430482071777352196109414019735072197096948150149207599356915618884348412888583441463987053363129706066883130606581547603581521475979629272289606441181103677787335061231092817426450926618160437058906838943393395145830775930397344926362629905487179246469835877009578708932442095194240630742746054517881394533565759997505942712690575820401849269053604457964059283305788110103267411190134508073032104679924487367121168698729240955041352001406265165504379802903449528486233041980796048111315819793626298459746469575178374545812727961203957009664042534229639733667835662426922355373124347163477467548241624641925717773171904091725970125555570844259214128685927794176773046194672090197843163923904994315008753784508344327378729566964598550643284161103400739064357923564860148954768919940418514773558942416689010189230760045563933014337699723138948683103444604587355688026779508929714812941770348180301095533269046373342417888154963248458286239139467385691766894025965600699342393100300634386966913928690353682944216360407533718861146747757930586567581407768785756)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2367161405736433252528250468925,30506011840789780536712614140754524,309521317247553995839912558,658863765047480833564429114803056401857140,1290506929471498934744806764433229389150851,309521907597321788165470853,1677034467512700373543152785162905922910873,27586226269962689858565979925822121,236611995357477056886263443175060716258,170160007675944926353579140730567703278,381794220855198418238048993515258925114918538067449503148145523481,35080143095884758848240682937182498708325791218514,10393154581407842615727195367982233233156127578,227305210901653616742775644,5713517564616343294977154217996319938463888192492857244538,2297761800542049828148806171547,309521317193286483294436253,28558900489821163023976310447586206,25111349635327494569707596086316201566455737332885559364336590,5688997635963381184741064809859092752299273921429341223901,8251972704830270848738650541472343243308710892,694479276606012826699889041963021801835941771682298864,15543070586116829103687834405502460883689477758567247740783083782126861707721849846783]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2624910314241668063959431591116126384545608307638555390981644833926811693569383849358820377128844632194248342320179717152109791932306096641849582769399832877531398363546720757098073952979042926532294272609726389159243146150201659955409924438245055371366509105166543966586722735187253586721792516063630594445243609418573135371307675415018379830440041247094002176559646994349134552028134137430329483879208870435105903678354143792411712980456307988650706562004884261941676870955976344133036543368989052166788301003232983035547576471930552111773144201055001097779395911361783625785281132814859171639486227015990777857896042371868631753402539332627819028445871719856010220600938696340173667292016657037675339491932855264308622450283462693208217401436865017364464237573471388970569499354096971155682875584133481790563692682539644776079716147826197759684097973086542613162436383756635674049952133158396024673948922974141985167834677672750826362665616183261932384242543060562889971605471854298605326321297942247138502878241817160528015140459886407268519620238893284271580840002331561932975334660072514138718718306711687944478721112863434690112578532582713877586108864752352334121797166550738889469319498347416291251684720554853091637293285634963277246486370549745039518050691406395018616252891320039351395449034551857240235714837439577358505314804128453421163126578424310251153447031174407858977528274382695534376123472646789197085389566651110827125726215841081171971281183148248333204738012514314735068805060168821829535543710409463666574520039340043953798713963302108157026134648293060294872116192507637702863419907898652162315931239269633782616959666634035038509388446946739577500604557789857446516044296929203211371947244750580455007415171229346303119545675389091640537258400802357173781803972614550145410656200781856810026794150110999765991623057875406759492098964154052026569196038384364710525775235302588238042950751727915722411071171500646047643630286939230555364372455958913501372285043521312303480850957609701801001462324359993052731300435015775191624692845222145462681839543042399917246581981624321115995379227871830037339835461521047881989118428032568016111382385342953986679736613709575605516492190244685473284911489288324092939636039547750364644905081493433401244542626896892720738581989873760491978956115992646525073745873703863895254372097940614027061921840729447846964604704996086539752514416404390927303890106691155341519408984627003007744937233984666752075670716104790116018902828685010966669268745572703153791096657731254559070546849823124928091270698916565143425043535149289638916415037274280507690289277850730901772800674286815883969542321534508993020187556648401669022921062899120026832774590353467707183888065164801200296570395723173824572099622643017596951518774363895158228386366647485159498042871471684894149246760992920493658225051145185887505453076735562791578)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451274714273353054623230753440887889137645728028091345291472158473229,28272923431328421174467999241594876082236859084304663799573547382009642002,34643504541972847946087474830392381,275159607076763946997125635692680592484,83086567383558113670699728135531576423,1393960087964307098277453822588628918385817,75733233000211975602542463181742552732088564229212354711698601,20771663541514236550072381660642479,170161467454786049934808116672653573302,20771663597138697861373962836720835,34536322565486463106248,309521907597427358463638729,170159196122080137613480484889288031472,411048357058066169668943090,3763492480676610742041685409011,1862147413749195516107245573081217633107196,178940502614059584221756678,20771663611641675229852597520710996,11151712076953426178616785884384918095436234143,11419310161540560920952526444180803385414958498,2535598632220308038011507195299,696978715322273232442685178436080498785701,4215745322583244198,680631866995914133150873128832839021378995,30830520495764186554722439661010357,36454765969963087642039,28964152526570973050110250131799480,2476148492572930182280358280633,29074789135630457388474,1393962748367875472442148667154574142258623,309521317301526822622412224,19797969284462346526698982211894721,298631539093010370434973122,34388009956583444463044,20771623995141681014752196869373381,10142403245063541571758180453596615,1197937505223938101509312914254782700895697,28558900489821162807697973338226130,261155132914114519732600276,19482031696802539781589,36961831102841367301777059964558789595203846012966485860400598,17526081796417994928203347501465049,2416724948111604731999782223323,44195406239110144059635347681106884406537834076636731010563549,2535523668783436422144662126046,2535586541190810320817108827615,18481356964022750305836446542066776750318613923980958402756065,1257898213499503969488221257187,2535569614457565370476894109156,2179025949326851566374631718374,24307292107970811510033874976426408309138675709819079830814189,1685195792033863409225694809100304390210655303548742496302222052572662,1584742191379025358923307433464,24307390202652301112871365850544066698461121163624771566026237,1584742190787900855433954868734,61869959291087190309177392686167988716238642926312405124890111]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 139798475003547929675563496546547881666232935694316115245434246278220773257973725112625277384911946642306897267068318406771028637233929469469240036649520601339962116718481657264432211186317717044674626746628810588632328268195115283738414570991934855094882927674418126632376202766714642768493693387690629877152776517081165772122065165457648395762890715916799047607311657419339565650684363225790905150385919017613086206967336457323545444559125362702290235755526579691334117933153068334926661245168377501571005158682523499058637973261491494699477282473527716178314085551514306940289764034891767137085970690383118973259588992493683631192739528954441596816384988085676775231812009339061738448118025478134586661033204181741876552960022949966097603834652490336904804954700143689461148324543689614374565752551416534662346496437320139538309409937264303662913156832149887428179866538684468669582563975485789402203199341570025110286317718033050623040922339795481455208029178389739549584807155251337563599419071691026243233835701271296991933135887752433652508505803401834345532053462383781675617863082025264773248781399874785686240254108184444932855805015442143470642206450651659053050233974720633896037947253773453139548144423071308869726448935229652364039536676438424843241011113384406023650830774383056321957281631719400788425935777290516877976615753233176654518886666308861599407188366929628236954311028605920298741585410806675853262712746622096958504479779072271064757817093439176795361777228726546398692185380417443718125129053635579420691845217250260312345276291601051446285999515904888880176922905206523315328936845711659611880984104989643061760077255557403096434041431600499710895340358643014920243838193348161361480093280223295131073891176650236666739349170379642428115697532669860133281100254227564181473367681181879448695530550485866664125572099877623094532872338475449702272299199221285316106257733085456374184262742637598031870629885445519851249279031034072389320750542090767944363897925234644337462715755161301983268443437285616461756599673533358330857156823896976748185196802774295221736363407659784131254398732632850909809379906016971125383921386908266903485791249670718235890194618104312618066543046154694190193122884643441035304473505229351922839037708464996583129825545015708986211595725359962976333878406350497607088193057155933977192008099501220308102289463557935646044378857281742325774970771280610807678525828413100683741493897703404760491687127284334494692447904400140445031235677146822101165270948308592435566010079398501881089001096709354784828758121702220427925887763948073597051706081976800758818778079451292181850655643408085636641277826404441599377511681234111921256840171632016904107119706067723933770787784776172041215107005450135102431145879868777706187242329733850219783423152933874681457280351904891278050880303984203730517750531684465565600641974948869258746674380264439818024317432724129347828301869206237804790999499727042656031782703828706176830288425733354217212558670522296258576941431405766901920)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [24307194019266134057301348984291898685873557530322931273973288,2060145019929353439854069300815,24307194019275268531748541609855027392309364954729554603687627,285335421148453955318234839,1938453072505124126963317885601132298518232,3783443383182509027734415425269,460614315662265965831896835,2535598632220019807639113580292,19960030355466986186761991059455752,2535523668635592042461983686438,9342829212262023143661583951001969869589223077163918016302,2535598623364970281461831843704,30830520495764186554687263879348089,25110662966566745363730100618433945300243200905532405258272643,170159196122078928687156436324649287588,196318023174793179507608459310417399679413036511207636696813675535099389951968,1393922865928957491712750986820302322745324,170159196300359219305725800727160963056,766327065371738895783216684536228307538451617077018612,309520135845074231213637621,15543159563301421940542005101741459562894931930680910948747758313016437990479375155199]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1748457893197235750062367230092519189474599757771351699820013819170913190457730871454661018583942688411831839088766612556601024522540154233808096589530393314842318688509832980088386261507285655995485204275382733768309736510061496136674254048832232121629345172650808548496169156741521442945088948582902024082204931863680265602574418360501515493263492744634605671674006017551822158547061395253658774666245798609278837330406073997962379833863401880309582680197789256957488146517721095947924820574863623747049393355329687672283470261039785379639336693687950721586194571996973506938929101028005098439024295594000309736756148263982331922452522404095799451620437121798901129395552915850451816148112291754880155234000280544459386387059244660371589330407628192314591018793459916483309510551375821819199102808793020891577300306974675272686495616328333471958626538885018375182023170008595645853538876784317612959906639619469447926537731114844441125713798386044365052076754293944197805223354344290261332487615255484374283669035843787859089318715283773295439950402854005456695730704652358818505029856004147810496823184899637524724836239160380978365592730539032700265912644341816660672250070149767910631902452933433119349822547554107918872520231340584404613892485959743448018750685334170547868827608872699030045735460131248649045813345398752591920719289456193980238016184526269718833212738267043185153800755063569952519760784889623399447773977070329302699720481863150936347677584158153143703801730072532012889386350305480258168575170250500396480074295274501982171958457579579757948300506219932541200577544600241265405842456066589334637444166791575538492352402270214496514715673273875368655883957745063179513484180601971593605535204489341633115999230952768153819504992736579302012105362161203263173091382943069611964401308609526719952531604198636073912503946832918387861514360722379934293647377481656112975870662001633703531871375476825313327097347316096445764059711829649381657163869679330137986786253979031494052940673363575829863262434568513182614754856275430528495218817249475213859553802139409667687883687706830133744704433712425524833055714227460361402675835567464880514032502479664518745365364614157311205926116744909977452355644939248967253783824037236866742082650355643853708619705609920906557828532992480188462761704477849869286141342559384285816206347228255112992118194570805235491821258542496447484502442507458825820172937541773931383700318549819454601097074722228910532934136513444660544840745074696274595142491052715798742418598351922210378243114814957610258247559500317383965610635603954108632845526727718349313691974034029025467999849920469532616673107177436528970490603400467846192768015754261059279253200963978114035473924734914629875381149389950162735987069677974858310340445304822490797124557206016656558285919708209065011663722280974626090071427995389849726165442165852895251766643778004429834357773977665952)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [37782931523471180513286,19960169128078940508553665413693498,1339510256959229231974047556741453926678587,212295199268563886956609139431116384219492511745504213027724345461,47264844178618233759455983253008850744150133041409560818757074944839270520,170159196122080137612975870623984697471,9679220397535906300379796911529086679696294020,696981374021416008849682349984063517507718,681263997393945868197520971679361543008152891573189566039910137992,730411027742252129627949273636943666026737393378050209,2494000773262456295784718572549916931193924307560381791008749886259363,343778085659769172329523009663679483548721187970842799303446194831124003700902,14929596681308932978015984126214363,76335589549566549297405889044357019713593262335067371366432992,5709671416650406979207696902906889940396294397,46773628239739663419834078960440030344765999005952,113091796346455391715278243061987238207373054988937061796961592457349728452866,1916577303737940581727798485243998382080294,357099600312830018666246427496163228657973267921259241002401939758,18824235340775347997534425465766197,265995558306801545015476549,2074446389159606294991357841660612915413326,19797771170528532677318195191365968,19797771156016109621097509833818450,19797929651026764449570996613693782,137396409470041825716845828321281601306563267215706,696981374021534855929305049270319038742877,2139398573428091102713608946047,2139382853850444941256790131103,17526081856871222749514195301319072,2297877869816926798284115689889,205712376957258716946495948376502000758136633733977353304471388624,696981374021416008845697781199944704377300,1371123090486494320817947840274396292159753451029829675161106892425342407590429152,5296687758795051841809182444337147830413737544231387316723,34805882647745877298273726734320117,2786641587932125072440105589059628180486977821383836013292422996539577612859097599]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 4394252658664623603751613563816158024830486489330137056227021405441447841283678529002929343215921844054759268341656891998335156616985830051530646783757303567586313601555336004555547973135073605502964112947840000054090757308353772722464262924176749971834746189526312033537708484575087778845122435805965580528624069760100187175185767041110895408903946856546734567617425315432643025299514555781123641873703629515623667862937659377355020600574939053722952075098685716097917456342448956655314908871728633792644354701678362880038073155440992523798316284777017003510830131444855773212605493028458321745607226735255285894009171467627410431405065837158081102496062038489054420545266189614016958209430123808140568977247661194756402003256793410998555731626836117352563961467106345178706123587373579369399385253561519515524318678250998241982817654718120233437551660450564607157835008258120898292421102650119183423941010247778584219856338016329711231356768895276528792396806959088124331263799915720509938188145285856186643294994449812049020683962862226456402349992278604471021560159067902831143588203351453858876060557036642307334153422621896716041713027135783501581168944519627116948194914656877323889603095091202750445823417658779725585958940825307528226787787094321557249478002508967457986259773587364458713793502636062566783216042428661180178808392624700112454748238020584824343228626703354050220985057448984528416740582392331498985317716620122752586031903527436702203732926083405534864746291805155918627876789255205499643554108793734167416547424634779364569853154403043168180025667834352706912435351448873456100539397354558919272203526686106448634396772669912966392670604648951562637667945901899585426621610548031075207075168566791962758369757601864703650843593378321372050624512921089104200103401340107449391793831944608060770944302633172117720529851652498477011071126793014725674966468638079784273230440391475244584816456633886889485609125641533238458485977099547983858565334357980872373632908941871865253379907816397136125595106153615478013254474511536510744642757187596162888966859701310828590549480607081788344315817235717407079936708320860199589571297969197339219136233838371442388142953123481365516252456995248385321830911555760031370062935479845085379175587650552531231771243665048755157153603631951667396519920674094827105742057149442373809692392879078811794822932461518078122038594805721808636735480124563600468912423291025704403350858011107416677451381257805930191516925512313267357795872753446530984007456366438727573195918887946558720739251642461205224463713058415280909152725780489614018058575944156893975383586447693285673360890987190463946822218830024376505463652727173102225252530461454883745507322270365239291808445488080418604999159437004710223730752880636602935639775337505986103555833559765681203423324982680505726992628760189547399667896047532615917631059246894041713013416396676310346788718594779689028567854251703255431306759845634093710020099360)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [19797771156017880778713777266508331,2139382853850444941245515842197,85080409327713050205361769213288432302,261155132445660990427251392,295005056259517751550952166,2139382853850444910459190264553,261158970233154638063092459,25111374128307518618114881218169076719585078772410655753782122,5661794506653171402133176036989312962936531900927272657892580421682047,309521021757291680311755648,309521021180690184077525889,196317581072060037199387991430294568934148333819037798178500042068772205773711,1808404685000944078419297342927763274050567884019522031052563710175543409582162834,42388365009856058952984241292279078079973869372307,5174360963117194696409209141979780315047674773,166464933065564456169571054786100512067303057615658565147608315075272110392236,20320426399605035564994890744169395965863884979545162079641237516404016052,15542952014116247660879115455392184497337386509045162819012054169368569843990156166084,20771326816993160454655685795005396,15542714818540155995904282322702731333894641128787258759799601431634989889442346845168,15542714818540155995904279108826642815914090061197957080063252560642143411856399025151]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 29692840301414536118268535388539732499584425164271696027114100203845144598280194839800246644810444445819448221609055901022627810064356230285161789920906103800289299065192757184851716967925832808432515204858729803008243945873477227241097538786281616542584902445748653680862193484982827543811241456961649304433041274918982283724603720201456851642868099302869999478194931659897398118363271091013319333297515894610618077862522767299853848033723293816200453862640861088160359670601213417875387554413918829213955708135159094207925371596869314235805420276469221269515265111626521394619650659842065620351442193143962359807460402367938010834831836971271110054205264649169564039549412175661094908507644502761151743349774755574035351256940197644081392246629457247923324293862312358422255191249538201595368055949587260284620449724979947599576379458724366183657195575303923295651030346836212201262426900395344001285581916398767971785520097749651542546550547883627418111849563509379943163977385609234382457681698861203383374934028834489056186473485090337775768017025012465725398582209199781202670880539030125024851297632032023361654649213999905490116577966365830473207626104382194255878741877627278504618587897765985375419235935566349297736758322140157319751380269087109606992407512685433740775526519611330359344463156089056825984225260308825724093983751856514899416065929351996532897916136258910948826416549334697816629863111728313000924323063370241450982324312260185067870738145458845407368618553775666844235384832032221772878610821587523625161144817963526679603483703875490372913127384158220342915922902568892915050909476571715376111888498035615276235347569754493950369149861021376628667629749404790518447393860024066881608784894604573244743712018844677740499404350044368546867193965911665048568899065645574945085903307816069912421401905768948499649588271958418205794669394814918333083279445870661506160739830723839705925386925194399553210846597108149258262769652062835678401833422757632773238824769861023015143166648368470036515643304062310102246891079149984226636804175792832772602852545256002022473200001173743189269190754467697419285383610640332641134960837812228354606243596728508541295886232882063236431526837870098435999697203247764410198446940418066752649023260265919557791535985057773859086938577997466997422438163496929778377672583965390173573471838399534846213623333323957448244210634983371757588339368380636001842465688983001392669338596883856436600641454856817835115202851882154110305986574420982824755164262748737407887886233379173291998544659121437931875756507983444210362345239277046214778940179165384940028316371147394026975984308668998417884769057406251074442360971357904005738763837464084787243213819769962080928423398819974350407926943815691312575015631755563343959500144404223081287585154309764505080208483656712697758791304044)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1951196625802976387225718539298,277818063226809448945831058095985017910,83086648552810605845092713786143032463,25110761130091172262571537879358216595911631276761782312912112,83085918346450797260202215567088698612,2139382853850444818098602657016,295012141034357510748783951,261145687928841642823140747,25110663026431314019655089533299306676900298683415163778254278,20320426393022214087379268317352802039213273408577312634412462766601684446,309521316328595364503635424,3763491271455481050865130685921,357099599601668277892992042715563493526553926043374343955350439409,3763488851832612105955277456883,357099599601668277892992042717557497799330886025516473474366195192,68500246180595021460717044307885724978420445490637243270448639]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 63756401991256437615075777865855202367897704386678061022809787191257350384051332823915697948125042293162050707659466515195498380566317337612930072224355216737557892879228974696768479252225539000964300173200012437606555300455420464192737203293238982557875498943597692664289477004084869720681566582731894595756164670236684321330434311924633583209951268296273842093695548228363984344012055614000737716045553474421981251485132455565311696682958650841491071804241220308413048131732185927686339773278262133126516319836349001096669030592910063525521734447812686537124612532158749520317095995129374682766217458800399781978763070387543362054967614288673944465091743497172965059830423439146438262298750842206634720343598362369428131517569696251144887358635713819564884284961923199614008197803464310958457023287886815980655071815823817601061477354490426168734299408449197107797570534710551287512618783730491331394626228629269409655568902539650463794672579744001640235351269518676492638211774812645675882386422306469650342281085505507372263324257115736183721923330281720832049066873700704341292351094118043228174811132631486041175425528785476588044829213832413052232075617470946572213737914064525153059622364842013646984994109572179736770948271500801861579043054955692755187960484973799724713019235379308197828373351163353488828968932118457139202288150601019604036156007055021713749027769073088634602409717973860518092824527078625820659002295090735402628997661825762806618972784538198404962223140015388145921247671962637848224200616303383874232737887660165952306927220192182832538484437347952975186624987749359316416016439786334999661740762612631842541255310859715395093090096167321152090545679144260330410147387547946484116138651820180005935718731865219282901388866408224100396062315396163048623810977838025664492761364797871675346111189594344454115685688562033549224778103765386874987637771849757796742417265734152628438676813150620244817923319700320974031463043074383597787484849119512074940100091339732850310684773017526399565327641713411936929191256635466051535359150516945166028946443271066671775832379438475617258816308733253700299166310143640780052079347079715440435340874524699824727689970261149321568619727391551896330071593630700258514322590977057939251206438265964533866051979058869910561842667470743395778170899900142240102523542530634884551122182363924316258388870122279591603865973545419161725259178118468573686312628167001034634444390542983952710899430280783312384042093763483395991592765573172820973638077577097229858171485791977396865282502196388494061115832541111404007380455667739492795881697078415598927482951465110027851516176207203118990328084103099183374753783347771384541000202398431796107966910955388709337701009143791414606909144237700033081098221957494910033424584663514614732679729020318921789304015469768)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [8631661474948665881910026392711994638056329869615757543073,3065266475410979658658459548148674963408593858337452738252,34977260815278487684814,265982276867214867974407888,362029484458039898453736565799736218270527154049745140682005563109,295012729708867590521964265,309519841453951931620280116,18596551996449538066233,2535528505667036179848013301571,1822400080781674364909269043038,2535603466890064579184571402085,166172729059495779901203433767468189556,6277835138839203726278978996409780940882912530005119092630,15542981599892163893537736737176186692116626083258596863598883400973578279911940310938,85080409585220295445897991634620663713,2925457010531585491010237647364748026418660457451702012609516888541143,302791320394476480936157675229665604363925622869060376323915401195,2925457010531585523934946533155328967711272368884125879418365216704499,199041618720475718981106044988390206378543777720301501268269525992405685651453,24407500539262969572274553402709847503488604734508958694398564884627736575]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 48750335252944344095713115408516147938893888884438579232094942412112826747234903025368883759769002845423951568923052798667848818514279216173195223791476555480705233438990829675578432532397677006748992123594352888069265609089087971119925255144463431977880958145581501677288491763953772773088024728809423917037589943514469487661849100803851761311527497559393194601982691047073489438596777825712397827763889956724413487357556198361794311424791592536089948269908339641112393217818659901457253619079707229516454611541488147402412162889445670186660793985847419501312131362905547787492043719258897105588398354991796533168423323895780452978679429143142550852059964125393179846407319606396414213563286114149131418807414037615262713404184843996632925903595403558228684568977526244584852549498375894452057362749391441851191070239905939254288586904681790539149040847396103023169609099375077037772946610069375325302892915469754390157927081428315779779084521993982222248934398107567434378001410788610489148773312119584234498715082318826305658873749055008349549068396901106827177544194354701007352272206113078196390313031099921331297456374560451214424510205067974405165515576480341914368566845418766212388763272451938945006244591350643778621270604715442610348591401391187344565086635682955497119668630997785737255913096981143521294617820491065054617512949899718252480673103249237335027011467442067464138080292713430434006814974032743233833465485849926005229580907681546792809242472228575419546397591274007166359881612210921536817483091303742728531626924706938326316369554614024577382763396206038693465016826698647408983740605335385604794136040016363160051659097616841710337563448743950161020218278673943687744944904542658061975367844307353159435311698818056355380392754431090153510917230929701908895882956639215060711122256343460719920044448405607765566902790491262597733697250561615265675616099907862429306999623609314760122086743658371297588691714296733291030621357567637443269654603421438349501593368717702012719273121804042822273502886421001315925508672600724343179282997623310567421387838950334304414072349151051965574512736172676463679050101973042446287915263846885226555987384360451113425571101258719857591700066795608728849252706130609719124969254565118662413878517639470361162867922700088018057270049354778571123297836628058789521190887137271974239030743860138768748012918302465195126958418645231204866885741063482971362587356294509430743215403487615478549081317719352701884950369150765902806556081270068311376450395839049699581680343603542079706133075665489569035688481135256610997364342984685483466842438228238741327710152145680155499758241071858660199096603011932285587723180289329962630094716995941767942128347422873543140853425477904273758314506794565068523500152850989423009590096076850646070337346473571424151801513995182640772673265866942783864112816423704511825542993128568532790847353322689559537)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93547256452272025230042140412008119280048630712322,6277850114117916709369285306512331933640334888129493649413,10223562592826918151480454874155022,2925457005509904075761033266161710508284050636305125870075101546170420,3451274701417063979026035322906414735258340902265921121448775727335477,24795396738501280450618,170156112542091316681658199807118723144,1862084285050087471287615637595,357111451480906428719528549466594244732166869168338389099562289320,34536232504480978454722,3733749273570877078898041571523,5397422868256819770357688302587926526751819972,10571228424747354662625285058721382733783386311,2535567194687464722361937250505,20771366446794585816978292242794755,730409567712768916040561104438254665990005277121857826,85080409535697858171204295729114794276,32468539656637070854482,20771663601974991489778396503755099,1393962747394131663924301275388825364810078,309520136421534974927128927,2925353337918637247675222194065500792570098687377568452428945414310396,151403293692470719638287475614608974661415669609952615975247825407]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 51438122719291616168245808365278581923801020541024901137903052897924357572570127975856601998900592224552494426252691550597459747570686151343017509128382431604901826283262544862578616614111948681630185035625894964888708480152962061634892681196959001216147985112866326292289505520114200287415845039461319365655180604762024632645746432475928012237430520159211627760425760667819470395391425408328001880938538997619725723560695379184693312983880775111982690830644460890498815589735006391205822720799459879594391168923529561119613374206227372446459254303917353652474761771303564724928733321814069660651546421542057963127530726560162188069052543152817497598935775082089463454814648400649798049203631704580689143326521328168275135031267965077818131180031531706850008293596671636367632875112372677702902578938190698365410300796644148996058762099629495654553217558037441804165913087023247073993054229277905779165650164008895069439154236433375170431456012707632734549545192995103411530202670732854160569928761016040263514962567398283543929671604447600041039041877898998194293803639614208825197407597432839167304514951951531237350504985862220655764731673306194503656700293315592745816499237113531662377170201063147071114081069478938094451293239785071366490763089492413763109672178188135667677942158059931888896303501619843345551779066860682840251072053882309054455083855029488182841967226636124933081462596998548128792033915145411500939447318728346845573373064396458457171210674940326628443040326951548295906039854842620097753264021527341384633309586511690106219294824135416767511312595423532126913126590759191800836386238446977091265824337594206178944168364459087940450669372279856072614339173322956129673386357023844611474719837706900316631740859179476351061243338757312503943273986796038087142837345838346335385693434273605095623524998976730060682439946693647526315918228510195960512001498228040008255085340928705798856145870189958122421695171760168198249217243849715038785376739874472823403902442149433037969576598691780373131019057491973510020705553785685028562807465620155559981923116455372395326796968398588226622829589316598105664876003194607449776843641415968145421687248486987737349704852250462976904998088962448047481870768942115110901514429271728022612328470286098496136898240956191461142368728249239101874893840545847830864508294514383965308479431949464207230194752011600987111598365205564537825342127757497923737236464163718225250238878517604296902209821520265441926519080019510791913853674223825390204973954673252010678185341891466755932442235252985014171572253198344723835529060474047847938207494505140846540612399265439409975517806801252847985115151197788086211261763842570422947378853600603274743835083624177126054003817460126287753345423916300156628853491186404577978455527520956193079768820345123646614629806075468385699712818068784102771209871349)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [15254035992299359008612283017775622,19481311094466365245959,691534195747578101651667040046919189449425,43591161637285906786847445280092446648590413200912773359750053,1198462580962195445604309552039,261155132878006552507337647,2446389568250697590126894664625,1698675764563503828349109948659894215884911657467073313068956084751355,2416720112407803767952223390719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1040656752904014620711525603504141179569295868126281699282881982390013169166632328456120967305739481503561104560194759425233124549903134779295272370038906517322874373443651785198940535545310366520239838349356932480619820841887742218387700628992214455532770417720567250882181141984793713899318718134638157617413998945734483843198409698856211904604650865835783911603626616128615007865152193983485854237776065723880253415776883886989065382277371552883583020724229260601378102381764736621268529802971983808200029009357949592029233631558753360634735693861208123129165250179626883463708144848259032327355260684408403228349542116595471708497890406322424698915741837029062305099253876898674881632673335786796119564483468474689185177243576385662365620156152085122472637894177660095974027734046832974971153456377586547325651383975227008990583452445025322300657892365301092471423352191611799976969379324235051545914749710809744243971974025652246903980740824404411559648108504394596870045193094299122959805548359293501176496395624380170043390816970125988822885587044788758001621792117505016479886115713442230548200638046105994397860570811567595830840534236280913556798801245970732342909484625596685094195770501415049173227533537546353371415375132275964348681369633074040699484695203886789034190400868290911939032116548634643223729620490270980760901020928267386045699418648185221212847145234563042681049952936112298954147052581370919705605871351133981720811090514229079669497316589502424405416439513057652464538380813434414479048975488163592747446492412561319522202352090294272607677190749702387506035745379170107928535848515954414481808641778577172152974296808903906794570139513005087151793835000299187538721552822912838863357779054768363965897607276164286086331142937631761775793214841333604167477847142902130735072454558640344489660263513494660128033422378329737055338653306428203560723348168839842349148088480474814409365803371305178485852062452837677814454694936757703529072146062720222927305800171866988821970287790288309649628383899338970903683390699008091487610350900541623641012354470780104424569843894023458066638382265466802401868756238357756931431201537959972263452682686744169707201055629316354712885645389473124356253629594636823427426067083047406362416951336462235271441740433913296066186909624753505591323218272488135735320541219135147710954104924259063552834277068396833845250516060918548604407742140687101914040478259263943182943623115729260761622249059809231452795701041088278236488745127944137651351342382469537912673919013793544090980920386313342422358620861843543639731896766757048999039997804401708502048874425662076836545925128082833013809976482585803663389166097254921002064034466564576703374586228407875534567937203265590865933838870521191732112607694254505212808752181180615207177351003762495384608879861894658388480961062729246280853488)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [78929295961323048859411079594142278499193861196945,1862084279737208899713297304722,2535528505666423584736448105619,170161468306633891232992272972762729688,25312241383839892402557626479711722044900354146633504858197258,2139382853850444941243904969997,309521021829408666232442137,2416697142818636353835506486554,20771534851374907582130056791608649,11419310148911515955226479741719239709822766418,3733738388515125134889763360120,199124532792829953851057107535981477879661358503161110207937269165,696978715322243508581787191930305257688496,84415795379343029543531409423194508729,261146277720231247856029114,1631234760281963917926580933151850280510699905470415798323399618874822,2535528504486444453575875579335,1631228177460265610972917175504139004938098673265851803147943895518703,1043070849463365662425853345879614288709860108921639583289130321586921046870693133467905707519]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 453118127044203863794854753555978134543413603108170427288340248506658447550472765035804521916517083466784643700319883401517615199053966707667707997547485098017751276768234899880268351826149123383912745549063323831055751778818766510245192206097564922158854497004665672100909755594287981127086415680659918093123398269346508458704738629447207373929424796124355502760074074135997458385205573375766123242496439220312440487328831726623657581748208914645259252358911397368580961928001936641282409585981299167617820825358148089617935598667106952638853773440546589646716758417429769539403005397043847754100827974939063467348420722840494704226908081408222464548126673027777800874691479480982098103170257322390698338081794904152363219430594522739804114801940577412039611351465071421025852976274413006681622278904542142130323509468679123986416549564232205569524966608074030834728571282986752530298527401217603712008027807233044484285540462186800168104830874309913192517877130757215224439224078609019671304750526465030544117845574564230899052050485666781805090789149661483205153051163389207817413876074209985904673440288580647734750243389571653632238029376799869622473781266952551663360073878344494611258794244159565922834341230285014778434422594848477546840710132843690257349570724027458632801096395898694835832869922110759142175445992834627708984689309132286527321360750028453614222444832558410809946881661488424601299092217707739408043100180952366275516038087123606030969083762786825218506913478853728229201541580816816631558721005094810068664729816732593264019986491150537842766542834393069094081146204380092699114401902766771275757449238920376814843036356282631884575432142132952307458045267197816351436589803319041174501688370474439788916476872855479799169136517706188430504254978546500515787406589554308642610689014542623886054797121916144087026252797731781933023840947855188684357375564731121966373776059070406578010165261048038510299690291909230622545114896778920177796088926813117209336511167814234177805926052001295791712776847852065331561087203027470239263161849596489917668828178985751771644422609008210013252937474545070896622841008214180675690197690670696513221167524460197686633700134104107331958615786600494674191248068737213961325671877847042292871925952403358185719177400042596737088989115848863936137737179574919717353644109385191331740799507238557773623193607334594301296413542161104764763331143267939748256981475895792403999627952796701131479896199328549428924119893027500692714675447126151031803633866055842857456543478340809698045880949910972488471706471372012030721635038767650424698780275500882235034595999091648068062213081187985371244058086735075378580768963822175339433560352951973694429546939098734736558799684049156297037070289114499783893570538271558204315448715192220083040201993754243145249269497393577578230835273371927993234506904132569962838225131986330)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [17525824338742845138919611322617410,2139382853850480939254598356638,20284588605422479766244762825150196,2967186760795562771723525338411055175656994554517702201091,170160981271278016495393566037111688971,303476393019532904718552844,2256084884590964311931840468641012490876905559025726672674,34536322565478410047279,170161143213603510025399855116448649038,2256025020022308386942925603279635833779109657470650699603,28558890605644399850649522949902190,5321099911565568058161946372113930081695377846191715143555,15543181774571967062703154653360589732169824803230351697010989278007750261043011932105,197479028750439222892093869277734720206658514424304994700591779839]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 47905484986428392551832665845495155745676780196777311782741629681070117922463547972015630606586788647235667009780132400139199011831569254185997531048469659605213377264898292176292686650418488068851630918819834269914709542247364461265797820170920018579393053914348298346957620690891457998567699367351371812005548156292118086914055376967481428480392881373229939986130353529991594276956003471572419691929907896827657250520464179039923254558781817582812411388365153684543999177992639269957687093928081050963504876581962674001194494299544541172318198964607282225527493668957559980785503964692461439705629280004866782179139136640187042643310696241157192364458199065228137803456484418856502470720043420974110770205648334573757185488028812716073107819661681907717209451604595337868225819689174614919669000468056626581679052409307868508319152636369488730325656249925319969787428133829591159839531494330910188921876258068798801040267533736909706241053893086450336630430807475552229877756291534964901172380847497936133405449559333980228358613164859146173900408191447953581893888141485392387270562598914845542522201233350528207601288645391508568674446234215338616698414814824355639413987068289703147221609913453082240480553744093505828060767420929168877500538535889581388994800411011660073223313817290809931442672589222464878298209050851251923856292472159360043121830172656328813616163976201035572212575178580265605909449614447180158930087964773211074208527978435496685833107770068884020992800208374890523529383017683865928676853818117500833663030080917324606501556671044163918064432755380600415230494852557172364141924446458929697608938682028132850710251898241542005228059601094302172641323232767905812887309937902020601851980278025802925077184724389912930921009812312714231863065934376742854223118021805557106834258269294254650246843068670156018521840338998281179416843027385449367071345395654207281654421860772330847670871735504403017478181565159780720460380447430563946318334716990994384674145355572879000566726883104142079664460331408790144180476952845667418229402272375189213173232372404398013311543757727795270627446389032907382287387795388581302900603677891423500310718246310093030809524525016975820803575195553611436904989926984399012542728363229958837555439982789620511376945791856947845830359031664400820632329379005095248217432172346356924099029703208175943421078722736677581576504191782795136592486290149362557827883934715548755444568973397445387606986594041360060033089549584397266924461557264916201900257568877480501722766174917775057828668390389918576510024151918072791279882270460560710764146788595951326524422367282686793721739765165909641082406495678097215365179265232112925733029915209706413637787559201331747777518845403204520886326777447312936699490763997093263857048080783562623826292943605974687094671029882350261089992593023553378220)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [275393679201941941765493848056596171115613970248388618,79292039670351588735838439290981634215997428518938,268409573888073338362646556,454574999820965605759799325,33617214063853849655792409354003665259375758823454,9244779440161534910760419624682398889352559214151657869355,6302358065398380747788847981462787703861675893425423011899,215210639214477000028672062,215210639214476992512380991,85080896432364544363243069945636606025,233961733647573330970902385238375157838,28041825482103433351249,2535603468218554270909085995090,265995560090341356329390166,261146278008532001342771289,2297877862733449157974850949224,2139341745502133229442694795372,1434212590959903433471934520956084987828656425176882045912273199418277638774489525531137429646,766334735400812271697976843035359838875975578985386133,1712162321723579599533047113225044052881153401073858745905834650652827,236630168396481928782963299904695980195,275392217611090736380251417427998025804806217456308388,338260172131730730792025351135887085206113908584501413,4340533248604289601047467532825132453334483223472717058214,4340551207536409123182526419704356871020228755571805147303,33617214063853849980330772470910597356189051900072,4634541909257649849617406903950575851103343795297818398889,2256025020022308386944919607552397077430412862834023485610,2256025020022308386942925603150887651546642972244416286891,4634541909257649849617407147359316269734433120477212201135,4340362638749154140764408107472500485319900668531380211888,4634637700459643845839328510443808683946189644188808007860,4340302765411399188812604274737716487848527851847065948341,565739979157427960158374866204904278699136445715992758,25914941230151994548182129924278946546125780082415634682892471,2972677039846903992,31879288692395890233530,44195945689516074160832716272246360496076421841800711306334395,28927161102461859156156,401550519748562109765768845039832294588858983061410688073439006909,31879504871771583697086,34241048387993196056767,44194155734724342802646153722918648934949955154506000858992832,14758908595999746707654,36012007788691680153799,35758147930946419083401193561728400616466031555913606272274632,37783183533699854127305,295006827147074182463672522,3723874771755891354516119670987,454574852319145377717309644,2561484574323200956466200447012086560637762171948214993223971152220369,411052636774753270959329490,3451235228192005741591712198492455158535160299487554732417726315647190,265981981647278481251651804,302267466641313578116731101,297431761831604795537117406,411049685295701477432807647,265991426614281858456244448,261150114426746624975327457,253896560373899528607060194,302808194273945832187991114613992780984226302810445503926865645795,421284522400988848642567914292906335435900064083714426596367945956,50220050789069434069897109980076520822694486609428142476382437,309521315283707463119884518,222465965307826231103475943,3723985993964926137249604325608,3723985993964836027870440345833,3367348036162075268630511243498,338260172131730730792025351135887085206113908584501483,2416732202847041974098887889132,3723985993964836091648558125293,2535603467923406563660082729198,1257898213499540007081870250223,19960030464274294592935707227738352,3763488853161210035830299447537,3723878398533908750318340198642,3723985993964836065257055867123,3486192700884326153643471720692,3367459261469784698387616649461,28559781940611000341638938524406006,23123214749892437849155330336510199,28558890586300848794992708804432120,30911660032861337989466492813594873,1916577303656969405683439996322878686449914,20771604146999492466574563649802491,4745241893438545873956572743223112418429706674809224947300216949068028,35049202246809978369700637818114301,26043852017422370708912691553784062,28272033555609578619897936607899392607760009377986202237257695570505912575,10385792185695836846416494389252352,16770857370669050137290785313487732704216404225,85080734133484514815455886989712052482,148219307371725046228104183661603016963,236627572248052661368698637317915693316,80427462394501091991190860925938225413,249922448552422044208484159472370602246,2047282288028295518681825068084712668156167,15879306736797751089067906475286580788673007880,11419310151569972006240404144317350303599644937,3451136479436081672315707032227325009257333895914210001006985713439019,401540878193847362319663098891346522723129553250819999854708019506,3763488851832684163550658056499,3891376191272145204,33950195409805619197582483532204608691726818783917823414915382,32468593693245193638200,32765308862096431927610,37780733498543997505852,303472260372298475667935550,285339111073832814094209344,50222208542790973241409678532690748458025021794112176988246338,261155133040171328833474884,222464193483615634893590854,1743171918268436964593495232840,24407338781228270946979747126866582765331358747924062399032667958474592586,2535582907033158461037272191308,1267796893830773849479407358286,186766919199930102154062224684907024719,252565327623696039121585752332205445456,9817855000187427831535869195473234,10385792185696870026214208710005076,85080409377235487480055438725952229718,61151384498883296907039192653349933400,2535598632218290407786259173721,34805872744225563285568462200525146,295005056259649692946288988,27666464563740175296339029747847517,2060145022143088970226807099742,22717170333582096533880294559306079,28558900509164714133658722028540256,309521317301386068491063649,3289320851876886720327947512409929523001881192807456153897005411094882,295005647204031172940550501,421287335768766279362972328445520481959281163791263885716229607782,2535528504485291532071268733287,2746519385762977669044903500891580487194423895862865711466,2535528504485832034396907983211,20771604154251276929176833787711855,223678138060719571755389297,1344958095141238919487567035523473047605620,696981371668339543485387276937086194045328,1631234760281963920919736286405541450996119218624419745095839942037918,14026033772470459479536512714021089809294491290263076826338826212033843617,282920816586862700989272484,10883972486082852686502793218097122847910482352,1631261089158546298645088449277405642331638169957738223479007564157404,20771604154241683505321800661094881,2139407028233919880201621885410,294999743326995349807452644,2535451123788103274043652067815,70000167523692544516526502531918872001538235549224061554934094380605344196613998116915430752411603455]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2782228834077353207773916168042411875389093513963150633415706523517813692212465461163080458258516707624761798312811082828466796517793910348026304736930226268365053256596586584153428729925011886196800867054830757351219400393982937544840967799316530419750187480155341712313213339815877650793527126935462007754186312336521875599413401953366714162618740635527696190451255555584293927685673037517219635719299964061231442144017012004390210926951224211008967343885812949616045439607994383597935521801714641457252153780653896883871342700231399552303833984957721367237192679803599075306703159846189991661496518790957933354451551003031087810440206541789025468769267677098708858527633535520585396317740069897975309684430853596823927940628373693071791998254507878006459739490231493937100459249205616146289235584333749305965959197411741812790433735998967384975745090837095741764791789259420299757306698671484035121416651830294154340296531636204353764363238577411168291836451301135794988904366103144488493753087864555836183560990910882566881313685573720943565605799718216387799606602991653154405323664709213025596178466037554114621438918176726260999154202476513368890995904100072662146009075453953558548994710132488975148617585206502383669661747075795865948433466684660651185663390827802122761157409868203842437552974074139644487127930422176661807367088780443846190418863050210375930243324675927764999709404174558247143763235602588704620023606396111221614477525501784234846099112800583572029112429354053862423560263711587280730407895341773335422468153263523982970746717701022543011582031480514744894063944684617048222187691144582932344642556975962046742716130094071077188018207258588570601714580679943048848375894562093515432659828056169037483869284199973913141477139048180231128928666874904244352647024858391194860099719738159394630230643150558880232629663504181037270992453739848582017377437567549638323179501872350145315318866727689497348469857527559456174093735126182271004761372573394381967196701574598976066881168454498730353248017203356906198313542821920044526522691956851401654183296216754198309032256485030591714096621545000643861379854426499450439094138504391278586339286329179654692859775553648673088631096141330983209130083794468023498435283337032943616547269218339744946771180606823708004470469857716194590181229698049550147212316490233673258816186717185367706458508079640221220990736560699832200207290361327996823929863307469748986432335873327860523740291867176152537955481792154277465327525130433703183645381337226785813048355034077337219294874351090671120665098672737978405122013152679413498018547309853917204449807433490844878582242198222967585311407345400581279886989319510620357769613122323767434426638987078719807857091242274896380215575177009908285146208857575592838865956809528262820149956155189254921685085607979022853480761695894182762697799884159524637326951106662189831190411693632394804478479345383782133680252581724020920432962249169984230759682585456048279695714134222148636517272401751477761642682252920404273620897106519798072184018088414865103511636224986294295711879587064566910147981389309332581787239256773656830886423758300660201558124479053377187587266275295332144240502542602228462414233886800239435778475872837022341285404241243414307085132760680527078040933926359086236242814095459097751584056539613805630762164743229335433044212841208080966525727006336013164561940577689518947340)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2476167837747515523350016709132,162183340676215143111669282402397377049,3289357052173188282348491217571789734783460513875943951428669065810486,83086567383558109981278849196071113389,421274478891152531367975398579231721297988616158959113104334934705,84416120086069619604328332739973501620,33832327020620519832999479015527095,114901268340552061027989887097726650894920560925611501432698079241871974355695,19797127383665200780981899996648176,3451274701417063967052683069853675571521674740626755391035081320977185,33945450215193973838626,22499388704508993231048195748002358071021488614993129770472269,49016220539518797602840351786334990237672444576643519496999768,309512755958428471849014120,295010370146974807775400893,49618552503080316737528357420990040152581918327755058954261439,84416120086069619604310258960319697870,9679214949694722147363090755812320948532138967,421267648521603315971315456371800836321157463127643266528464753626,1294228843316923180863655011652556881309115599769472520959714449052642,2925312200305194628070597657328792552845154089570278384688134399349740,1294228844120882613539579486916393621517505619802009718370516167185393,1047157852123782599867327959039478908424981481072230382895269929163758101494015940019666703359]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1385672726867675730878219643650624683788388598404062524947254523151270420725901777532233067027163423816153316624846506761166276944169647725392600817540061218235965459415362544766985367853174567239812361086590550313465330758329526901334805599116023271210242161540974283647249254085476774494954538451547696097755184846272510423959870291817226754721393676689666468039273293168951359489481453868170816483365279945762896959192932261322093954872021320149401800936650435975711047976514380651528417493858171258903978816600491074757187600882492414854927929716779538491409491911923353394391954680293672228265031958889101204612483031547106625764104319644699627908987391958938010078757400925075855239591133961305312149536608037289447402918532994400675826532420194279892545368039576989445818712877742831397174213628808127299749195873597159626687495915331562174374726315832725162637441654709788610776028848407643057710655079081449309849499830452300408758595527491248331904910537480707388275811287972318245150728054088088624105978111238064516431349709221800654754320968978881112488383067171461552492797095891842841839884027820939553231020706973300667907775818007587156022950662179625225622819394860799743151691198178825729292498056798684590849257420845111360646577116586488478706397510172685635013848084809774834642538674082802756289153142735305093965430944511364766288710712351489279709044684780775598013471461447921870932761769022337748633098348606804853573350803882714544678311895308128934367092949060182663826256574404535784801029559335259425699342420583750295667801625560919911023409917230644974476536974693779124839226273188720504167290307067725761907573997731762088121249811953424747911610483802674487940589085005459645132387347942042767353011179083624549874278727821911914142048710842978068528982725524761482481253781262202561943547345764610915055136939655277984055721690216916545360988785335084731382562504434120796773009492434843413671204091398597685015233821470778870098938386588725290939429402801659760642240642053658053580529310385984332014996110653490575878370556510820919033661307664607443061921759590858677702476958547776502940934962398236025867267089987981647204342451524632811708307288670690675590492610597283590141475340216705411463271998828862402465797959582474164370306394387401527165785209699610690548059429722963004985597107847245559108662580106815352724288859506892715235406148943394820268906831326643901838450088122983956231574189966773468467993629535271271848662354051098547296654888537384245042866247074036074621188271802609871049876276504396515093735976649802640450131532247432485445573794125787269892977610497325360293433318271320352724429479945125529847751775210978138326842736983464948334789300359023979908513875105808280913656467470683612141822639024758880295514895316776004188950813412939014608398233888835633303856743401015932876556454779278761838202184750695720764841)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [197479028725919294238239647545995172045029318542691650440429720608,18481847374569179643345637119107045577081525446821511220843633,1832367668261582994059498640656,18481847362595827390287456096117924957248847742821204673058144,19285512615991012679964271563320032865977082627427544099870127,525619979146675,20771663611648759716404789316113857,43590450535408240597536448209980117229125402908392285733803477,24307194004300357291032903101886165998858966982998771710186997,26946116411989420242359671794266584410597617825352777305186927811955676671]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 50489191692123632114712832416710087544106334516018971358210727291901512114467690110126380457807400466206033053180337549462658497296111472205298217766319053700682819019347417499604495592821274701450669878927995727413851081925796614109334403176145502739870312645689496887920851079940099536994986132743950617993454254225706893738429054564309400681655272781643932600595231728269955425233473394145671466771089056847087855793926796207559384028661589717147051569911851643842717499026289759078646773993426501059411305029895276781228018575166849267434823793099234063936086960899377452760151515559978024602519672962427924121821961907037140783272267364658971315207032174458547127813689669389349969884652277272856934078837556303807592787437151411406504898985138331323200144851448407273616673164681837130099581884414086998194936700816530029168467233606886861603634910759462094853169114101752767201657162106184171871268099783784043657224627980077031005638981672133694576076825684434489297371967673564149092225786536431366431031537934655841242617653061742197752578419218969982042263027075920759742175728697526085995350781062791929042618997684385007221058778535225521538883043978943668870466482700705946237039417614500220470207016936371089311680510876080327410767832558611367168956920983919523962700193871961519206687025326173723879350785781777583996296768819476375772133982526242234873842844254699583546078513547333223549953700711580480574436959827095407604450360971677482308680155179496190216602774241074349613205492992186289586731964656506565581003099031952304445227844172848355859885199537525619192304347257899311934600730586470537160563180803777876502320783949618859171917159356727792248817253785067337296535717162411996257939307493666881284427392641088327007979891350705587856280245630693346453098006805297885719877728452475616888507043442329598977573860709606797118570256844863871273168049941940221655489990807306174324867274112716712816851393956902312372065248149879916973820483005975403546896270055069494662516689802526465104727801374043270942563911529721245408531655825930945661209577625640976200749556014420230196521677514204717273788921437171040939330245981443938817241599457366127246862963303646539621039569217198702290562746913989691339376792827990628845735653977887510915375897859428668280302202405860671519303097821104559171193839729467189912929147968119939745059551914701936149845333875916836948922308345005821926955141049383558532885876339415692473041692874330934217574906063008390139076878310500821596492424305998517625368490551569784754627927765806768969376082722743370006478887350688122837441967508460012609786113922818849702203685988943280273571257516329391499218670927358208009894777303435200552283746749486359420591859146197175048798043661700590045505992423890806868058347579964451415717732221593297960806551458868439349352511952)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2256084883129373460726455226081635710646702034030076253805,2372738611544852547326745463084748247249264640959626407163814021060208,288967807390610255246841494,261155132878085723250513648,3763491271455138766296455206647,10571250204810975675878742802990241647868663549,210643064694078396146141908148765933874648500890844524614542317346,207357680549160866187967633378530888619274136950169977034946008875,28640030157249989430477396732696367,25842888444302404301761302093908305091149885588357044126905566001034057526,112186839095864746319448469451572132045261931253762764585984464405286405691199,302259497341694917129951043,23123214749892438353622262155466568,210649694000068966788946727286936309333722419239389005373241710440,22717170371062338806867943756519362,309521022099574049157306308,210643868849658527949197887674351572619288276253536542749213743083,210648890531046837293808956305890138752421158137892113976824059896,2979409814962154250796509808880616818157647287309411552150871066925055]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1093695960776155454242841001716126019735230158965170536681400469532694911128053073041973195992274171320575450766022037757059906202508049671674569656216854022111250553990891835855377066643762699053756896759224927159574762542406903704025273182089425966910980473063885058278048350963328044760955826938060964316336083640429541487767496214045450620411319722412870515951970716919841158516101871917144676532742251593806261047651493201316501556771398076807732440590607092190936386579750421774295629155068530913847853095524320432499179004553140291709530518452098732313475346834263649101132682641751252526427937451337332637423638550877056362972101712110505379735818343421707601197969393758411706548153471396154755679501160532587574339178386859928499835405543140649618080729776306836215884850893600317424715576998813885158846235761862514925359861311839806889680918221352872133175964023250815835601648131825357855549119266911168442501954149262097377641467345550408419927812757848393005304291774931580541779427359585812457768871462692822107509528646692718946530456378161064440538683053822821862688715324448159719034128699791349517312523998003565029204825162288179940867803050868798299811304416606132151275767379902214386112426057207924931954814222057468059156955702187216646730023121458891664455784852378927963344436743435132994732803737423500915494197600728705959145095687071578051423119710612329720802079319760324700244413157181518308220463695911650273761462539875390350810028361157741357760014800188771859536231819289362384145291296311882935356638651626152657548731750596370026787734876785509955943513004396494327088162456257282037719296409127382943712739618890494007552494048977376266287942135751099601875169700954204280410051754317115800965000681591878435278123043045538311466259138825295984763592938229729365114181604931595843342288349337123940120876283894781677803484979403118963647395361151180641353253018753945462298447108426331084301122399537755198288135552834354610292679449730721847847819627590078174212220396517868374455917594548874805878830120853976311083959276668360410875552884083826001844031607939338116079019890986716056799772797466194882185590551316510134559537321151731601698918554441033274201024641281243755572691298336725258627635240993134294537003855689484595935149250723203309534628046102094713912765432394766075582700810567225306852443159606582185728866446600737180437787348510838764290960830782496714273364501692727057964169079469975101358592259759996640824871869205641136614259083418253494422749117571407761984184804237096685993551927315876664768925348610161192991199827945332464283207836678851578431303209539156633552235722218544243139823230392980254119067040524558635954999115475003918037677581153909165034392823921940087824626777917478781628359485129562157352298509351540928520208759731903771380894784451390305225817384031007531537952930354561)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [309513936550057976763144224,2535569610030743232707168852136,26946156858497264666869482466997821060225781710726078858703510519459240161,275392217611090736380251288679815940912088974597970367,205707355177706883174986038309696514626469327070553753665132714485,25311628385630853555200937655491880329674157209137759857826294,127324462799227008222340825025013045559926701427985248679719620841614387422614060196583935]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3879596825868986322423774691259438190658953103797630329512634889695067194356971998378016582259854777289590162103529376038485878395604904605117880857546294866749241049456882029059292740887052669613862718755958007137725337478624639989371445444085602213021577954626076187500004350161716606451976231350787707297491957307295588932683774463256029492716622929497005280697908615152718047101818941759902667489914094908436406127394984266503559691451402747670392205081699824923775438398059209672508088472910480390668827702092602388822515303986486317970126475717422804074736988860569869724613122925432128187481371300434343498842735846822357042991437144118477824098309775107219320426296384656064817818799399152659861971487904776898200036043454954945529404451089956885258930734306073278155089643262447551386248382803085598820280982302619229162604002315700887218941715302243016466942524905186112594308340070091383818724940346200083795285044021217216001484215394992682742612974658083655539031016578564001454316951794771366563269372504892727574117831141370821672182808726166500118748108216115173830886200689030669597944007781360480410338596678014783202839623411365836312685981272646849271427565406343531021037834946749744357190762649373221295330030940981940884228377547014070454342344014559146672684140103845474151967963580981344026227614781393075834195458891048224281912572042958888058556064732130700335625692028591493108515045935706277609476782416476417896407660640175355916001841110404051188946271962498511993694719437933108812017376868501368709404943002310878396560395716921941309854333717685267239357210891913629561087611317760404230928431725903108966541701438248849124932416484750304803993715868923675642340832219494568368308718927891778897409362093761317898201885428290557960441374439487250188553296278041484419753407212358804294372987672337993602478524211095678552158544310228127599776458079573586107702232777934871819266663036850692156144740621268113782796132059521351419584000963565350175007802247671436173545201009595001687065334239028561297599489804106704403189226075213165784415988520548920370461508226652734706618958023823012242946400417730888293331913447865829588050131452151125523102341248263065026392756562826266086059850235278544868290295099825418440208851710746933318700330365609803064642564021929896581262624903059537671538613334231898306225546796313201361926755385896086390684469806476323097718996318376559293489408282851785538920663377511375985563766327436738925773311543704322921201614038511432943786839396737348518193450620794556137781955894249140765098785267288884652439307773441129472171245359013383642203095195253627617433191354280590463694787172690563330783359496297965152638146124400311116064346000132790374598555349300336239420766733083745043804568210621444665482569829336257908147859362496990848224191627566823174207790068)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [227305209928726561501764119,2354188544449207228380186527550915785878677995887127845541,2139382853850444941245515848372,2198811229291168968606778940144,295005056475738919154768713,10304702164988674459927425531796299,227305210361142496621648772,8631745294992175732063967544575695740392597570855218469828,25110663026431314019655089533299306661183967862505406644771806,24106326688904876441516376304724991434910475301583730973760483,25110663038403935432669846239223892810795758359526806036831210,17670155804082964241014197957827767577133156127856319347891306604616113151]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 120634595560511461402903071782548754164360227068110947079331997068774103076409110797748877902044865580629407881171110206895137714782825224019758287331135973543870817707043267006738104005745591445683995851162976092591829267739854106065844774341838093183364996363557672738528583867487688703634513116592774499166354001487575495168118486703711443579773718936141243353696182479466420983532262534244257563377079967510005753176908594285799670368652441478096507225763408387537841569203935943867462756890422628689170739882510745691705256389384473006711367785737733965594549011759454308854727298188941380630569458244469734294443167895523457544258111880867625960508585172230125336763748222452180378588987092116866320402294634901360906801251583535804196421825123767522392217845321785952542157663001973605101351867102000858810792243000382204076303588793186965511145193168507332624936596696595826613932498821631043279640759130143247913148226252588363497054066950779206629268900567791334255784705789122509966942524700273160295695612848176011621128130548259821233226281738322919123875148460047179503104099196302421057783325287456512345034652775850679292617885234181702683371709101998553335996511793815147739981347743949223472791266206403951300829602159554444202941905111237723637055532324092402025736155423981277489026555310604702723516629802113774693230561065688464080938742307137539487756263821087544353059370293928776824074998476415769455144629354849578547613722751998654971446120214993118714388049180342334171501173323955720514640738099740509024181109351475248182665701358232439803446014128270837898207209793069303172352833306357774374074935752787294272970660587537971681841951236353964162127629040962890065286926461890536257358829900422027895197304396682727300540138213203878580367647521621813705978179657727137253261476455324179782510917182022033065758407807019403584858996711318672050321220703663717106539788483707362256663130801587277267447273165527207525002777546890069980989632149210084821361966497507594405508981036093151449450346907501471106619462717000016836748847854617544612322022047704261331738911137412287347759547039476606446683146747396419342516130448899088069024218232348600645140813868328116166199113540666291999476135387755364205304263421374138569186005360127067375544329699220275774750895095244409367223502932292095598438343310232525704216518660212997102895277234025645771168038947259963274294598138080312172568254608468345875933650846350465577644272456561155403680781607030326832160885979825245798834107203151317373236551554186417876141015547095698755868417056180309870546655580900818996340860666625314874011075217190728929479640174743804862374887716857919351933112749804517373932612661498469935089066890928467750366872253719780076666039962411293393674930755821063584876343780445123015501194902385742160978282353089176946829273)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [36012007784290412420160,1176154114070726064132913324680281995107463,275393679201941941765493848040879840294704213114903802,13805123929986914194257201536183893726391973527862736526487254067866656032,2297877871588480788506247716156,261158969836807070031830334,2436534405707068896059181260165,19797771156017879625717491373464971,2198845085706867772596064837007,2270526135761755632660531070170253995203993,253896265442083553451728282,664560880647328664751409592097961353279272134013377977,51427363371383963800421232875479525411967465950562290834038202,43794064148685757727886219450136389620883598299103539628039611,36962542204724879408423506163776169321633576445747275443363314,2198847497065253061516075752947,54081136426408136608570265530603006778975444426230,13175087126946992202265101395633696704374183306313056773247166902375479845270088736255]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 49754139005399620333392093419509079392464901330366249835935140728755045509576014239079135281072416234877967006949037206928747588584670706838872661658882130562806709587650572923664202870068751299145714621472098924529928051611421828757379748382841156748861631347346621559418493827732892164642484278873346526449833186448533477312923533028198794771101608960451098386701909070466808086610445761850565345158007759622184802652776763443573689105468749293522841220318055958838807865520779651656165988195860385990658613668693953604665349773503525435365658913093648356989982158681924855123521366505441595333429954927653355636792624193403729852018802322430935393920847479418536170102294063114526648393807158959224065677924173524291442395091233258905909813279359473254805009193258199342330460776682520897497996408139913871489928453515161770472098781056961055067649252278755040175166887540450350099662447543819200074830047215224578829476008758435904258589583003485551060072453121116904469749664331123247201071372912279477265653458669295576519371479741178294489693038077290958192265221764102213591205882005523209320458338585159679487621590722223109451326335290526856568856368661160419615270078745394371036217073920604140277444752129072410509665807362697987493561513922555556923966759939460376802018333553486176186024330144367506242119426233500014894899849573605951671822444075336227631165786470143518194828991858375886856946944364465302089942832982908426377310364474687595738109663630734109541710872772301500404508897187164354878954792397535642875096376114388263686605667895400893302572023864494433906123086807057636735035201011518318952703317174814371223410941157476927073053225303143854906073117424472054685622870157499742057088280584066219160988441479601904728294788490209905271907672523366220955686013498121071454405324362449525273208103418625622134544446590710107387687955701279795671885149571327131744633237692885232488881607685637021452078105657656675805492888119988689218889192486528346566281710836963363428988448994148550005006093181895043743419842978871500985090950836992170456212970015438030644421980311125249909509288319848559075511173662346522790965500028389599222864071888173234537438582221678584034207064144052405312891304436075303911796834606650023664390283743387150885983831067199651747657441772763382638715850431017871177273634105086253986049382144359329847723473532580272776068644356482035819603962784591816713595594751566070492145019314677611812772143061782814310329114239866313587384598176404638635175762271122843636248157799935884865359680588712151733346831840286646810399946077244350673882806529238212196639264850191130395493155594557276563072352390654818606721882855483931025637114409205176639591389763422504909796909206141033389234762164142306756625330640184764713630791054636850494755613429218454810866783819852390135808348425780157093156434694606661825102430839124938800354220116452759507582545833)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [196317691837007502612680214487818337632069491756942128644093423152307630399006,2139382852078620761446905830955,14136488680551811323274404477234113843327984785436703957167337099036614209,19797771156013747356886596829601377,4512029077724134559251177522453929630908947222658759941738,1465886647651482605460778868398,178940502578043981342203679,2416712839667407464418580913955,2198811232538048215144958811940,1802643815333760995982570381139,210648890531085749044241297691495462593387043080428362631420993426,2139353837859670687442161917843,18823541949264540235793133170352024,148226447592084869775325148184008679353,294996200885657632695410618,210648890629222333611370004720782814115217486836888518098283814906,17039175239502735727575826860630011,1361292980739748437259200913870764909551615]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 925160253447895358315203508712463203470058782964405106720025973911568874121096536291589959179817699392826219296581708324946445175086216263793916441756355649105829408015762340895127987194848352090223015596438782838751087818427240519010803846145050749343456571262592136405768193222992816249282233712777988606836034575295190199473003577768403543026322526102584969339457861000547037605302970037790849714652544224170208057710472458047846434838998082440718603620238981150874024450049508433300371454532363422532549709332494674382588044076425814730531321094472453582211482547686646972266862892928701673515101304745477990181435969852015637523126803688803709501677475961639106468669270633615277648262132937493177242023787374222919904535493914100212184070256461322579570090803646669301732167631722696704863595579973484927420960817754167606954274876809370188695707946821594601658383239837867340622720816248691139837313231548832330264294651395280324246360554874196489852749650829367905352614119617005924537125377184656073325717801426849541471904916735539639199756081501136812431164152229317378476770517900951481448267761066618858752929940382820353629676731411921259630524492702672908372772964943226156371715022937380717102370924053586711285720545257232478320176555061217508012814197505060889915747287464269924786527453139210553994138706439010689223800101872892116861945971096924475287691749080538172461731269793454065424843404807604855707224751181167357740503961013722663023969849108331228657714210000253221129800315451398285023800757144477347125444418998614462418215770314918732991393529940758431278832992875631394324039871086306185354572825162600658959771285916913755120913552276005528516737292132616901646328706141269342555802101133095573511783439263342566664555128360371233479318012384231465503922456409830995632860490203658755502703396077332769782908215504438985513797628899850142612441362830839505871557190725225454134291728938678051950094885412315370158788786561216920327438918837687358322614800461982215190366572979565933182214901948024343653953845707138136715711235178921495657842174684672608880016842089598562801636379948151881660771872639267923988704970911866425876103570125591479370396184141092418921876048403516170626193788075866612347652677113844940859065993432636469958938904855670181193124728847613119905334228986723179278229880465497692372645742383815726691711505356331182324776719352866780172726917772239922559497390345950007195976400074574506374252873383963357539396043888826537068468978336348874512162480841106177849478127550260730567740297976482163519711006694895886151429249052252468662550445940064980956835826926649242661983590004560641712324991186836861484414228968668410321891651163082454200936072903833278478811149105701026070991548643994026119941847394064744075528156277591387569367718328372179622502948849524397930441)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2198842661361938574202359800155,362205414957760244203874523419394335379246950235136426,1214271058674002740981753396306890189201840,2476095290095274576570725327349,19285512624975228709260539009571990130123436519603058009072124,625316843180706539864244221973985233973893816387097528119675216383]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 47331558327831761865388045815953876476131925102513411542923255823049902788657405866291911433177186906596854269943819873100157910701376695923946830049225093249812180460503069587424653806521562849478938405726611566871939344830992684431866178345139950154902233296139616457032567471193672046861296621213462230312749401934893333884401590662082669587212501331328215128644998131640221232666048644203057626418074012608232585255596064640290441243259775990976554653688537878060206711518693391202156871111020841924350956905766997951425489436126684936386315712500567635941299581328797666316985532652320703998639016338092185079223834342969776033770063002628533091923263373358617053860719730445887567357141704777072157278140332763213885727105181292215473400729287620929553859707663653825311760955620545170229502275447707215917887575416120327694485787451684732458822247685088700454706668876053668636373861158692278454847036540704091765647303241659274410800503573046944025812017693738904367162220185246429130148763625888396992096782465531614629595766384536093323614585211969687611526739251969075261929178207973664720978727638422697577234246558871168055875374233445464922463359261366337250845961252156032773296280309152551241714274805116336034928576587544918179565180841398889529072283356004940256849786941152985360020518977370839996124009070424245334936830713417529740355121169257191829539905036281282528558132196762466862499525763227609395705237108180858499927907110790493994843981693473602256512950019519372619636019671170590594092176269755567377006586783732120020910883352583559312374444569646438415291864173719232229181242276387300618629019281368842003469819850468628831963780823033036030023636352489907671951466771094197820145516185895098975798959911779092620051889818244983427192363846954402793223521999931551561527071031671594622144769546988498865951890158953479159696400723654814277643459141600523921595023082430907618359159261142368271847697981572902533224477470813186098944302780528295988088825683802143841163952205415943569222549217125530210103503722014320903558266095716629625698126564308126825822641891628164392072390887609684349525636819846078498618193076898788427829173534148676663151669787112716011178274466738036219508375265683575973835725651937311296196156437503329108743974015021014370049647822233876823970258155892434686322790320598191536953776608406746904852911139922842059664770027529927290993573983882336472738961846909720941124030155549734736235870059345285157543520448994449383722776746516442355467849071001489595618847049014427246497056517483773038728327729585289896898307082684645695076604806332225316065427590281605017543030482121901273560277918464431385037348740884054183922389709435097392971158541603616371686124015271521487898130569435952132828705133508993096973357526650911975466237074384530549)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [287376531126418014791845859984320644772863204034765559,383166273804451405027224727446235853621009623535969059,304443453767461529406985564606589387883962302661057654719175353221,3367308141019678125708656173981,421298180540672513340478897572399612773857165794101029742706058194,363700300766253571800658503553807757756587545973945800917894194135,19797771187438735099141446534194137,287990618739452231346547041620460637263199767431832839722363151329,15165835319660319678611587906978074874130228195,15543159555159126898488680505091594615707114747703169449421575592680297762520627045375]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1666815870908830560434720846262938926218500695506809141729112555508690356237625237318314715877760432319905109558418614869972114584349233513027270622054239376618410950528561548143667812712856546809976193844673800036415711317034430976247665552030953285214995848204081306498388836285795196011625740567720219684580817991756222682185293475692323032347267725926869933609540140077197708067509362120763928200448898398161693120244730614551628599581365647821879526186846717781473619875291967239877502555141427906473762041221935587834591501563325645417567848267016163787523344028743148870941583832446965261510004976420268673741115198943336466900861038225919208040471240859021960238478565030420960009832932860986949838805972095983271446912073430631796566152047482979360750049803455788642601949703442881059693775809750934120707491416791200025048204679127912020299332527344869234227321345503568858583745800135984884151521711095435684416019416154867255931598982678304778566553766703899630257734400998450820013414437549072322087107272171742243190467638496663207491626242043977118804224725891678025814318552711192505869873510451132645803392299558663434673754994201230565682438146107732315309963593913890100649112500108375025948827944767201743358571090467611897280882037349503188644105189901716566527384816323288676368415617462026572106109041374345655605467894249868895549431126952335006880483739025198160737945309934136564342012584111701217113550990995376958605047412941122671600315086230794108294775158214819828457833816879387162568659529520930514365398737387789053617857351192077065022891278228173562161000939706168792028215255265470018977903972701288280257978507803169940581534257436590803594786686527001874034430893168729159153190082328293038916706543622226105071113675580622221826598189283109241051971698770037221253202989916009658246474762596257037938141148616728091115190405732644878633702246226442959498637830012209457382205292042455634391146115235232888975492876277858341554922180316791284670351534471801585564966476832986921188838408559470448165624206341595558039620930549586773665001021214761599111283532912159838823239426118978219840268261129090700119138840950232948260715971229686903213764065957494508653607349510137176160766580530587854681133168221133854840550497867184425524069474064557551686922155389025321217432610802286291447549964346081830625209790449604001987841528323863198192263318825267151629747403631061694513246878674313725949225841379288762865648871759072742012918750916138508167989889543828531659657272476732748100065693788345554068278794457755106602364108850698377589055854128163662494232482896430863518339474003225222006474934993856470002978266784833692371353887046359679934086532346100448812792073942806720298816061181061904787297502197718710293024106723920105994448404354642884280168933549594441463562)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [261155133310233358740513846,232509124611671919171845610528799629094602565794948030881116290280989833716819,302798150077347956118488531949844318550999999248941730480523732108,275402082836356594457273519228667958922067234727027980,162180744597126237475716571027415819546,85080733846266708632088552369308886309,2416724943979443842336330507665,19486379814653434752586922471720893980636205566846156415591925,14814036153541468108963751459859765634973344154295272795047895457449829279387358127615]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 564278197748118804260894112326098342511955265483336235115064352026990795611923120415455637303414073781112655190707155242502993331982089739412725854721187367873050926910354792764468047549463601428736058138551136307234075239317368969408881751483707502901615716220670451983941964130736488642286424548375868453353096672546128018688674202092161519598512199599624749835003644924098523133137732905133539441018297659079918220349873102808664030935988433063179006179264454428464296820803374538796063960795557575316680715962726599604823881391979601210957065197078932438630675840660716479241851243609058214510425484322073124105087324899230937556464561024588005198300219316935876743595675345734065851863816772300810486466585921139792954590686483136754559693515667956095686913740872955706943560040954380515803404433562073209577368622447952707185171157792971681422417680865554553414546768708236897958902349923056748373439960737174521961377749825338776569488367236087245131209620529493071446283572120873797189943781585411129719639256472527026023689812820062406997128525494102286208996916913106494827570021116592099878264763140171982199664730718042330016826869254373070531379720733399649949202883871196808479438644542025048702210807141285596641866200340739406544756468842892296186018211865699838841313985544123851965380310077804014097517803969011792325314506694403334316260666100542580023843769145139601432139110705741191503236913493834442337276676022035667192439415804821579329833361018298169589390934916940852745998383896036655565428320098805679396595127232242167796536931079659857994767710351688633290284032413128867228064257223035738454403608508909082250087396564407489869203076226112640983849021062282831670491408197624616254483440638732529069100421235377161513709284009373829659818773464219201881472650694573186622433941119491072138170208100435602315765281706693478500470622288194766259882042224469342569449296696370426407911906034048255025890007805838430859529251318628459177211511172596119961126081270453644307482191012137240141425477093468178969935857809333096447163778567323369644545559635281283398334155241080344055955049842829193674902109822955134159204909615882008751578759811803788873372520475665062979982991646611654686972402880399656953295604410102924026056099274991576312246388034785226574249899140447951493440236006375066917286824714490541329889918688085757337742002490928578457205650385266333101265199394265494332482860800267605020812295744323851921380216666596318936536667426842183857127466955900507081724574875252036261877383924700930360172911397776828897363464440623610344887577663542735613716475217365089658730670528919363173250189032935017214861215395018586358270203667377159100037361507590410704919153578995890597226630927034802149943483540657365192367968998807028842986501896083444439497184676610451064746460222442490610112)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2178967915869959563756218246794,275392217611090736380251288679815793338136384921560969,1881862310573575060661037983717,3065281451418257388420662381307140090829857348522577651701,10973142759887880441911498159050068066371921919]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 744716725886833397541556647721354157483129967727932683383629493738198968881933291566507969778823862668862833300865347201393588452122507741168119141616207820777499251776683948506645978435191429826546306745553301432449496989884077478545352601852864500116888798887735609751197298372560702911101425308759147537707960054780354726595756477293548123584176024270363816389277150883867559349484131088934381598275516532420415313754501237379470003644402085792297438115363858176816514818058514543140909755050962110742209425957350684205515256903310528655597233938895096707265994234968235969360624585405206156305080903337643696112465670706299756169053860674039173798035571387933993913362611537646359912333819618066203544582393444664122448500481797269135325717994230116197726306953926104018648991947142316600738359845193100667639349928638365890901515580006405738112534966410719725119268089953857411774120833537214058766037463286112921807836844996708235407627703265747688723999387866910181888136433894784214387843038878501279376520096946632639729268413757512594537027232748030015113777495898914645935483156696472038625724137454212646943098045041415248717676957234796346635920493806780172730394314705431717773598570231379649456875992145411670698291489648252256517610107797198257452872231164389960636045301474420792250339259460280268400957982556080278885052958437684183495459917560550677798299863515950003283197476465238061876904830460396182370605846168358434958297577226898538012928358903757605939750687033672030680818451723795682020430571868936409278566203457056150103110802918278560749733673725318904833123062152584909873890043008491326875769523497145805345319455764395043646471694585857614725874592847618344920541739421628878557210905743365714334745261935526895491813747328049714618388272481980878493364260843180105639361563271767293685141047544752525983060386342864370563401903106262729970885999521291686614683670187871583992486203513560342680331966974832134368681664068089073197932336159990082889889827470839895471872919948034267096514220462716876385350198839307125240660172457816664118833674679983909012181587042423713525564525348360359338554165725754135871992208595178133847277175331636396871503667104780284264358901367696845173022621754397148719712702151089440333050655337641974919399964761946177309932745341860251918472556889852255555955883455164001504690060280851229372337452438606280876258138337142226484605003307362071589787772362194692105815137483912955081027483597741167345252384717948472455295396884076261851092025585063871271669156004684531543997708942917717823316461368916625018795357624666052838886045403111087485670187682922778004007506652108884311764894863336776549366411224139291565581154185607138537838227193408904673729467405459152375723184175890055737287224721545568808392342004581043991030560807698585719957)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [4103663826154034381810594926473731482327607797]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 502 s44 26624 (Replay.Compact.unpack 502 26624 59295590768045905922767672579338523195888701590371500232256081930351533522232210616910515508189563328797929291681970737028144295403529572398490667887935263583517616680847295747625310491147769348194685104792584596686762218549596368874393220357632008316626432656919175347592448016240589005553055990318535348558567529757328870567876534952737418713069769212790550437808267588450740050929792479110537963057728472365818462494655925119464829933211644113631321305516064409389342298074850398263445817388308381220396520207295939955239456639161786758467232151571399819747578505153771725551521715273381953133135461994318161942652887958626884096343588268859009251806675216411639454548614188117915621448638304296106959319779734901151007830868380494247085100219394528504189746099113154033916506886875749312418974836788603684191608524778853609118929538314777147129226581076614050614024835838974274236729481789143274646527858311180519482876016903098976011531319300690873280908175080336793764910239451406541862873496329379476986800752002435521666146488635372728969625457726109653633254734200567079906350946663623105332707525726463908383622040582129134420326387936238158880576052608569225628631303008380952469109476217757438959780441104637522364995591595047923968448314252132862590101440455671825711033256386479733571420013791815782683621066466762309695337145938559139060403433907505175978266642068837400397552618856900110385186000260201951529305881495729842255733365175949113830741938648613684327720360744724236836181362829375335673137610513779762124410660984470257435748996988242780717542788620242411474072442178950528553594700051451474703832310999275692787406281986224522105114111866334277206718346384963843488449040358918246849577309226808723689601169054076606119259230399927053278757010267783461367426657655729026296795154393283296707305938910213733132738229311909166204032998775333278165077463589426327746581660136361034551730448709513855230427886062408893279918942020845487896972228403252449607550250915715134404753504435766992388701741466389000237582474101057807745070246564978978816455776645967489821088498738994812792816748259119289416136641424610922968682731932817155311873394008571566524785387971815098174753909587214555804492684626170403261439394243060215495239960029403901912569892883097623639794317500889679610160384624578198418312013207142944472569529521436135142112987658248847163332531488148334391267470212425187795075385855079550633809510806243321217177240689184484240469876623303850194974468433547335064364633375935388475096515061695594491359927856354698114609739648303809763439485738531814150642836629840313815391342268370921648772374316803281465948626308175033017328199228177069632448316172178065575533787559006599590438779068230123877661977527364587873705560516125781954675515977959061715544340826399963772337524355752)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 4951760158655434267338215424 := by
  have h := step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))) 27125
  rw [show get s45 27125 = 4951760158655434267338215424 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (4951760158655434267338215424 : Nat).testBit i → i=12 ∨ i=19 ∨ i=27 ∨ i=30 ∨ i=32 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=58 ∨ i=60 ∨ i=92 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (4951760158655434267338215424 : Nat) < 2^k := lt_of_lt_of_le (show (4951760158655434267338215424 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (4951760158655434267338215424 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=27 ∨ i.val=30 ∨ i.val=32 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=58 ∨ i.val=60 ∨ i.val=92 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
