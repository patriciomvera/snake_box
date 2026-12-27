import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,59379802542093,332092513292302,340888606314511,393665164447760,464033908625425,340889143185426,393665701318675,464034445496340,393666775060501,464035519238166,46981746711,49129230360,62014132249,49129426970,62014328859,62014591004,278079800105610851337310237,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,138551619981352,244104736247849,244108494344234,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,406868431835189,420063108370486,406868430917687,543208410681400,402469310664761,420062570451002,3268289863133344099724308058171,55572860988,58794086461,63089053758,58794151999,63089119296,63089512513,282920816622902522117689410,204529834561603,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,450852653797450,521227842523211,521223545458764,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,490437756817493,525622128906326,490441517404247,486042931925080,490440980271193,552014705430618,490440978436187,525629111111772,512434433658973,525628573192286,525630184984671,521231601340512,521231599505505,525629647851618,525629646016611,31947657316,33021399141,31409672294,31408623719,33021464680,31947067497,31946543210,31945494635,33020809324,33020285037,33019236462,26577834095,26576785520,22281818225,3664450022650534889795930886258,66311590003,67385331828,65774129269,65773604982,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,60940718208,56645750913,302267762492004626020765826,274910391472259,266113224183940,266113223659653,266113222611078,274909317206151,274909316681864,274909315633289,257312835670154,257312834621579,257308539654284,556419732115597,547622564827278,547622564302991,547622563254416,556418657849489,556418657325202,556418656276627,538822176313492,538822175264917,538817880297622,279308438048919,266113760596120,279307900129433,560817778692250,547623101763739,547623101239452,547623100190877,560817241297054,560817240772767,560817239724192,543220759761057,279309511921826,274910928015523,274910926442660,279308972953765,560818852565158,556420268658855,556420268134568,556420267085993,560818315169962,560818314645675,560818313597100,552017925607597,3723878398533908750322635641007,295011697808224143180173496,398064284766398,398065358508228,305892473645230301950415047,468440545136845,30506893365331175986269552153202897,454574999821002989960433875,468433028944089,3763492480381300689685440237786,28883389355891336869634975299932379,345287726633185,111413072098,102286266595,3773396000105323967916475683044,25475914766627096899847914417197285,36750057930947762262249,113023029482,102285611243,112484978924,86176993517,468434102685939,111950074100,236619865813851644096680911161841193209,32470161148251430588667,295005647095979992025796874,3525793483219698919142050631949,1938453072505124126963317885607733932200206,250568889313218673551303019961871634706,236971304111765484544889130,3723878398533872666546276143403,3723878398533872686337485443372,2416739461273719718727813075245,101210689838,33207976841616005435697,2828570663971066162,101211738420,3477198968457204021,20284875877634163164006128634532155,110875087164,27747505070471363116819264557584704,27747901236672704834013159349850433,3763492480381300689674971222338,252568979091303194586183087567119716679,9501211932943145582610661280793136729658265968,32470107067667943395698,30506972598331164416485742591906169,3909597323735077242,3723985993964926163634930585980,23171650879269461594497,17850630138011716246702509595726217,3909592900726428043,1911606726309908463647973577101,228513693621092714221638108,162183665868291610893845926274540933598,637613710915756868315705765763128377394287729007661553,2416716486811801264502432109046,17282554299597590533092160071176698,9991915451563291974792164427983695406737953279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 146625843690111135917315219483185508471043362858626924003338574001101122443431848861810110300557214276764908112680849543148014653459939398839381925230898483888804823438244268869547159438259557537308635436602166193328195947433169739012251828676311415097295587953862951178287808001589980014586119096434139597878581355146943778868598666142673602709989776348116477261370529728432737831739757092097034604376643015685007981694425883191624461836752807268958073192251570425973372571984542872491271381001090825214927041542692318064145943864923986430856898961970884174245222190404977554870097437441308489519750484742029209728381894339681281247004415503854241846208896521302556651145506298430002200567675933970161886276036271441215665957546174777565043296847856561423947319202451822802062361434552748585840436460723595558853579033866053036374370964153904287682173223897762984465334453323571868032556541987523403697601371835190099290336325456459535825358906592840381816607474271177697772535010297938913103548303739289373196569065503505931637974150800723805218873458956511042883458467957478773600667962856508606654646282011554993268239554372838862613786866412367932703372318283556637672898716240694580103954398571767102280445524399208062623984870674532819927041344642078893653361690119638383372434278289347250574786769332126431369734410234239075713653490854091362408270681990596222015300639299579314490741690529766730029844781287470692055918242383776140799582792216660913431584769077744993038267246167268826685909507397524380962240215234436601972157108203479428288969518643822054339683632990087973593990624479723432633877777913480237985176934280977195707768374170960203232013061492717468656780466151804972047551964743731910564365904610390113304283006975962439202846418395867688790007355108699174705929243959528375587615473167735688948078305863803536438275080697577322864740355689445141859620377514903264502663923419950708234346247523345431220777779795760767414461794297391850602525941723201861893587748599026873919133264720819309278571374546656545149563589774769223332185765334565021503323461623455118967384728910950144037947726536347169929365921437922674775411889774572480665811323127056834716443044129556230096619681380421829692030611954870227256144286529643574593965269730811804989746999663927999278679551926256762739178532954346739434055667095770747597645828707406415302839121560090245821983295524811883780188196277807428517967210902498502376998002641309118168364387205120598047054315598500222964479610434849011911173804008538141778118248848985614606730509789780821350587368032891093345059741744396699233400546879897321473681147407595118304312863159341576129154343319587855985714773785500250309172764095588038145847761870816063271425526865018541010278181009005444483873505499314056520200058751416934686227404665494968999626020922081966131728981951073137196000611110730753358275796917411735080338252678240439136261251479214100953597133925206223953843718274609261606674391094829880349798464259302321128540123232672237240890454277154953249653602676352093827556974797577749936560841856639831865866691988240051291937100521244546248616693785749209552261334927514045999630198470317932906965109984787518123477145463189009141903900442406342854726180802027529681355673570285308167393577234667813212205447970413870845041469619302160177233278483615134364199443373979167900223928210527972536665475620889594038159279819222419466405123382497498788547284876073153849283904802485451258660537071047512079908846441993237825988162205053264289815528029438119876461991082483600966948897111254154579857273013450451625280406989006991945004013042104916314715546914713170396537618350028824964230243171866331534180232184312399563056167193153538)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2228558062140731386156382589458,309521907741522755330183718,3763492480381354750475570647593,2466237714718169757560147808922,2468265072335000225,28558900489820572764194748761084623,301055737060873274921718481,3098725050708693714,114097165011,2828570663970149076,37339615071783410504408,2179001770663443881926211048164,295012731510465797989470949,2179001770368223919152820294375,77833704934874752916277659206021496318735504216854,3603145811899355931,236611995357473429665866564333782471453,25962752096817538851023880478266142,295005647204097169408267042,1377623210552005244576230093286933277545382,33207976830610420044713,1137488195337463774521217262076307330117806600304333744,30506893365324092436534248543589303,30992789678531565498054730271527866,39195907006,24795162540335207420863,29517817253581004346304,29517817271173190390721,29517817271175069602754,30107896891158669956035,30108185121534821667780,30108185147923100734405,3134852824983638983,3711313577287062473,3711348761659151307,3711348765417247693,26861305980577678693326,31583672463447323907023,31584104822205959607248,31584104822205691007953,27451601799733551109074,32173968282603196322771,32174472690159777059796,32174472690159508329429,26566410312165588341718,33650104160455031428055,33649960036470056162264,4143711926126646234,3351060798986621916,4215751927441757150,4215778315720823776,4215778316257694690,129756600832995,116561923380196,129756062913509,402469848454118,411265941476327,398071264023528,411266478347241,411265403556842,27452034198080779260907,33650680691584670012396,31289353326164871091181,33650536567599693698030,33650680691583862576111,48110946184425621394417,48110946202019418051571,3855534333513405429,4143764709665117175,4143782301851161593,4143782303461774331,48701314078768254817277,4215848693592888319]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 22599669466697571235538086181058449344680763829091149638714568701668217758515453314580125249081214064497422843656283892972383515044432566113351443059829092433132929101171789278704413539783406874019939384784837191974064133819768982573343922680688249956067365846541875408768155465359041480632719016911851059841561462106203146910389744285155091690589297623363099058844207766448094242764762977431100019388161136408118913680972027743438445220920767144008859979194117519467163434938085014539122683567764180589810371959223709023702178359973232319194794916130845613678709272700584351454462525324727167156533865465398521297760702961900565341472709397863867351261269285486374117515341570802547313902012336974238907133362068345605286447446515001405680995495320653579633476598049188206222457711747939554058906437487629440395158166389634143308012332743957638155698715769426828732503076780240033573271354702245468582733170876178469818152152229206707251930419713032622588741090921878384696251225539585798808981265979966937235869932360642159019292256872590367313562652150217264617410779803535433225493836357263413046950468545955021955181336544571684739427605978576257425637339427421566721815294877267854215174867016996520283051373234904818227737262690910667933328928529544730986747821487247861129664551182442583558908810706725153437787285229072397522331042548362188877637045666630643487127319786406740824702246226417941771486848127256854504130876767535100764380797944008918087688903561808018249620284025994634655239059387804441996436084464202246263489611710468015692687924430419687047333188950698787826419313293851239010302401787404939686821704849508009108876660726087158967228266471886345754513102215956839692874430192145035916081696439431397105512696660196420855331016356080008308818579095567786055194736690599717219017156046516328677419265310381019684936912431522182145435026926308392880707289329110335389924396787731741505480557113249240894458011642730430975640279145806385879453437750587860208697850880433268867339434020312387238048667652921493969953388046492092951315268592669326254140055669914039967243771152015883378191240120242572324902934376940733974352412820039465661927516100597223451387959504455418816162650164211388867365664024684091254093398407852411294467747624822948587477998997236102315074554987183072043887335913284199070075778648525916494735861179010336129346048924283462007446721065791475590112659000597889013377605344710327658178792032600957622404499638879530598961155303850092519066515242849635603043989358487599821793310914373759683071330753917883669981222955663270260038970299131140758286726544530690404480425528148653710226877499561089829931398818895552899933719650038657753832506487003182912560743047188988319157445876863455506202604747647083974912901188288207847267704723580941715538346301177844739856791288520920924803964168782978250415227356287649026880491253844494193728848841773346633112162452709550291005391827207014996482692337180999361823551987183418013803683018448522691775628113739774829748535709953189548764169696)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [191337842971648,472847183614977,481643276637186,468448598135811,481643813508100,472846644646917,481642737669126,32174977212080062010375,52243088967314674127881,508035851195402,516831944217611,516832481088524,4215875087778288654,20771713134087215073809799312282641,2047375332365407694500056957029581749097491,4486062474086585364,30992789678531565876379095108883477,295012731618618168333964314,2416739460830457272853517997084,2535609505025602480425011156005,19797870205724148533510801257305145,101211411610,1862132127383825342005737649078592110105772,111411238061,102284432558,5709469946223156043013043959928746906203985090,1053715655224404656260171102906525287379524951521137991,19798018802064361204413032713819466,2149321438326321377866848048462,401547308005922918532522605742805748696412360989853236313601971584,37635699906033354151298,92082574724,15543204035607971046439196871132215076296798627726893687872668013876373568192875632025,3289510105391915547441100531162626329701245024905887656784527656326633,6277847120231990955860637421102824353713713786785043682815]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14830207076316261479904584457497966353605259305990620897640565020279192362999270218328326875629884036698882118509723876697851400230781124831465388042481681839865833745785620577476517041218246676216710134107818529313815413287407200426223311210178719705474567080878194623820524929494028379955283385654709775138028100367608429108881701960813806583313383373544486609825952281960075744698393846456870407377693458629734423746935930413127274568440282374319302882256198669164507765788724108857246999982775206179970893782840615147275675621799414030001434051082945809480527472607646824024445126792915143211124379035059059721349479862809407326439945904540112360182390375682144948278257377247499942102742961733145235694345929930896109966831537669428539386133923902873929643487580915206317279615657717291121283617652409003132720098168113745849702085628793403322197265227052625828330809882460445813309744255657809197767455069119960350815547884510612047268474817938692000909792934816777510495286834176011934058641852193401490598876099287524134901930948936887050918178492050404651321793468179932284137014864079736280444778879683616462412055357573193392634839988981197350903214247365487382568257187665936681151333459321675907581224196527786106872017998847895109276609755476983852225367210407098358925180671696669731141931008612484907900576974613111958878305949013420276269883060486755714524460418319947287082944351020605393820918881574095203595970062991065877813762909194080668666315939403235892111725618448621464431460287577275943344472070602110537236101504231079098875227065806907201370012839261200922308039047767030207939577512715754917328305582782696707126061725569594385156764448260787647106883670950935394187227829723137932065112255196118219854420332049448460745144957768593933228848912836772083276898528977490378839122881390352085462502060900621892999769877346763607391988657702664392462397572298843068903982717843995853422374265404530996484658359977014989310938870070831329384012630276498904678217358942081943833773557851911870399746339695358351789589733973785095400249799351883249121596501587288068850877172295435323209585974458307858827410995047049214293220216851655230250229877860652496464995304911837781523118620560553395115801895673869121254165014404042909127123655860357671651934592619618811800927470133015558581148001938776816915049916680672111331981690561476350685403600335059754988349384469196011906486393268247831953864831359186685785749839831931875951422730400254482255400772440326226193458821042478950586341246127211633844226300800279135833675875036143300475952126199435011308883072968939047288237119542097776073315007426909653320412628583597166800072315892920451911594472406554965617252619792491853900466180985053230563242111617222543813865258332324536118481011356274086985464875769552243091554323193261296115037546545835953221714481214438004092633602196525764104216985662004214)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20203696715578226576055978371225132,32027385062549857801774,2416692306082340262381890442799,2466271571725911845520245134896,2466271564641497293737410827834,4169522296563682141103287572028,3050424501049752422387882792509,2466271564641623431916009690686,301058541002038669656856129,1938453072505124126963317885607733932496450,393640733709892,30506893365320402961618717065877065,745383749050159555478813810957275983949677660618397268,547623098324570,218002235469401622465695805461166823003,3981650504696469084,295005647258146966304593501,2476113429001218344078231377503,251482546378110312668206688,272039746142385536235869795,113023686244,468448596137573,2416716486811801317281138251368,2416686261453242209024809801321,2846466286233032299,36750256177291491481211,309522645467146318597035660,102821303955,3793203032468739777818262509204,696982703330798930958641585321491863443094,265987294976218825673774743,22717170354137377332263135847421592,1137534236876143166746162554587711680593435369649477282,227301225864545731666089636,2109658994280714175353414522541,1388496958548881500465190639003944322733745,730407739898835033812693113196226000508127316804212734,2109658994280588074563848148991]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4406939990388709004112267827239907056181704045713932881828978373818593886283167043748830050138047667595006700790475028402799127695395096271948049806461685517401895627942728141412442354021188017773620403367959234447679963154835916202302768077096388980149140755876681060941105689217768006530141981053015721566107569248757491397255435948812019814511725070203631107160627230504601899787332887283992673766729002024819069798699784297560843057547613395899284213515138903548059807620483329331515129000233603868648789314212532844426768471282565023925766640556070908478220103366565507787107475199766051423369064954182077274032836859484743716200983492009000017004829793206108605233123600731633304196597714641342986169744413185150080563942766675765830861723975003134107024043283322209333023647830187217645090599866094604753579607482417495126101805385322693779168418331981796803113486085835852843944117930259298122650277637275763076992117418774728615263353645591396165645368376391671469044023958895438604736030907065538039942510887628902148217705556710857420857851844317812318054124300884199196334619708940964532056567177626985937340368353309820925201884356407547560248889577498087666290624954229744991316326592293309917376617118059771590913870957742713983706725731056732164802236489662692560170800072114388264069554848628963360051883681626924160276327588763168232703744838936168540616735810005438432921947575629497442044199460395602350712977179397302041573601420558497823298907991116660905833738777367593729061026188707598560232984571688179650278801595937085640535077508977245441801986558820633536135100343750447319075844574762205070632144275979363480208659799419036203257490183355156869254649964869077830576475465276232662330726796211767867573769899580013675787140120415156599482823408202110725183821765690768529188335210713081729592871599774232406107655678489736955318864782073677024328223325855440690728119131741212371054317787869468931148227721958276808101333710543030908126539338319269199134500666820631476125985451780523994193702046640678115606926685118939422879596491487166853348917884714288728481497873254088686661243060020101431731807833577483376342379562630006362318204302185795092220306570024878657728200479697166976122433263549935424174500514031953710969704091440427652015394033722485603833618986356906390719508579368530996606009757455635680702428194207885122971459647583410524337862960351677960756307810577639549131204186921513363187910239243958543048870511423761854504408427717381746032270023107430858937880153552421839829444477459867928498390638457548888296000554572870430354659231183921328827528981791436089152791587545777295725677821739581813539843675195660836868584040006981039254075505510738301315808658979825940577923305279570471875069179048917375792350631045915510422196528150903844491892805623756187073709624228669340793402999687713383577533737731941543730081592796189413643669512)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2069121502376488532262019579972065099388949,9679683183549491135212634941420743557280864284,3050424501049698372590720620580,3723878398533872666537954482213,257530126901150262483523642,3405101791461775419,4233764126655846498,4630230433353635939,77833704934874751293358069906780189821953888590010,297428516934245611226208443,295010370129103360006691029,3733781915305984529824146790614,44196019524696080702415056689382932683971523903252412722944242,20771713134087215127826616226355443,166173703189637101787670385428721015031,309521907705489559727773944,110339332353,110874171650,5395021909155120898878137259557675286118046277167837976843,2535609509748563508814213519628,309522350427347328759077133,20284846161032871924516318848424207,112487012624,115168024849,101209381138,309517775202462680950511891,48414403605211237171562363245503971796574665595591431578818865,2535609512109710710468713060659,37783526058004213340543,28558900489821458225909292165798272,114095856001,85080409416844732296273599627350251909,46773628130828035923034729558531659171072420977036,573440552268945655742547382465987849833738266823636437148373040907983738608309387704537222652379362073087]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 320029016271531763845488260773133814633626947621390276187365424069560517974346124892916142126917318587626726257218250285770958661549654937584387720598644209374745763317726961968777615892738727249698968351291019700364249198177281549875313380297430923395326598692832338788544324986357060541621431812549112811019380579851555463041471529309562053771478215297211379182624899335219214361618610252916667575789470474049875311422023041750038985025712637795610441827703392815170821215861429570861644029362322287995493319869286868521022203744924480732103612983860338114092130930564979815075347080241918168546999460596343141194961135067017790976500668072521488248976877501315445950038532839625045970565509155653603500521722048070327579698147109536362783283453355160849930750745103226713428047498284483332219304206961648943535128223686093758605019171429086350203585937068189306880950195370310355160854769077010718832397125668046361248978437446774440339197306773055579772684427163568628586230622761070629855219157926603356070533011753809556947841192508351218488892465314071529065100743416527057537493182213086097458960102347606807238739321687351055663221696977239189370450672382904794347608285107528592031190714232106241318551359975004549302052334957365593918077394560430137729408480402255553493510110328264270358735865572198078881675545906678743221242751588251120900700328056753031822296481342127625725461230134638349022105479144087248910961206993416284610518411552461755295012301776030271490841894531416937850798064427827218829006129128920048200485748958948929431539475666783103799215027503378921092934153666818733890406187085926928091750874458039144282814249957275641662718519966251604741057450417083348569659396137828048719988791353492762413160020984760090505506501576905356566785935835940713536649049366171095915312851283214732414146638340732855218075008525673077354462476019764620096576427101815646183442356938061781794299527999370807934030369869930884481693091843352135200028679185992528229361175448919051345561309686492777142170768702336812550084202531918278099910275340406963492631065600448568733043070714696456392570552502098280841099206991116720636917446635582224516515528728459804550252789923542096580709179692195271873194718940960013931207341813514800538598579151347878835374488456748949149282493272788758620786518260692910186106258196999833607679760610312567937870431790080373763579540463189975398854547718820299800498070649254988437109149867509188824134626234858073848376991929206438021241927306104754679519250251864351681355689606194336187173875110917130037554217918944245951122845632923070355947975463840621268128936679367823673455748087914962224456631860520229410117339824538934058718589778307936837721095576973577052050724349601872433248866953935461679909666331843758308031583910537249622154539328530808826877626958211085654282)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3525797111177821447951516572220,721428272813239687150841009073374117093536637985069629,170161711675713076072135289223885757021,20771415992205140432098727211342444,3773381491076774974126438881980,26612432974071876165585884099517151,101211871977,3535711512562530955135843834602,2416692303573204730794384956140,721428273705269495092065934734802847999471098224286548,20771693319789193640304440762833751,721428272099555931827477044493381421332678704523484006,658572011063934570400655626033983765163625136356170605,25962752021863400147132921242688377,35340298205538540959489578908131299614738994150033062047644653051750390663,2535592584787088904005767175048,261155133526665655663467401,6106183663082871263309981887146169733146512573201551825896,680641837260686655609687063741226869496825,95841590267,2535592583753909079911220321276,2303310207585858150413703923080497328167935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2598346042670805950339913328877715779166597195687068246585201086946713856707047957306294905108826988282927392846626659943334031877284203360190284982551947985055774253130643011317642328600230726098165351970670949347331210000841099166923859789292528773595873103122443038624073405643977720251210544534154577101051883259293628459235626018825419753838267438930997088691011789430373394027037994811003284458102277609978337562321056839196878235374877553457925804688550202901632280892058026437078393670221333326271850990297815942683886525931848630648626027497690026326766185101291920469192106277145390090613820712805867947574930020780398469276223932463150962099117370586706324475648630498690754081329932038332027644994022223565606915636974992506113079303809034641087875125230468135028586996158684397984346944620321834604819653926462474340111601153136699070030894812981095992600893932968993617860474799581749647531128564328487560859754807954914687358486240078067226490045108576394214430435559038053158966003423647904852966056593941220454406107373458242464163452464841461430885034803150924352984102100432003402473081286610885549626937631347949513648234384906962660721295413639680952642029418580949929234302163440186018201794241703983179520877128455616120984080080282540022999114402221163884477300196999337596298161784968466621956191853174644727903406000708239801194452102685909412288954147351131427886819968754765725153558847669944320527624682520335099795498242318699803830417265416549579808494948862103566884269497298754216394717979126938489654801608210422430086549702889961728755771942735740770832644884332546534920941577762639497865919793987361559022713543634186323004549309944213564954670754517204916943885724873105122827747741763639712646105634084930440033641881302059884647546362202200506455491359713794188425033910423915328189597120096722932160692519025861852001634689064998064595673628431188049920308257334974156236755208480114173615061655024045898072585794935349411751995946855728160961215431211444584371417711108014466386173224384258840924871640783839052510781995397701082972107899288451582852456206837479371297898809506784653118848912995706395020762429971879467483585183106617954986127501361930424524082190516653408198126620675469903862085855779812627736278037266959306705981959202441849304865543755625289386943359048141967106238854222824154097907171489400229457656681620781780525577514925359546947323715527716885471061293441029339706598291836329005375303220301871451649190518707215250929369792045093105381815278400166721802428468570075055662393804602565349816950767018838337938860373734566090831409186695968136453085615341369082878992753960798867626296593509536771305071573536836620171903405670123240663837148036535013944120787126142643939277517282846672827934516879927377596789296081802425025961981)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [237277583079404843588110059891242179586,113021459459,102284041220,696981373615926288814909220071280999537674,309522350427347328489659403,3783299521305122741461758974988,3783298311640982981925326920717,2047375331797450693488095628601432407678087,2416724951801295813707712208010,111949290635,88064974621527821761970675950215441003836619726061,275167477691614204853775309866681638134,5395021903308623558915647629576555138109559823621446802886,409779651778352107008614958770393434663079245346225625452637691391]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6558299453835797326466412428650228026006300672626628062910399857978223066610719308998794367270582561236134265152655406548611936823830560611847986479029452193321759306105176046252500115154495312532336435424606855927374439205742397142432836874997798497374781903448402253492724117605659124921658953497552193840858491439356965477215289214421570533503381441134663105908752131987408601911710871916761070164966002382516201658139765389223453531301649818311640192672324705621609871520136332066159518430250857006778352881378505448400145457482630301627475437589341555763460310539517100586202137446517811284547952032221529286195254451492232492638020848231992063793077160418988103660663093578119740403413853573167949336969230969037974149570595015209944341310064872059144415714850375325942930221774352140881951366310870399226074530004251373966709888069286555692206244048477864968152434531871696176689808210384437290159483121604780436018547013503698217820166507569111437550417024688739560041058292948635298039002671577135951917176149291230213946979246693777844884390349032135031669485020211383150064889528024344013234027586234844251713062526541569699907071584837401287529499899607185357793644964229714497109795196741654972125267766347179118697546188896459964875305494627304649031627086249605188948544497782029955251636341508220931525375420937007020041984728575340737309664866032758585648518657750995530773841564269973923168270250021258515415221519881469566077623373991926465352339301544572597255326549513382154287398729101946125669584109489805333040716210131257242761495992146680755378208998786651180275702993805104976207373296850360810647833806797512707715039759944413594772632194854140597180784693890290364598708334225583666868690377829067279360268648050633003045285600532466463417122466558354949932339572619303798839452092281582395817926703818564928052820293639791811084656724961310353229255993567859737790150745989714563071656505747294952881415451942965065275724238447642028804100777900469864655066987256418511535646732384429233332612896942203737402132391701679876265802435415815774377928879564244529509796446001047303548808759747127813206016106259639942429074458474236327954876823340881792704250940900075036548357838035502421492000768356837005555812303112865382672673907840838910626789263307773937586285785564088410274113500742237096789589110745498235542393951291865176359484575918028165448239031029526364093786356755321480939899356734364506180385554347762025221619332418367986784466897744443131582692296657164134896785389920936770213020664698460603002581993238526188224400197953067656310448014368861335127865466549790789200647133788394123650385984320728058926377075932783502050852110468983600684034044371129717755034013491236444620734761174272338844180117288786412)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2900663432448319013,37339615071783410507310,233964330687431858985564340726730333754,9500972340920940198664779059389069566684012111,2466273990020326953752115191377,30992789678531565876407676505529938,302259202013680962824379989,308312096280054001072414296,3289488711220905627332144425474009940418008706221840021831565689069150,2139403405146746744934171713120,301051014243997462827769441,30993433484732839216586597277998695,3621230590160051816,36750112053307322605162,295011697808224134318661227,2179001774795568617424694124140,562781538750157877628626299735944428137239891130556019,308312834257920928134241909,30506001942105612290022095569297014,301051014243997454774673015,3451282953449309720309755490303375199031867522265067633921529196682879,110876401280,92084543106,309522645737434884141358724,110338547333,3909566521305734790,3441099793833664135,3909566521306521224,3333000191993847435,4558164037853519500,86177914509,115169992334,111948766863,101211348624,309521021829358088429117073,2900667845796961938,279293744178296237845061274,111947718301,116243078814,3441099793833467552,543216461880993,268413411711560621195206307,305890702523649436389351076,413470488450011326327758503,538817878433449,2139414284149948771611616124589,309522645665377284733542062,538809288498863,3367343204000553657863777164977,4053725690921361076,101210300085,4053699314453061302,2139419128709628192471013138105,3733769825604958437173826887354,3367337156567550485514051788476,2466237717226872897385677889218,30506001937269466253670415752502979,2828601454055202501,2079929089491877701312470163144,26043881727981985266321210938629841,3060342529211794655077980970706,393664624467667,372358007887384040822152917,3477168178373074646,3477168178370846423,4630195248981483224,308313424607778891958722267,115170385629,3981650504697388766,3723869932510838033847187840736,4053699299419365089,305885389230775280165592803,309521760131528172884664036,2386991418316611182935186611942,30505942512520507894589773817061100,547622561390317,305894982708713084797329134,30505942512520507606339600282033903,4053730104537194230,2525703575124884535462131932920,36601799413621196594938,295009779743183624014012155,309521021829358072054554366,3377206820907361338047855206145,30993433484724132335303426693504770,308309292032646041167404804,393664624664325,85075865770822368599975559560033869576,268405146561409287078223625,327668424646411,2337496786336146917072230194960,111409930001,3387273555357886358417650163474,309522350427347328490184467,305885979526554850129714964,2535602258555117275268959969045,30505982130228542017157719531495192,3783299521305176830838654836505,2535602259293131199588933607194,658861771611135318039917327314737299070751,309522350427347330101255968,658851136975565636971691910924628455464749,116242685742,301054408678979835053252400,113020542769,15659604967093457588579049094684467,301058836167914263832043316,301051014117890070554484533,301051013685478532941750071,229719520333741153487626040,27747495166951048833777065364594491,2228553230422868340097043963721,2505891698054791874441326796618,2535602259293131225977212673867,2466273990020489103136084238156,3733733552221550857218802982733,696978715159736631650144885105955707690830,295010370147111160102133594,27894305572724049223515,658849143133859179823835915022408790712160,4323598591941189473,18256347678913287934654244387069796,1125508632103991030462686182256869025419969172814438249,37783417958417406107499,301054408534926234663264109,2505862676308218940559023153007,25962752096817538851017276966018928,2466248598445738116050577989490,4630248034129551219,3855518929074495350,4125695326173929336,3367302095947641991225313730425,2846554257901985658,15659842680596105442085650321678209,18256308055159443653868521228509060,18256377389476297719883186290270087,3723878398533872664338930376584,3723982367187467326339911819145,22717170371062338806881139238248330,4017683700299800459,2139420337929748923379275767694,3260977809439727503,309521760131561166825889681,1911591006289756746950906519442,170161387157154585189711884206973067160,16949922185389086792063238585050590917808758692,2476164204180790063686679863205,2060181287704392399250813886376,558584391507881,305894982168248144163708842,229723652836803212342009771,2228553230421985696149980946352,2505848169197843091267099697074,538817876074419,4630261234711535540,3405119383649787829,14686049306118177408229581032955831,696978712888096815043700384670390925533112,85080409377229438570808282338099339194,3387150241382492785279350120379,4486062470865821628,551988664082366,305886717450398385488666562,170161874024146978508079233787874287563,3405132584231772108,34399838300349620723728113476444112,19960119603223666601579153784283089,4630248025539616723,2466237714718043650172706365397,35274390528624593084374,2535609512109908829257280135129,3723878398533872664343494795226,137391190420599654524171460926016194129685206802399,3723869935315049426208776003553,276875892503038181134442466,16815404409903687393688016553646282997443993577,19960169131705718057456368527974381,298640689741153570307317742,272040188053505202720514035,261158970233148043407826932,464033369694197,3405119387944755190,32470161110855148249079,2466237714718043645774659854328,3525793482629348993020049104889,3783299521305050677263940034554,461828554846755164491030523,305894982708768070848749564,253902021222753659859345405,253902021312825652406755326,464033369759743]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 114147056155048159201891799859747332411264510241195075518273874077755965535269487315365667155301942697439881800543147610298536922525386071222915457368720696567357194849964855144602111248170347757294894068922909904239818803356074454508949700440470404845983300035690733012180839765613622889646651801307848536548494309829070667478911527595383549475487769890367709666886389342805150842266190510056757528625826364738942460311285752546708295582446678492610389090439081424980463747733154631993261299906502213233888851905690130919547182433787462939657091234292560716094592578529904906131357196702276109040711786436203211356654027991244763183300319933358576811919463869600960919047462376523568537892284129382934153735377955686741559417442621039873160054359806160707653921348750193369900079305890571698681233369396578224095207358713716547714803718235148124509716834176214796951883204848129823631135245518357285845210553808585222484576221420763462521104254842582528125952425298610411372066193867347629361903251393692698144537294044783881273379985380344635266733037233969758375339396530117296427480471470085833721223776401532784244822675844984514803240138291097061237750239517141950802190776224637507429028345596699614465146874709082551000454200938926301558285323407442871944642979198431572134369431936509691544181743631963841833902562089056146027555553912796518915828959934814763117207447029636596160083550308909288096831781932462174869872639960716380045754306515130123591042669638465820711080174443539343739082025965221077558134614939164988228149941553475669396935280704803871569741599976816768934038808826936845756658532128667891591097839765123055446567479234632954328396908216564864760726412877022787195790376994596715174440085955605243332782032656764326526894703517040036196058108118270301645411640011799511762275513427092024266240790888296447280564341846214615618139694692058524011997003087418749713103967001091403920634249160282656861539722574193422646360719657381587179523809531101224243297669645401779889114640139541398594323169114244177798831660803351088264196620780121835854826324091778418521595666447387886717771078306019013640442352250485639322496879964687972211847769026303981675893287332455869415279093970301462394041590508811338871829145788229855096833954348106449770875913855865192327057544442054044134393294775290126538155470280812906355838040793553586160092915561743998932923344313020413399106646550999397177149732664020756588511427215372429891267876039627664511408615499830581075754233155067287143063992455970804470601324128325740733935269535895220555891510608664391714572255536221879980424247925719426513180378971699541819417417926420667749217667241605203185988848970339302300888200683053969573289690176754718483165061122696320477120191702449959232549148815489426279065189117854818701126792528835374046262291018620075566810178726543891895324221974409181388078700524546043366651011615093554084777093097967441796873961470770263632580180053998946959805738379110248541915923612705424918371511865849029182600744674577265138880869999018457139772037029488542890551164583821207682743076074645030807065903558692890544193138757368778042673824798182885269337062030268749562923890016284749426616930335156290813206368821122802373419483816223263433060686131007142805070072635760550840642896073991262452474390802173412060639951277269936805623645481827887815655104223881789224933132083851280972126050464887937317548744107728550285346386678904762841214890916321018660917013534924504281260071860778499254126977456608056074044716009857319155984382085367446804895741)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [227301668694507496554766336,301058098532389076026007554,3773395991840173693419876524035,305890112173789270858407943,253902021276796855387791368,25962742186043669650287302724788233,2228553227175755047148752347147,2505885651211994240328923127825,261159413819881673613484051,212689218214041012613627259220384555040,168165922382542031209002784850960850977,276872497293144161027924007,92083494953,115706929194,4630248007016652843,3377240671420984715371491237933,4485992089236021294,301058098586432271553437744,165507141783267514213567019254441713717,165506411458017094789034281427580100664,30992789678532008598214867998974010,29517763210385475903547,301050276302176912354680893,3179184782133857213492353769534,4630230441943572543,2525669720921750189614031708224,17850659854619059009275737274327105,3981527350535790658,268414002115584923433705539,33650464503393553621060,4630261228268691525,102823141446,168167706273830821572112055185643937868,508976661703661302822215758,305894244658814945802494032,2535592586410618537690994745425,3733767402735228284338795323475,276875892503018377040207957,2900654636356608087,23762162853617411596377,105505988698,3723878398533908695342758240347,308313424697861878548537436,309522645521213707139391582,2535607095586705494855033200754,169496123834922489874507003457547804878,309521317409670403855229135,31732201119768801878225,3369037809536082130,2179001774795568617424693633235,9817686608908242480069699531579608,295011108088938316237152474,309518217924320462598316252,170161711527160271948743985524848074975,3909592909584802016,37340479921228655141091,4125765703511384292,85080409446555291025315261403993481446,24989127030200700483504968248893672,1245245808433158783942446447983615822915921946709106948,32470161148255189770502,3783433712218764044866279121159,37783490024808610930953,33208156686498232377613,4053593749522489614,4053593714894315791,2535607091159018465829089354003,4486128434318418197,3763492480381300687475947512087,7002940372381977681120364159031265209824682266,295011108088938300935807264,37634835109301042651428,33798488866542830002474,16771385549389606205713556529441638531110543661,30992789678531565876357094137897263,3783299521305122787643125899569,2387020436816935488611519832371,257530865419563517665386816,1393964077190173596047091837218573157540163,291385068013400438760284484,2535609509748473419240485953862,2535609509748473419229479870792,37635573774458804379978,1393966072005891313583303992896390014181711,251480184870609704674926928,37635663831053085712721,20771713134087215055784415351218516,227318677565578017557153854616320647511,302259497341747723753038168,2900667843649479002,37340551996411657494878,301058541002001273374515551,35274444571820121530720,82955772257,58490900147502390790198005455852806499,170161873984538946456008863840242540901,3723869934872273547238477406567,696975387951878086046353748768245974442344,28485213984759713997164,114096775533,30993433484724132335303425351328112,1143502278812194767938324858443791855059427739751293300,3729330174547206517,472846642585980,1393962083591618358769424305634647139459455,4269801720039973249,4558164054496518530,20771653705711036570010122649641350,4486062439458414983,305894982114204948635263368,2476109802223759482598521217417,20771653708129330787032541903135116,302259497341730100159816077,22717170354137377332263135310553486,1524614557614944906539621125509312399679891,12489468230074614684549103394635017948674793878,3387157494051966750919270113687,3152895787706753433,13738620298054461313885115237059477290586087838,302259497341747719458070943,512428528083362,5709682301696516845443603174216382146270601645,163513948826715592325604758328233828786,2535609513438380744113234321846,35274372424054317785527,35274372443847674569144,33207039987321870983611,272039155990525409867768253,1377623212498373719080254356883194757390788,30992789678531565876357098969735621,85080409446566175637804836508893454790,4594223630059446728,27747218134252147843530,3387150244924393752633693905356,265991427100954327112655310,308311653612226236653707727,19797890041791246993900453969011154,3723995678507222218809292890584,3723877190198438995841274094041,261155133526670056931205594,3733781919438559667073520116187,1159744120436695243329573154677140771938781,2535609513438380717723344642526,75532096136230525287849525084332865151289240773884505653617134,3477168185889268207,1350403279653846333291807083600019725918719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 88352368039585495807464190357954816770705294399845999331866929328112789375900670353320565647425066759862025117183502006258094289108046349682572287358435236968887381493395152135309203784650482930661574056977230512433641717274788145920355877876591918250310137731324790250196475851872519513888354642643187464204813466752220339728685531779609712450789308701599603288085854399701267521735191094234695478014563723308541693847689246437602331371116935459188220425292823257107676481333607664509969167828384143652753778926601288015402428943954356656631610114352350494024127095795632758411976755603310788723964305571602987461502437211852624319801275484882591676000632919516941771274377024956324797259262901793649488697678694929455551607959849470891547904032333469912951771895844988369165132531275550427514250741160927411926437658548947865331182519331260040142546204978696044281919126117881026981859608036575830844418396156245657481368943656793098494812762452293620001032965653135068823483455814413743544417694662030244021180349517195147606220297438297418349015100425396719805838231554473290111298965876182957196378267863697621971959715010785984616183980779770783971031282285244420654478881504850327515716897119115408430397013019333148156496996185316370152985748547762061329478511752461577170870702991150078684220303785958171748814803505297616182963775019269455814962667475566936000576312328056350252594350012697664879839363559447601499694290464736412263276421470377291364759956009862235502065886171087009612138271088957612569593698013609638670927993172352512620964421613034873202916940526732472538616417253421667340428837427299354114278600336663143845814500814055423712887053741861097667152145091428426463199723890938072142866890793347606015816673011923827807791307110275272725261739705632561657769864525782193855751435183210267929387472673989210916005863259647387692330795998103482384562301139383836199826533997587139789131097484927544817453920852123915607607606253965749201655066087605770668146644879378220289333718537261415509071730716994026966588206122819821007975544260786813160914053470961959705778458765940481527569425377610794210914704432322333538167536540588424848699282978960506899842664119431364594456215588171472933691480997120504735127846108868095697152064687391469333520047419263766777185244904104854379391684466708561440892108397013052374612539427108247481405637990563145845288623758848858943234304515531863567153271379496703910447113281972729262932980973458458200495046024934897099972238915668876630923630536820208895550251978314675476116077214792930591045353338562207520029205251150551178681729113667056551759536655270893369517132295540888028809049590306711095236835774699551432366277277561750259591394813492194110818065779931298341498363304320401896763013600870213676950910700243033989598993961874636484488925253643702277176443388869337289744495596264346901933829358180376242480510742360749168114733115114027635334103317512921307083260442178635964692568973246981678123190853081989974548903987146269693827406645118003268869379854905197955397009533178917466347208322409521235863717202699417208141625562314580366334395599641979846622028652905878569127307550317065289133135888641853840547971965814770914166579638556458789118757119052546421054757349894362101765955894168330324666752766)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [696981374102783347463882910898697907348147,733405280515422043128264556091053565891103081619891003,2179007819424666690570567656252,18256347675286510475810356862952253,5397411971243194900738650048891019547103503279,5397411969249352907061276239535308956682986416,673530479117580098466699459183130813353133419493368754,6008056060540857626373982620257798112232547651077267891176,1889944935995270241759649718995627423697475274401322859145808365271672213490934783]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 339186796791598283948244525962584988218400898313761280889923095538163865638434629301834025660325456020081537451143123707575802659857422427104851328994902075497322324833037463132862381614308757922705044896469581913291287707386594538955770319801206928400148239380745740113790471294963033449917079337793953860027819083419333811911525854466241437443180615399693898941604793442940654462599313204610013613450119676262829018884781893237413181014852374374292021090764170297965438929452861225601848125146289052279202239736230794417891176520097171715834974298419177437814508599733773061452517342283875178059425370035866562763822713705895723238912212589693520386219851874266974091086178411957093780221679536647022712822713468106008997952121504575571039952121687958615342505616514968024432498625036279537872093122074180740488910617212603539813375634623226325526991239674699666596160573117758341329875278699586368331505700451305819478815652988399008926586434498662506712682029383512554059896988380775426255267059004367956372053979168387028580766030773715589160408684746297313714528422676268082800985461267719055432720819511479517517011556018958641066635762094690782153994559381543243250091843232858395072646755537539555016076263109300758434198275388516033706253444837281710096673394550080501435212978887073474022368404260038207124137215459477531500834448969627823370076464559721402431755661221699517105955143294814846580642611120430797563898401455867730543813673695540325711368121527749122202426697426158580995043762060107290996409232722370989355698956667268111565000504559306101177852423619452822519524251848184808324968169594539674288494895260552008024065774858970921502360423230501690088872977354608187289622557031319550940947018248214763237138342043140509979937786066920167167626237894940223233382035972857011697957520919150414693188194110807360213943614689184974520134335264300505248075977550438599681513936058167311717890105254022384756158044223998298227906551446556133309110231123908404703649457700241453286268224622917641855789398439463091514424420599681683494901230073645520589776886743285695363413246006687453598848408989930119611777089964086250532067305728635724994201214391426562630563370709154945563675741962801264966218429787918704353369518056578623477570084826521162266165495356226924088451565622546506894956394345448952929910342214840080914776754268326415887015748002146970856866981531770574298564512272926440260416345426236414836112049954872567298705497314123214941101751026330957876449937822077206187696931040032780664491003677864174126622488239958174838042052402391339693465373504001224960286218725900196768279922043402054593608151265340173620618631605624956402912302973260588116766770653117267660822206937023196665777802815966639571516)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [89527011781667727034191566426367155308949601362965,3050424501049698372588841575447,99037871497972597988030377418301285419,3050428136091370625695794996268,253230022780947147556602818975894250548,811318243473650799548487119374744941143096,502932032605588156948685881,85080409278156758284847949072724272187,85080409446555289696609179166680163388,2525689064472805861821340197950,2864621454982063175,696981374102832885625458337764288428254322,696981374021653717518251031100181190550646,2535609509748563508813944890487,105019397459156566454308576113694745721,142240215299652394773914240257989682298,1388501613280131897312077593726989168682108,85080734133502651802055275002784916606,5709649635920062280552764076766525960737662084,10928590305371247919565994922688986986272368105,30830530399284500837738250574931434,4100197654363700845700882998764,7706921426646162971191639955438723196523604593505065835203360447678018357223679969082162065365238183944529407]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 73250141703923202628514734420189604560013797352070670186757427332794971937672688901437393272902329389554814287363784512793930166406331970410776041061308199309541130308401409763487937267108571836592112232276439876387208572362450708879185395765492973531250895009718950684009603036603258512669295448691778969055461052252211572295693959885992432245071572893713698322284294789045792461871963271283794040415661026904005322254482072085922444289650265405706072411202619927638951114227614452438116234064402418071890108973861529196989970287498607695591218723292465044242587720651278436977771607236375480116737677015537071943649102833803533021513082715882156818487032906006190652686659340469535561343833195174910656126248471181960032608920195549974911716962121459903128394994710503395918494263762579980845229675886296897216395923130432949957688958271574226369543254012368356921191757031942202443876653620465436181516857283851390196532408040667051378511964142212308839731569592744757509717483524929045419157393019377111253270358755560558363129114558491898061040331070981430887488241997572639334973908958383911706501008688952657794798146991248931956635529103352889271799655402459823047586023672061437240758415918639578447244103409257285927957638593734674275343228315038850880662423522003867272258698472860184044235456219898616785086649598503637399628269855314167266236502728658242520026395562071532806408755812675725508125873553082392590257642878695919234889133702487886893234656548376065620487113053970868807416507011967243922727965270267396020274270115730464896195162008348893658519381472348791126357283719649086875722986578576756459666405970905737718570870914622110545319255463750685338164416891147445071160409225456298906594250178008762399039642171617881998252923961818265034857235336577963894755133308857933840830356953518680469799600230784148044146493676543461923988044902937159189268481883358043360848208131692602255409997209428254286122056190272174174980416336497288919178823333089679719277200366787854485499577077695665851930311756005268304066487997946679275456327327070090128765935625234037444454162231838593843157179385199356140879842840328244556649571844484140148547042766955984059699580154417004064442429294937644452590808335689324948283722345728615736703986425211185865618135238445213064367637322118602242094770150260965407325853400370648968008317330781200311902712285130156884173661554566832942911062077644221376987332299832624552048576709908150429023295628637063864659598945664414945691477847493049781156253361353441497744294562878230241638791518755170694659474582007416948179938080523999593595432203580449400660609047547111030861596100761695258811221020038273278725585852444820317590587045036668645693997177407467298650733976439408702409916722019415265340139311047457630909550900350370545586539208445)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [508512135566688777046998038276787156365229955600163778472073340477,3437809557915309924418721894114656377385830501933945130280204622210693,2535609513438380735317409572501,3837508939080607535,265995560126508718927521585,93182014885527433664587093089130438525997280143231,169497097697633707674127224990917896073,51227354433116865625502743426142946342172587098256305130842071,827624544666152531151491254050409543247834,479175398910830966489285193379050299205595,658844488645086475197946986103023914854364,573444381059212728127140273493675630687108225827443685907547007755198406162958612233903839544461262202879]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 466371988040979363394427780857448630881314369267712703098275700044471821879925255580425380512462999392489847745103386749147497867840538003359154539601998401031479183473830674894371170095844306223785480947894922433739844586467050462091177000932295654006355407849457441365588747073928589452248394022577015909300412908399390131364458058613488519525216433635436271979506435374213940748724664728867580711372817018632312267264290414535013067981253274571164363377219770228832208810664482204687441198768128604863999098800543199269099744654352786031238917183888091063843063912295455501576698501597116576646820016020622239209132817295583982149629140839559579188647635343208398506485366687930569732688229136600666636847703956605657393822733412915871005574050046183365168511173554432125818903994991946579114772286157743599428590397699731923843644015205088989342301415067769426440520072595027303881296199748570531396153030171908050380788917723953177163137747179194975671535282175655358390017050660148516910982222062175761199204973600316215609430482654072795146121431854042871042743646365644258342967169670525005458048046143520380017101160300364663903159161393831607434298332706376052636844838275647886650035834288402502767623918243918943215565423575075655905803103998316258864662282354249591602713199912933708949154962831686014961815969303827574066991924002601045428714110088807684159296380794412326538455972939564006687006177620693611846143468693224867990075171671838293607690699539477366777993464735668607513439482141261543699470699323659117769161435330404762433689670143823582633814592659322206020881125344188154337657109903296023355843828222791749615994315790344155762419012157186663051051674546445224778742294387585689412614310871998082754650461228406497788962624399075804652048270369287264899948806440365999879213787565346616073720720587885144635977842261009040350585159880874444170070721515040686172182458474425581222547390685624557480677565183877387278033319581501847569005585232762752636527087438502684675739092160966527578205429166721773239448730183316928886193164045912287469215537577986529564012977297396063807910995900689616733433993138725349052431910805573828799284543485163146191532742349683804402570584827548669057244315044453985591487780981901428640199730239686679442547643680824921040580728980974182657228088561579841707809218337105616547177973221298509099387022387674940477357401018041952481633194761779033201859650497213013319096033290682010838044238147279731879121923270885081604052480224710664294724123210793616579349886617133847942554096949136332108593905612572530396720790516705907441507535194304515300633671720865420587060628470791836006092484024275700121442436108699262546503449638110217802965599878359582903683821021014738235807465281435608551492683305308)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10036386238300503480278954457618937983026505756,658844488645086475197946986103024988760093,308313424697795897379825810,295012731618618159744034963,11374757676455985554759165898914915843566479508,6253339157256301770883933647321502465720104462740707977511,6253339160910457430071264874627693822031543811819805714846,3451292827280245287280993639480052068212105253872877802497077010180562,51227354376243624018308342489109800571021199357289107844344293,419654487050205737852032766143574178378912399741194200002429823480,75534425529453738100322017707481395773149531113624508106942975]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 311136965450277346486423177676225202277690666986915418158872990128355844464064974714831440696036157372287003147549283207345573251457635787094319874796644879953591772286418237538333082730912956964548901953064788329734904327161100139939119502577810137394402105015758121774603705007576193574387205356164603896430062353521712948327498011232169777488340489578526377337020556146567009076790712296516418233735763938118611655120332143795549419667953539019915200940744558964624159991510728142299691074248820550019808568193984886980762431495474886229777704684263853596577642200754585333365917055546644025709671375991313083644991047061698448958985733133057943492471218554038185962625815732090469962627422708443749965242639758111486491894903511145200707387340831591241030737443833924980829276035246004682599405711024104385867489208413774988775211398818994916388966914404882228607997628820571155401886108217614851923911405719643895306049147427058357524083817316178692576446698792395042608404624414602535876376685682683963977040020269529114783045185909532696274279694226326498293547795243378150897800440160371928868889034247085777129866973682684020163570443632066544608446670536549571217457009918282034935749930540967057702338519215653876883181014035799050677202821354255006749471160444282046497560721896836500075379686949023622140465754903300108546366460298822046924266091293290296073001182805444383829848604130600574138965228590343555010985886285934613702581425009742797556517767895679064030868977690333976184979445116556826915538463693444726088829764115529735545134798498297144163040037676035186126801902996018926306452505658828216513500930628044795788289369313362598817992789149221647420789790408083344050006488198460947185119235155409859817624366731575108834494276842166888922889685554198675034721805022765763908474010408871090444154784200503763285213455498627714404640558703284523408318434606410764885733301650080623604481895801359352792346503607218507015760705189892389106261605471188795162473090984917756743342576180421288468487251087532619258814443670554739093936022970711956136691135249283756638156112696920857902917839129767391876465388643764428644370097201474739431731112954978550070021290140779488538643016766945376883382272600831231744000087748406560451059164250315590187733527080571317209959256777754827551814799625369671479279979501663115257916401220672888902303581045853399992368896366772102896658418787108675911324463309556821546464143527225776816441201080998478930129290940567529859005737999087634496993943667744807241171655214920394074700780171365907318115265691902029738186363520378766330470466241216887362511033919491667522558732914167338876106967076169240396357498897198430931275614686455836485917981841402058686698725352091234343229117710404)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535607095586705459666366147129,19473341764272217500552294321596986,2535609513881156660471224085054,305891440393341992135469638,35274444560822589336205,560817236552334,2476109802223597047312802491031,2416730996873926539914798475940,3603145814046976677,3723878398533872664346716023462,309520579431803472500271784,37635916076618324093618,169497097677846010301360746454853233349,37635916048028336597704,93182014782075602615368416025887449574426488187601,3260969004756773586,37635663806857926159060,37635807867068273142485,20771713134083672740419935598291674,1393966071762383533127007692584784856623838,2228553225847157128276899801823,28272990831202523395643008119694970369478598434201737860429718913500687118,261158970827684766871890705,2228553225847193157073919126291,231612340889211071657205602231156837460622689971316508367564890970032494455598,261154690570570116933528368,152007589652457156501589629229416287683902421379899,261154690174182978296392508,1388501613280131897320932553352704697346883,1393946131070608866325946164963727013096265,2535592584787088904004961872714,11374605215990840502853080362509074617657338703,20771713135295107641551540827728726,1529994602086104729265390968916284338383709,5983536130425501571306702803159153377674590924767907916640,169494825839859850747184156176257067980,28272990831202523395631034034416292288842999745948291038918541014674811883,1393946131070608866325946164963727013096429,83566295932003404979910852052008284006917556198691989968301054,2594216335031839743]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3766765413917781947710589153257944998818026237056327058175777261913037679655063917356820928585290068766244833374211346643637385555074020262309931526913707856959607790928978749664398696365686889477161732617095327896346734217346255775545733219000837578165356190015942390524891690668161879394020348583610230054125930157574785316902778330453172100365047716670877648624334774911926941428630494018736524896894812507774182962921883398184807476322391161689593501749997225652165513819391873580866008830874046482601874588027879687703442112138439064054377656832342618201022535482080067413519359088733295899111930595260200938212364640783685875288071194479273982464815223373208345758980429977031238357132312332347759793542864050643165569910373119643193591961264585782491605161060519761217168351056450586338217361411608336320398558379487637109974096272672089036647639479158883115732064349861964065528730339309019370854711026429831633418630745752602863351530968237230050078511291828718378803461714583038343937597559063929984288161350351264412017013658224821401724243978054829780690812413268216800020557641689311239188215335106986128829723614029352463835739339566387938392575928235989559340540954826932140669362401281654514160974839020780668832593217047351067435116589321608917652292962573499287282625723531060827231998863526765002929896839371938032689869156901941344429625418335702893574419071525970265965517817742839776833692165934251664446814296025750986688200707221195593550891732431549434838797996097845368559881613261662593882128455169676497456901378753718183071296578153774357036132080219592270004180795814884592076874820521406307497352012658974095118644352708255022078854126626365697989370828531031236707328142317042021247597345753060853573325425003719968656909081300243116963044565698952874099278715424947715783012512498583663359835677405037352226369008324166437983583226837484464174161213962715676852436593443977796771380937220771106118099993810987305776427821729302136842826965033099126813617286922118354308695132018625659428660060852760913591026894443392635357296996015640349489186824755690201327480507416094644326134990179259489455764902835740653720304953546380396278377695954222715866599611101743676047604749296512226949844915795139679056009863429051048632134002299848507885874945602517011485736718902855677532868413901605711224481212823803198879527724111074616663294092300806173242884329286450892123228102725581366002711918265061833004502798227062188401439688549883176857918490916698602179986131232508173853950662182028449987304791937022060387910557093874920778906633852405175977600238924253817979284777056526311572469725946163618281590749356094051178735208520242535970176159251231003178175278767234727102880251555242481578954714328077447200571341208738094041831580065301272613319651339603467013473540559405085698440132485630089551687793472442968719639475073904205786634306412603300799751659071421088604521312)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51428270728506546939852306854268271907273615472284560192547925,20771713103860527412232169717476442,20771713129248412454085742837115996,2525686645587860659281306332255,2525686645587860679074663115872,3693384937730354273,308311358410295443220343907,170161873994446093104884662605880503400,35569538438201992588394,2810521070353427591,3451292827481063476015834480073743278032865338244270124801512467705099,3333000207026236685,6253255345615578711062498793269633914276850444572683775249,2535609513290770745133011086610,295011697790203145453448469,20771713126829232270789476226215194,20771713134085296324112199046671677,421300393807925632531671554719884228841639333390142536951081315665,763336834181218925716107031706838631182244131740691795,4594197233455869268,6253255345615578711062498793269633914276850444572683775320,20771713134087657903736380098129242,421300393807925634724593033072194524841412654012746517280159542686,51226667812255002494065421559403974210357538349834307298241959,309522645683371894986714537,2525680601992122587179212385711,3763624253738522689202814823856,230707163119758057679960927437884693861317991826131301535653921271800335183299,22581499166501278232005,6253255348171199155426061618891072164127484717834789596621,2594233920774254041,1524614555018073516660421154983380152692189,315254382373661698343560960617300489933994436092023430868661299282322790854242599575074646145504170996302945641410047]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 87276169448266090577301182364644816722099047177986958595986604219584817757395494169144319404948464657469358964919735146611040051861225395250390298400351451000294004339879093948625633176753129678145212247722732712293607292862373359875988825828693471287954258050453799960906623799853826270457822047108222155270973932864497913243343602003338553398270958002278647655492278599392231874563444008963922403441628860436366398399545841995702202991544514388014814597658518706478679412665353153979576230465688896681897937397131366298814494741816210450817369805347298255382458447673870254528436636709711018273806285803844567114247021048681961393900657608239219985379050535780361978210994043326523161573222620528374917414192584303242440404037092882316971221927398540530190505983813443652768871580520644327092983792446747898616443378781868840767966916464993637954352035941408430454418272314517511895913018324161749993877678868479638332591116070288508255287250292163616870332504661206454974417007950066376611653566805756979760245646205449146536593599210760807832495115766109016120493850191628531992532100546341109571398046712722994142561611886773940128346445368727785581998291627633248069320870573710280643420178824246492059800191776628622521200822143698848919489973095577685506559536647199182773754886638785241769703294293287697358917577193524900276222121838621255434027298189812023737814710593006025722260060729942584041804895503765198351886865059405497780402747157683606714193637396133621184674881665479832089617715224285576129730824397851432119548180474372097874106088968093540013842269109961913903520810300105749209420841892395880691593719458558202286914917418687705259862643184975648691113394395395838629189041270963185487636137284732638804111086232512187068770927586845002919935855400720005583097805260066542605630424397918067312345062435759525903044299422955950194496253151886709245592024151550572898365903678651831306740612418169469903613168632173726618220495595862369221219743898564082550313230373246384226138946809438326492377457750070309950881932450375684008319688332901508007311124273693189660027073208493142217295109636368416347387804571330441914603880122572352320201148455497674901629631472448394911767736499860256120769165674024292269435062128072614693328564731886279732572064950524954137167277886630876519047817080465056278079001220982382147460817430391653406458017883162326826953344159798433769364437811887355265392691208163008394858107922208006363725128773452597163007279388073351730850401820858456000929833782508340650155479950659785120525417475223839585713735461619145437215723465761993110394840128364671663775206495423225807055946744039695557744177358974161811322057204243387157106259066997885008623812082864720062469286839999372593449773221560646128406082971025759585411764041236645467957868440126030867012440960185672559305469798868583982272198400175582653736)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428270728506546939852246373745426586284544895497005395717744,11419370059213399892184681947863272733923815034,295011108016880720856886911,295010370147117771401080469,2535609512847940792173610348184,51428270728506546939852304195812280337441869664670439631859614,11419370059878013721671350785151107366928822184,1361274370817997264504687130654354963312561,421300393807925635089968442444133129305096197295933146784453996506,315254382263542402607412946234771074537767322854011475049692584723615645394150117814683047802713321915633623984877567]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2510816647891406188143059593712687851568474793775097993712743284933057420541218152708721350932221833228908144688218216896855831400110338890303828565995924675740806231953392643390223599911736353126749156320804916180093983512636510890114199593270032530016595867019721446222133432596776369635975474670244602466447000819450049305729398863854497426623247054608774866989364978412068122605151441495810404693311715311650137167580032976983694317785284436252846607186153454271999084592596268737784503379802074864264696958725254955212764202793023428163978510538471533852492454893449392759537537586183278385901951024282479295669370990808913926013629471936572910749526334951646730468494229334836636367570480444054497111544923357071182056857900969108985789547777923986462225963583026886431463609939765874969860562001516917965256007640440247885287361584584972428738383550490213776633195260367819182291119898409134696681920649982311052183589138032547314693871166020016345255514650486775702300694807377033106929054021678277617778810047782467910374211126680140235558380130489029193414992382005166523515484273315415333378751998745420200553240887759786654088338860876834350138742300020574014041302222882056634269526091882608549046521732462387946095719013151254291319306489340222696558746463975214909452585811557838339937837498418720494205703498868309874905364853538891526162731302960749354642339364408382305001051145721070760649373006106960799387903165498223528504222065131231165214607435203463534315764650400018256724017019969556509163736707707390481683282832284722162667035752044094400860931024291066198264533666677593479011557437269587928010230411625292158287834975291068067358663701527043932689944574987593156298520583153911291467172574241787396893274874790178745862857099119715560634822972568382984269461910894236634439467473788031791123261819960978595366650895475960179966323324613626142076309709040141941227233577718674399080229518053146660650332971902278412866022491336726316625228975768462736796944510978358501977992202865641919794698500838750304235637506257542419306851937773505747746653611488880603463803590744926112600128297994205067060022823669674292852744209949721292259029355649207257014321332950889715562243542398980011540093216659079940084922809496935032944488534990828051418948680006320615298423170165314944111212144569394146380800838982650388189488050298239334869727345044642133389613536669399727826979017987196487708264608470459066480337777689214179967693722054107229818483333733192553689123727751663757402753395551564009869125673152519330714670387452941414579712097627449412016329621516949463412225052244380389046613873308448206788265765153977459462630439011502008620846320950245706960243984924130163221958637101712217318017169612356279199390432401188253995175649054232791885814269)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170161873717110042143558576968635265049,170161873717110042143486514976281899043,3405132584229154852,1125515574459775812213600940895481980455807484165894223,3333061792829812816,6277865079163396843243682418422503174240154365905630507111,37635699906023689302129,51428270671633305778874334821153479826747814575774386484785416,1897368296233133285894038200542231373290763785739036582202742984188546021476381017,3451292826275394037226711548644578417452023893798313442557998330917324,45941474977064267963202960634604123293348450969998804226183278557139677662,684581324116293346842246032452090658766433776901181164206108029424,20771574467875197071040696915898870,9220259514801099880503842425155630143108183110257693438463]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 67335766788744224423017924808936609286817200937167700963572430173251863632887583832236378686934544928943386800249589848918963260756692717811400255361707191428908143879944004733117741962162014455109934954507064894751019278718233441857856006446049440105422796699298413390665628097388593337049771343973467078335034393955214977333695930758324116307690035152428517227606389319294541705016221801041909328882773670394698091376617253301372797319954416171621298851539631929861468878452359721305709958402057613084330180792964797876451194249166633932346135582150379488973230134925179058154057901081201764275096183285773065130400584975659104134864028622031011679768784204289791413961569196081836061996387825031317815167216529769145341919528459054546524524973255065650348750348852472261130675744770261263954760379491046927967645256375467851611647811970681604382698691114195237585084911967759754859866184244485427276587115710580898214573375916311947370988448583382807007380043841839363489413512306101251898183707194750112414709547873386688221253671594591510149053515135732502106113026185445456536695938878693672826745670615404607234261155427988011074547828984692430365456981426536309860559307168736568570863486002099092135009118584680794690136045940943801724026724917814644441191696807366177576551373698125186469826767981417869494162162566581202914049587000370726932108851179118927057692514709926182979431612791674076540504520727508240815591540253985094432156991662198684721686578245114280745435926479619328880682294507425074642085187266143263678007965969817178512294264253273965608660812447514652944655351213991898476926263234572365508438677731489151867339410622647280093499890554534360332753295070583621023218269901739973171959901794651296781169382044289330586042232111219589734448621937893154271777994978865827694777904996161836853969184634191181459272829297526982128815891455305716246304627494732309598395767324881153627980936006296934462436135122159804843108678433644955129317632883051868653051532555884431530411985453057436330976803438555955868878645322118987768799724910583496401702116893718459999652514769043455964980049822455106373984147061655769797499099466800436476983263553818474453182282420972619662638842965056623398136398433026924855505652663576959780468767787460595421160628047709112025398656266282075020499734731525154628111383067473628455318347477206880072327600123794768237426845263148282433751788188092675458772116252016450961737574325653362996372126686987197366666639712942627093218363685313656011977359541943660979995316199463211020154829996116403571669651523228514486421941689301725546747606360606674972991186454323180661850260608934706201488717367812550565378437653883255936848309941812516064523623917163490034144139008110506783797146579430391460547045426270374832752807264780)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277865072220862521832580354121265568672082159402308186719,22717160465124173262914251029000880,28883300214535773545686455465161403,421300393832445561184588796706134145470344901531359205812016362356,51428270671633306180325841410607900493476420786178407707292549,3451292827280245308233080933817240961564801625238588279678999974425507,309521760077484973330576293,11419370059878419667034321145006927511664112556,3525939764424463910002218906541,70000534785044465545221640926105202089824053228045363368484503261641536197050780170241357346098492412,156395929535748961055356652659493793286255672964095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 635243286222338402054308273830103491458914534144796176892464255436691963507525416427593541035006731630335908931471247485099073015617824444571829644915393136775255796800631685451268874893292197833223865160880417698104056112120632395267406585121658648211323944374210193167745630945556660756156311159109281500318537724962731314554757670563928141105848942093689178053457327801498180033050180554200663763117828180710920703389462845514262689680897990768040042163986090466885053718401855726931552523798034968461192905526335500992057746803969568911325512764340294723653925558159070864987799987161987613226864750883975595423157671326147469376087771572888175649004961752961391233013222015799172553840255748400007001010480166030815722707864100938194229690882112640530605906535038581730170346454396476207240560416781438486656496562958420171196345278806462624964774625397429957159506084217134053550934590713757110181628816112426428433404320459447183520964269712755116749685021748030123827864178680779533931814386874673261273383646884131255168117213292045040934530372500646833171279726899542141897641253606956906806548385416841330544030744722796110693191953531843292615239825584143215829674749855344816563926872276006373528966895685155254107476280687749016092096394273723829009807038517513868218395079751639138029012623153357837515166060283428433160950195624042902707759840931289975210887949313217775100679948333400804124540866628113418548077897779256487300362801803813211697538942427189500593933102068514678377990415246674084393545676380173184754697866038287035714654677258166094672424194752140885320034724893559531806512238390726887842466856526361032813346857197445807159337258448118107033072851632886100665394165017727455299051275206947211653976221750745782340322213016988422484470002366985556619507492636001620656861480133369357036137141831524146856711697482130774422632448264473029678490347472130949900051798551473910261782843886578534948489389509604764940643562829210137803674781339982299286084877366008256941846788415127761109381515267949951960280952747275177077404539516811319728832499738440358944484460533134966917075767154439172348637754384540573895083197948487357308736191520468771378191931221382187257655230366697737246813207472587530764147019248189060185157009690638924762276218695224696777282587352305226939664942815056961599150647655297816638473352844029206906613418420665869830648667474946255884709770232898085252145916652598407005657574206968518285768973851612242049677254349201486838387456637327443394422914123029677809723041988893649101838091223471379520910873662068638753224880789653111006016848985874796351398528505936384206913472863707228217276316063397878946089471272920502459779035129818697352497859734752888390338560730011207816626245382682157998161381322513520450427284153422544176289148)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766340951198835757052501421507451055201480845258503285,370282721490433684027652940672784793995299655761553730735142712445,45720201157195144135992881919312147255671101690249495984877405333969548475,2525669720331399946787579737279,45720942613322958163883602543833898510060517025786929556985639533086880972,82219102181575712788032466134144564013077784802510,3235563881976024429549300977156427947211786549330033238960627893515478,295012141214655439283827978,252568654493521373645191966818897376533,26713858069393739003160,76337894800025359273888873720061593059943321926679964513088841,151275634147060644988587303935792708825618549749074,308309292032646025866491264,21842746550680366232965,3621195402294605190,327668424521096,261151591571659518334743945,265991279761195515935077770,265991279527001735822718347,17850105204286952136353837123188109,538787542873487,6253294262484032396801239931885907879043793140035478992358,18255763261189507935343872310818282,26947653301753140593351314049610602695422515854441966556679500904849323500,26947653301753140593351306741968589773033388898427878735216773587979056622,278652877060990937251488620695392261809231991141260995272630975722593400272383]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3307432958273592197601388698526482794543247629438039568142972838457861372191819657354612147322730680494465539919231527310392623207329184857426862931689520719490227388305011210724623743458036302148059228699756844226421424343954351979626464383056891094394748802140637418171829534447483545148988032624057452448170375313409844800743071386600914717714172014391788123942978769867689358179169619686280387308657426568931640034361612340818233291461885235153895348286383255086044858018328789183875677764449798819919976062247871104038131815950371461525214519733456504807336487142922331025751280203412170661554834973398128112150930913557324602377205473944873572517187443332624075989593194416229968906137228889280124088273491472799222547712958135863216416075820189046662601657459202286399267657399106679770660468017012701398989203753442481345846771835962581028864111714627931267750907921835906937394994165321152000254616861469224923357355814649306276439923440140760370635361885772621404298519318396263814218988436923695974124496698736441998715720375002991833437409895179861252251015219091991613039967285938226930243950025516347301535788789564509544872157386541724438865158764074113132683467432661187218326411202156226725019293468327622751146786291525856512635219756823866879948557681209968354087214160704972646080033972956841586001386087566150595644155386151389790348574221824712483035664055018042907701277640512975971369764785536243330433131336264411663516513265602508723294475185443568426983473658647924565549651219156061580668785861376955642522707592824674874017993490188735445545990742696935993063336752894965918372573120371851736899846477807666650462073287822229496599199809708124440929394915508271377673081378710617733650839999341617226834630655852632380469217566887891513081287889530433399484698580744920164387466654406342480835616580905639512219180948624350416972508310333191016901751552079831697442819773452665197672058433284399956118046339591286795616679817478019101431083872894068846591427397303327514996749331856649135330047048569090403899343696990640262699028957508822463677059053818035082777320071466376606894863472641121222765206231094382232381085392990330721325027816610337811687276722304883272962196059270290491354368763681164203983215372710379816320759588957228882674257045595811695500667597907482167582045026497055196705759916602548687580227902521841520841581013902494262469923203196882511011583916162027148842361705436411750114073390673561617138299332362668955714677488544146662233897549552028548824450453266569377038877808907512518423191760782787709913827714648192713720043131360684155694852240600638151515756225877749669212440342731563596112823234782902114657504901367977382207187662585917283488454115065024569338092812278379819974328156229376223406489186220745784364758631526165814912586092673239356)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [36602664210315654477389,3050424501049752422387882276431,299847991454552811915327056,265987294813891301225674321,2047343430893508856515712272018072604030822,34831632655246777530216,3405101791461586793,332092512810863,6253255347079533768005102394374045700898417346237201758069,272040188702045547884984241,93180765891327873327907932296463392111284166703026,295011698258590702987818931,3723878398533872701730648799157,2416724952245188607386301282241,51226667791301819207424497038120170962475223149769545724049391,419652076643139349367378179513251111054180904679201312782284339196,33208084960996975359998,1312280357095025681478643409531673719748607]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 15740028303033605066950690643656766187603633362938045687265978788139193522022925682721431775965595875105987296954208028955401196864502312426282242755984808395965787138321935845025545839619610789934002656727302935980102987692177974103305031818418045314269166055700667901317558483002484555790171651185102171994082841442684468649374609434252912769180429984137613206181408313951906356228036914177155165179071459061512930560875137888940892160852603467797356378404859496005158686888161997919177118067481874679078640208263987205430376663867619195157886428254772053648500560828626923014697610238736394886327917092275370375913543330117383910090705157761936440903229377735568142279687352638411344926233304242632162093318846896066562369782076482078013376257222731033070439720254330718682741088632487814722918597952820692746142048897289994779570603505153899662268295752926645164252258374244439655540512536022500651834668626808979827539929530231682904054034448503819784351617628214739513875685823052172979494911540651254988231892117588539252990962957142599281079069275799638014685727093157867065025705248371046505890432929108093420884499342321957680504128664435725440110613754331017312908786927586433537663155812637837891660394039270326137109072226275753163148438765723417957148955577490371138640488342522746382940109610424991740277230241296497596027830241563687679065023016093830198785564391097842674391757472280945432763475881412785487190176074741376722075049380129053374966105827365192143221736116102433243874745092475789930051625855801742150630848935951911131803587893033565549937180255430263246265757347083047497414668602120315279092558102637170803164246073921731557207414946498957697987606275070086492161292242912731149018399956351583640977190582017629198091208938633850630612820217710150629718365908405338492751952790293831600481484661862643497510997953197507021730548687908942340343830875115834453558094182667264663760084334917345227933806739843941993615312285231327933294357618337574006245018439806857567442449308407057959806802606119844617522214767218929389569614863135594510995423899885511074211895041594300511936212657403563090180200466464949751190912920271228046260121023665236363838310108941244940035506914485889264703605042501467326229549595873702643713524006864873187817793640392235486445744608270151832502746245141866580062345466819051244630949158871389945146356443512749278256815539251973743704770656737192869813932123102795176666889802304818155428793553546650055185648895186560173179965827112444051929166744384578399018711676392004101262533596820369034095053159629895273073411066671030109377698732653700319621208671272321549016267805593105001201589228604175785106156021540887455111755053322299918574371080029938053221148010032382916412701071293838255107879946630165399005083242349739185887265588)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [35569466310229545760798,763336834181872291789376475375400076480600203982387517,56249084804411739177725778664769628823820191981849687611783510,30506893262560675186602127021324631,30506893262560675186564740404754777,35434117466,464029343234395,464016995137884,295006827147071980487457118,3909313615108520289,3909335605877946724,3909313611885721959,295010368921859365391841642,3909388382436473197,3909388382434507120,3909388385120893299,481642735679860,3909335605878339959,4017487970317318521,4017421996933462396,2720464469087762815,543190959208833,3909313615106947459,3909335605876373894,3549128999011891592,3693384937729833353,3549129003306858891,30108635455094245341581,3909557724138584462,30108635386924524419473,3549129003307252115,3693384928871463317,327677014587799,5932504618803568268009859526365740535135189402,538792912632220,538787543923102,464029343168927,538793987553696,4197618765568031139,2416732202847744535641564789158,4197618765567113641,3332927621004278186,3333035391398328748,3909388381899209133,3909388382436080047,3909388378676410801,32469800785501563271602,295010370038993982719670707,295010370147111172987042228,261158675986180504375540149,309521317409705596817258934,538793986898360,3549056431244458427,4269685152475920830,538792913156544,4269863279803906498,4269929250501573060,4269685155698981319,4197601170159843786,4197618762345888205,253900693057180352771144142,3404994012745972177,3404994012746496468,551988125055446,309521021829217316309449177,309521021829358071515527642,393660598139355,2792522055609629149,2792522055609694688,3404848873453009378,3404862071351163365,3404848875600493032,3404994012746758634,26861179837974454254061,26861179837989486639601,26861179837989486836212,340889142704629,464034445015542,2720464469087959544,2720363298985622011,280499716879306876570188287]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 22583169077713362373105631387836046042421124892305687043398121690618833468809108377961881296033647982552887591982747687603196643070982691775114078863917312543154111409284663421155667692838786248689689314549054232631351803741301150410744378960887624559555494575259371404360936885099007082653259380094360877949887759094318640275483424773240531345013684478014049872292499638299861391909386314576403677036095249814779911317146615055988826729522745066317418579697352286093554710313373447129915901273996332093765067632010595178982822123560781598904303453778141579360209127845746978393915243202688394969077014799466160579669284641250569670814361008174053809541641313027531610921711748754806393680545307542581768243176227795245832639307200955013324181275200525735660662755903415994701869269339524215814944362415725109833269556519030453933628912716429357227880196632418273650149162894550207691765468820879360548702045019123286622961879444484889668931121726224538238850002424004146283528377556516908871730923681168060262581349670639186872265073596556080726193417417729536204069339485804349322996774816342149687726052987964606595757473738198808735376265691348419118913960997442548351822906664434262291618681383173098835284757466262570100998133758299667085599495253856553418262843406740163427970987953743314478260753424709150465697869633190212318153732218875789305268926326625714786242469961734569402544458199599724774322999652436254707332533875427439258351410083285877461359418531844662198272387879195241789123813368174710765245274006871437622380299494632785584875487754477114482030935711382394797238400493769261231334868367191032257320925060241161038154682862696956760962205365239974259765530413805806177740065937913653706152115426884208279396758259424106943519522694065100977417132752066201206146003971184244065415748321844343719097984763625582572660784551826653221673736620917628255866752283627017034419942893906466613050395816887154733612266008211539417282709694976267509315608210655634844709004497587138796809482706513642957192476476303428588748007606947514478309827713253398775999736753696398378812696105783732398585107616588679806220142818321645611322237269525970403782906651950599287349695097850701439905813045410488709466345018740632719383068307922740396641492111781268647991213185480820907121739982325982174994083863200526864880471429802440918715048309104753637000837668473082096279769851040948901218819179215696958974010801871014650546672557767081294129845770056404997028131460026556257288176928712431190712748126962334038590365180786444644513092428683548547678031202686496217019861768049490001033416351216709501600328752082998186170427028388973383899367064679220452638297681324673406381627626340926014692752054514283568985175108931878738276559272520803728089573881584512831681462234260644018532041851037214371271159954190614017737081356912658221101488134099644829776965430542218268830021956519034755850253297161532837543337060529912900370484859752869777448680633646308934537587755090224524776107759029432019681006528324155133582111930306713034522890840)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [297428516934245598341315072,3188794843964258818,3404994014356584965,4629973125887441416,3404994014357371403,4629964329794419214,4629973128034925072,2900529283439933971,2900529283439540758,2900529283439999513,4630107279459367450,2900458905568950813,2900458905568557599,2900458905031948834,3332927624225503780,3332804475701967397,3404862067592542759,3188689285478365737,2436561009454662877050690353707,3404862069740026414,3333066162691521072,2416674169685748197033971169843,3333066177724299829,3333066162690603575,3332927624226421306,3289422884006002717636016123825615448261288085635926521205535399328320,3441027209422125633,4629977526081436228,3404862071350639175,3404994014357568074,3404862071351425613,2900529274313128528,2900384138241260115,2900458905568819797,2900529274312997464,4017487970315483739,2792522048093436510,3441091004450421343,4017551756753844832,2720464454055377507,2792359320372525670,3441027207811512935,3440890868369668714,4629977527156750957,4629977527157013103,4629977526083009138,4629977526082484853,4629977527155178104,4629977527156226683,4629977523933952637,4629977523935001215,4017487967631129217,543192569821826,543192570935939,551988661926533,543220756855430,3441027209423043209,222465965343991384744147594,261155133346521670568655499,261155133526670053709986444,295005647204031185825708685,295005647204097173703244430,27747218096864454392463,295005056800169633320155792,37783111678449780800145,309521317409705588227324562,229723652944902799149251219,20771604159083880686265386021042838,309517479982482315373722263,309521907705524752689805976,309521907705524744099871385,309517775202462693835422362,309517775202445088764476059,309517775130387494726548124,37783219778036588034717,309521907741557939702282910,20771663611648759644268030440979104,309521907741557948292217505,309513052187373504032684706,309513052259448690256657059,309513052259448694551624356,309513052259431098070612645,309512757039468324679858854,20771366387544971171058219896584872,3404994008987876011,4269898481625086636,3404994011135359662,3404994011135883952,27893711073366799956658,27893711073366799956659,3405128185109559988,228505427822304283288058553,3405128180814592698,3404835679313476285,3404848875601017535,265987294922175630145370816,265991427100947726281358017,212794558642941571084335810,265991427100947728428841667,251482546378114711788468932,268409573888082164520532677,268409573888073368427510470,262354761052225871796812491,34831632582670418066124,19797929663126354065530604550765262,30108635455098540702416,267204780931648221076175571,30108635455098540309205,552017923554006,552013628586711,552013628652248,552017923619545,552017921391322,4522104459341282011,4522139643713370844,285334240503034159461448413,4269929250501966558,4269929247278512864,4269929250499738338,4269929247280347876,516831403195109,4305958048057801447,4233759698275678952,4269929244057287402,295012584026615990945004267,4269658764196854510,4630221644776749807,4269863279804300017,4269685155697146611,4269845698623716084,4269924872050850549,4269863276582681335,4269863279802071801,4269863276580846331,4269911669321382652,4269788524017236733,286545526587043738820197121,4269924866682534658,286549955228785299640728325,4269788517574785798,286549955228785302861953801,286549955228758911361661708,4269828108046449421,4269828109657062158,4269801711714319119,4305962459794520848,3188794838594632467,2540322667446680340,3693261792425294613,3188794843963341591,2179001769039697793960267758362,2468265085219912476,3765255598414248735,3765220414042159905,2900529273775864611,2900529274312735526,3765255604856699689,2139341748600321390945778547501,3693261764239571759,2900384138240998194,2900458905031686965,24794892297952102759223,24794892297939217595193,24794892297952102497083,24795396701117885102909,24795396701105000201023,24795396632935279278914,223678138114639618760293189,223678138114762767283829576,223678138114762767284747083,281713661005989285024938830,281713661005989281802795857,280502669871779273676962642,309520136601859309996358483,251482546053851139497540436,251482546378114710714727253,20284846138062690803795623184710486,280502669871783671723473751,2540322671742040920,3693261792425687897,3693261768534932315,20810305314711457545055,30107626648762680130401,30107626648766975490915,2540126954376936294,30107626648766975097704,223678138114762764062604139,26861179736819384499054,280502669871783687829601135,280501489100014571170839408,268413411711666180753931121,297427631382417280946879346,297428516934219210062248819,297428516826132819005356916,481642737187701,3981663682461055863,3981663689977641849,3981663682459220859,3981663689977248637,3981663689975413631,3945494130235161473,3945494157615643523,3945494157615577989,481642735614854,3945494137751354248,3945494157616561034,3945494137751419788,4017692487531314062,4017692479480085392,4017692487533476754,4017692479478250388,4017692487533149078,4017692476793895832,2535564777426914143719394917273,268409573888082166668016538,302259497161586142177213339,285334240503047360043432860,227304030166014491901705117,281713661005971689616751520,4143749286165003170,4143764709392563107,4215875087505734564,34386910944130993798056,4143764709393021865,214005550966207418919861164,33945342142012089973678,3134881389465746352,230931693140413786476231603,230931693140550125918075830,230931693140550127529606073,3711348761387056058,288967807336567059718847419,4215751927169661884,3711403721937435582,269622632606906276981488577,269622632606972250363509700,269622632606972247679155143,309520136673969689182354376,309520136673916904034286537,3134819809297480651,3711348761386597324,2576369085911153613,4017551754606361550,3441091002302938063,3152834207538494417,3729294959841917906,4017542958513339347,3693261768534539221,265987294814071616837630934,2416686261009979831313793170392,2416695927988831702742238641113,32173914026069122268124,228496573277049315358850017,228505427714204695943625702,32173914188804359371754,22286062947366245022702,19797870205722967851824703669189616,30506893262559937046592414670404594,262351219097215336421571575,538793986374648,3981454772028718074,3981632903649836028,4629973128036498431]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 167091208952037853472750205175878237293186607435602636719940638378638879202411311438241286360613051074085893847127113029250532603027181795490270532826581754655694817085589098748159494491303880636978727761621310632123518124193630761435775625516594731946707997367332554509601446827646506283145064949828920077937331168703518462998116166837328945183805198936872773421710166547706575606499110331943782440978428072718960150343920201642597166111204706406079849865758397959360832569050594605536707781972426174945130321414432167529069057948753970068172631889548212694308581199985386853294168556617501685515664875755984391291561923851133141971255453961599164296418718437316696563245303567524007709645350519015643864995779365492070955511490102399978300259841085660022201709291842014097882649299739376414502534899823809953601097984610033303396360887322404148506088335911726788189449716239708785817943276598232487700733512347424579988817408121464048934016119456002141400182365526280863352454354110908771494145428378176816240845785866515864144215070939868544434909256893283494221099712521772197593103460903894387944404824812725707942988439239782530927848993895293391097401584567654077515233352054744218445860605364495244770687390460044801615298756703953803601273627750053884528860564109079346333924262868958469383869421784548995363162817891372545389915402828691194600798832420302837027745847713006833026357580082370149586522018338957868361271659261792809638776180144305997832619236756447128256241359848176489505184533239145591102087793641864114909309184800261841677570557367850738687632127292566845188345604096396402708569015897210476286597444633179438213523680290732104524448912105343996052688356531975449707558020830501370066168953656026186155288878886555732655235823952672714261491733560514519703339902487757294232756631471513316407266368279709580535926510057259622280595860197828212506595049613197859776400543846235107176617023356252988254567381541137000601328297108899565195483765258500736987706215865963595723131134712963786765717066015662365614578710801048815488907604499083988810626093160387522693787337611096478439863847934889971667326530459182379311477137442494834256220755448353268577034664342287835812599138449584790184069929962111804973006492968464021933888702804883099523676237461510334019229718739278977203369948040728546969726181335767341137390273428476901450394787864437811126419904031219711525565136450946815258859502974310473697838063178359531874858891851705318457287225476952377676281747449382169678481064925407564411401854210792884995656095853922677588146688144956750725515268031738290456593084963741946189444752491524896081698815214110334308465415369745566759913931280219681476104219332042537854467682463001627195313241046652659022768771093828686400268446789254305209857883961599699483897700100181255273691755080408529848521667942086715774331184056041454050011504107948792021608501840261618224015920747910989514392785118357576685465077110994483260815103658475824176670667318874671143784636293361257738918473323742587672830732640162089307907574779684233674309399585417325560879503839506579846335525625746168441668241093341809347295187301512424619976340308244160598543812792356370615529597034527316526253966016222950968075701784134290821793210202621419957218845370252225265826090415685877315250175353641224022800269640347726683566220189570053082634230063395952898091191348890308275397445713500786596909268404117668387417813699350016334228538383560033527536410545845260658295866881085026536031011585908592960554859844102748484979412127397388815320401891223955159193683701667402918480780862332795659834249267789167897812345148392533830450711778030565356055414585809455860562799612348861886681633784425341718555368069949904208896428033174554924752174534952747172706306409573405764114252486018315973692414)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4630239236962794496,3981454775249943553,3981454775251778564,538793985326085,262354761052225875019611146,262354761052221473750301711,262354760872077488655481876,180149575989614603318115353,538792911584283,538783247907868,4414040056906136605,4414004872534047774,327677015374880,327677014457378,327661982071844,393665163967525,340888605834278,464033908145191,3981632903651671081,3981393199377562667,3981659301863242796,3981632903652064302,3981632896133643312,4017696910007614513,4017696894975228978,3981632896135478324,3981659311526526005,3981659315284622390,3909309213839211577,30506893262559937262784987995094075,3909584115639270460,3909335605341076543,3909388385120828482,3909388385120435269,3909388381897636936,464035518757961,233961733657485314798940380381366467659,3981659314748144716,4629946733313408079,4629973121592474705,4629977519638985812,4629964329795468375,4629964325499452506,4629973125888490589,4629973128035974238,3909335605339503712,3909335602118278242,3909388385118862437,4630177661089496166,3765255604858535017,3765464512067812459,3765460114021301357,4017688098882206830,3765460118317055088,3765460114019466354,32173914188804359437429,26861684241140236860536,4197792511221316729,4197726519855430779,4197862859297275005,4269924863460916350,4197862857149398144,4197726517707553922,4197726519855037572,4197726514485410950,4197832090420264071,4197832094176787592,4197792495115189385,4197814485347744906,4197862857148480652,4197862859295964302,4197726519854120080,4269924875272469649,4197814501453872274,4305953663701499027,4450068862515035284,543207871757461,543207871954070,4450033669553011863,543220755545240,543220756659353,194651372802360576362200222,393666774580383,310712679712929322119511204,269622631183768794732412072,28188912916191249415342,3909531332636327087,4630177654647831728,3909531339078778033,3333017807532866738,3441165780369030323,3333035391397412021,3333066177723907255,3333035376365026489,3333035391398722747,3333035376365943997,3405128181887941822,4630107283754335423,4630120480041352384,265991427100934532141825217,265991426992848141084933314,285334240503047353600982211,2476107382894164710101504376007,3405110588628548808,2900529273776127177,2900529283439803594,3333052994590620875,2900379739120745678,2900529272702123217,2900384137167256788,2900458903957945559,3441156977833557208,3441139385647512793,4017564951967120602,3044734649991183579,3296967015181073629,3296966987800657119,2468265085220175072,2468130931916422371,3333066177722989797,3693384924576103655,393660597943528,402469307432169,402469307628778,309520136673969680592420075,309519841453954130643533036,4089701713528896749,508035310173422,3765460118314433776,302267467199971058545212657,37783183744840985623794,2972668238117616883,3080825021809442036,3044796222642994421,3044796200899722486,2972668251002780920,3044796222643256569,3044796222644829434,3044796213784886524,2972595670350183678,4215745300034665728,4215751927169203457,288967807336567059718388994,3333066159469378820,3333035373143801093,252695900208876776013217032,3044734633616620810,3188920201175383308,3044734620731456782,3188920201174727952,3188920188288908562,3188920188289826068,3765464516362779926,3765464516363566360,3765464512065977626,3765398552374164763,4197814496086474012,4305900887143365917,3765464516360944927,4269872090124401952,4305953672291433761,4017688111767108898,4305962468384455971,3765398553447906596,4017666091199184166,4017666091201019176,4017688109082426665,4017630921591045418,4017666099254082860,4017666099254410542,4017666088514829616,4017666099252247858,4017630924275399987,4017630922664787252,4522139652303306037,3585298547746290998,3188858635233541431,3188933395314916665,3441156982128524602,3188933382428441916,3188924613448318269,3188933382429359423,3441165778221546816,3441152570391608642,3441152570391805252,3441152553748610374,3441152570390691144,3441152553747692874,3441152552137080140,3729418120178449742,4161763684406017360,35274102256442300448081,3441134978205760851,3441134978204646741,3441134961561648471,4305931677227498840,3441126189897170265,3441134961562565979,3441134959951035741,4233768524702367070,4305949251964779872,4305958076243983713,4305826106662468962,3729365358919302499,4305896488559983972,4305896475406646630,4305949273708051815,2139414284150363155545570819433,12982267467400806311717228552011115,1584734937823747352389596233071,2436561007091750084027724610931,297427630913880183925652853,288960574339203587943447929,309521021829217316309974396,309521021829217317921045887,2139411874859382312565744090497,2535586537648440792181857598852,227302258882196275537264007,279293744088092273029692809,34388009956585591946635,222468621639056402794036622,227299897410698060177751442,227304324917506126621851029,30993413601521029019040277572730263,253896560878381844193492378,253896560878381844193557917,295012731402221048802196896,261153657138559822728281508,309521022027578026697702822,297429992673582371053256105,19960169120815644304629995424497069,170155463524823686767427400600671010225,178940503226575527728790965,215210638998255837792583097,222468621639056406016048572,2139341748600753815682359770560,261155132806010540784631236,2139339328978659500904604515784,261148049256180663871880652,1584749446704686358186202906064,143569605772624238988365413941470870996,280502668286327467560156632,23761730499256014093785,166828499292906827820227497280958905818,143567333845580147722294597092966448609,2139339328387931393361793924582,24352170440183073258984,170160981231656687144048347234068348395,2060181287704068120257170521581,17526062023222714032383129681837551,155969288980203687767850482,261158970233207414619782645,1733309505859761724858858749432,2139414284445511014554293714428,16949764288384359884392907491624747692176850431]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 220050527881830537645249297495267317250543218844475596146821619721021115719410032635756246604468134244764611968859488181775331633431990020883415894281830720214822975185142936072490358849729020260414920893708761234882906098982746322555389528831739587327222168974067644141012580593130990576291203806252936291233816536858631238705778695407201643163895741070919493657349392032248651194851172275922741837344820326599784539542628637878804256093417423632733098635759908250030114732363014661869258929263027072298015234748738286009149051481757340321944237052831041317513704109341136704857691861804663098148211231752860668743289413756371777121122654422113409206526987945704616683499331874987291529641536243717304266168315921393045069015273771054546683488010479033795841489588859557072897374242601356545968410173497878603062191313437350784799420706269965078374650597323684582172699001733827400466635065249340800446250036690692446698171956218888123156897704613133450167034138177565172577970738711628319996164424605643732069219763290238831976521283112836307112955902799633677350994811513420228691116465072046219349273662607446151285355361047671598481636544157042121104622121106665974830168723088536858827140241479701946752825597412877849312770757230655868200057156728661050806406161648087352968422458167643143541027781411640621360198665041242712725880463492178792698734176871522148087269500658184468345775711082074057395018902521649438231441217856484366955273379082917567809302225865743950347230408826490381702923911973529680268669203598127165543879578810127036876376503276345424942583134668099386605971845434301928485976664878700719121075152434703938180163277769236988804064725392268427816981641036092287339932432798953851362865903147272028647417208767799863016556909874874612088694179088294258607299439049497369390335093458366878643137024690350522626142302848719913948809690363748798211533829270222897279997957462392712504397669892118968764873978861512897034241202888541755508849051860578859555684939441747603358697212357659972435728622446700874044724458505275772910836680408510202862304616196350263857109786572672939129737794883469888672275054839970540337493336636383569797093334600791278424427103878234436211044315075177883689133219619320904080731666792696629812032385327092919226815749618295852941201923673830251709268424095470844199557786150379214369300879854533460721759221732369873823521527647070809048168099081984938900372074015146201256179686534405620870667929513565899582799074843094203671787987568936455240890238411210272475763249887970367698415913251165621307268196022438625263822404135687895882478341362583205402531131383087759563766222508126947641535484087814791036299966562179707129683979560681758099026845066283375448279278397923228635390260815253447476582907966299643887394939672915801042038138443290520826395324801537883978974702819343799500560299634364618257756778508873633448740897170455207874584921387535077662103489172805966946688942853819038786283358467806238269756780001389366294547584136122670911936013562501373779643339109763640653622090740776212464823780832575481761732393588743079000721897323849609349820476808888811092169514576928811849680582275630216730933316105214224349652424501889052252510422418194728543086892300423059685025028666660601472769282236639135338245944913788386250966272049071216850894331047086583680607624974266389037378534463714406324099199299560249780492353128597720064758389186788341783320678074734889652318990343918108505925408614008860310439112442122589118592687136157992985606946227704421337088775376719294323469104325790514199431551252747021464376620080480185514861969682487300884687303268852467330706469747209768033348928512884325857638872212587714861424480064783280205737399701717960872011728875239632344702129940300494502502398)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [16949764288381195541269676174256161663643827713,2416724939404651450613618490883,227305210361248067991780870,261149820359863701973777930,261156904197888751336832525,14929438187508089520926071361912336,2179035627817570763241108291091,2535596211121753634608466640406,1393962747637560196879402538445858148466201,89521257535991916366689408422706539100019664469532,10927887882811513188736722683135562098816957982,295009779653006064391700000,78926708878842813760620886925274843415604376485411,261146278386880552751480358,1214212565989171554516800363926843030126120,32470161141624292916778,295010370038774063212281389,19797810808792143845019493331156528,261158969818808070590873137,170159033932141251440337205470414126644,28041321078955369512504,162183503628755323419111549355014143550,287757109908769475543449153,20771623968550035493797628031811139,2535598631334360073257549315653,2535603468218824695829374123590,20771663611648611601989458031820360,562780439635406773021914212495592282284674708201389647,261146573588835516111666772,193440528647535644902178393,295010368723722972020096604,32468071220708540956256,288967954964510066754928225,170161143768267149908631502665356951141,2367204931050850553443844570726,35273904049691459272295,481942227472696063399655954559379803220774033384324713,7181498804399222298555642986110829446556466795,28188894899585663483501,210371393944979154694848114,295010370146974803480034932,3723985993964836054261940633206,249912469606897051128500509370496237195,2139382852079269301783479729807,126951740568793922108153396380954476179,2476109802223452991498623008406,309517774391616823043767961,2535603468218752640433017274010,34536322565486465269404,34536232504485276040862,11419342826653051267887532238575831983011675815,297429992673586770173771434,34977260795473318559404,1290433157317732867077861960576318361452206,2178967919116730649118830902962,261147459050506075830664884,4522067079435599541,34684058707055683255993,28189777605112628100794,2535552680641041085551484878526,2179035627816958242905461046978,2535552680641041085551486451398,309520136169463166354865863,1393950783449644545547652123200559959686859,1214212565989171578701220236793348524654285,227316080436573298571631918611824426703,265991427100947724402310864,1524572014448781904819577396587117108936402,23761694406671751462612,1465838286044301806773513764575,2535567196014765604528758210275,3923562764481395180914776268153868207257394245150219812583,4449939106989620968,265990098719082874792460013,20771623995146403237001125813042928,20771663582629964478425108410547954,12489457272583550074175723276909850157210287859,309521021757291681923481332,2535603467923100116571523137271,2535603467923172352289665990393,35124870803259837333245,2198842661361722366229431205633,20771604179638571621174652308569860,163513948826649093879038051512514002695,152007588950047889452217253181082104753582970289929,309517479477901026290974478,2535523666421370264075031691026,284125609867331494414270229,309521907543375366842171158,309517479982480116350467863,4148265315221624243393506670034104981561917208,4269801719767416601,30993413601521029019040276230553370,1125515574058329688326262593106151469727911573586722588,35273453658931121897246,2535588959633141468272687071011,309516888839801699788668710,766326697141670823496439930477465478385463050745003817,78925370665342869885154517183053472823204049960748,2911917800440826697756942198425711247155316881696172846158824616869679,24351954225629182443312,281707020430324315832631091,261155133094205713235590966,78926708726394317266416902310886576093489653202745,2416724952243531265129094725434,33945288105411483811644,28188894899585663483710,78926708726394318807880032188413528313480750940052,9411420869774345478089431576898884930068135829,332092513107862,340888605998999,297428516934113639766048664,281706577618392367849553817,19148654818123022965204587353259933,2535598631332954807236491755424,16877005108871725987103547402502049,35274372424055123099555,2416744296533735573023362301861,3723878399419406515654096600998,2297877871589615669211180842919,17850550866327872476104103329415084,1043073336322433201362755982895459148181333583896489902617407382848746017697853684476132736995,231608475425944912613957031349920495772224127187417894067912508480229823234047]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 682829875599062013380502323202058592971234625093783682969566076908448540602052793334862656928008854341221315683187146882614825212721137348277584772041848693348796042206206411419870061516003140329276396589637746769902149634343237630780061050143327512392975447487782704860581563796890216009900147529621171806698785961082363698850561466042315794368420561628572669235499516220849241806003186034973409454034935810012804402779056974909490307914859417889328139767399902679774018678725162365730481126325765874802836358474947130557565286435775777850666756256004328069868839065862428196608601679571872224416988347533994296663339455526182027017741311635947241108630670764815346503282938995253272207326623789597992030270281820892526196358142148724636808754486791223057630099899858510427586617565333072019482691893399266724633465259560555160176740710922190156114116075479154038162493639131434875095718697398884639913277464047513279921989309269034056028607580442638396763719869838030884157882896242219736037900016029971484892543491182463529569365396758640099157714928704622635971188429492444436837589474397062650084016937494533872085606525868377075801167306794867691908346998755562202868878480419733628134358390930144156246147848744003174908383954856737372917496515493275583380393784788728105623680857221312226500119083012704691808504332052556366649641711557937887046240021024691416456034438041162554998309034564991803956686263999252321998393138572617087591021869722591942378289635088185003937715827367916624526918846285562140257410429242656169189462136155657409887090631229751600559853618894657777341036551320799639209163840853005018885403753443346050152543396859200323014702010485905227618524487929482851320593710017011328901727604224473736660714550605159555426146750445399636529331498107739974881570962977811294403748666127406209928784862654922244325100700895098020908372743421942228810237534816566246436444626159754737390283318543464120725962721573238133714759528498844894083222669318159867977751407877162962403431951364247400775530980517672041164312593720369702177041049023042002807382088859036800772937738769119619123552594444640508045652568073620801484253169391320587938220985603805118691496980543634841152554504442457508622948198544269517070500849668259205824709889946157914811926181626491930317790935683254777844777213749309188376775879667004260232760123907177761227301929021650082215618629366691082943722264700317952797897132590013413563343292181761459310309251026456064120077487855298241573675626874017751418999363317624891420694539210652733900805226331448264996934717880464348879271538823643671620502012452555363799594854216431075717989095086395649619952923356614681353250732080176940375928747048537944016147863698275289387473502866301713209401435528289324702829453492310983419579388585603384877789426396683028568560253860348884730223968135596932929385782307576467440271092201810805124576535832456957018840499391620463353515437587702476943438848805385555202958537747056527449353372255107695987219619836815747308992481161277024501938764639857388120439472298110030989188658797136913363771630908685960657805994225433409886364332442784828707913731427611663584630841843680079156910335941988716614866644249677010685)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [766323777662349509022188151624091960906973532580757548,28272518972893664643790365797799689680460435759803673621353045554019025023,646596464863253385191057890205506734585692900370792576,74906241162682886860094383893083694516950406905986,2535528505667036074293286879363,27747831922914379166236754385322118,2535528504486714880682568466567,227302996751809671010336905,309517479045548845933936779,2535530924107241687664913039510,1393962748367885433997987246779476648935584,3783299521305050677263134081185,37767556239775679094184159904882368337651290933936867515154596,33982767890037199615207218382828078502096430284965,309521022117588448206274726,295012730825764712262680743,20771663611646397596335467165925544,253228318989209752806616308317693296814,1862077027363117149589393522867,114634506427,2535528504486444589916928032956,2535528504485831964019036930237,2179001770810855669714056528062,2179001769039679858728206483647,178940502614072778361290945,11419184925000570179506708031067646754269446342,122302606976210525231227183333777129673,227304324917462142935253197,4305947072536494286,40980549473178436279215676626958079811894532253416823997448404,345591313376772760643843138662314581839249673168187733026043828127713251147991,223676071773181737152856280,15254204377536866687000707178315997,93547078084425386124579238983620977641053162782950,3525789856442185996880531570920,1366659066207492733503746379583384257020138,113022583019,2436519902286258062873483034861,297427631382437072156180719,112437775862390290737905904,143571390723706983691033610798794293493,2476107376105762890976389382390,1862021415593724234675228918007,2476175091301586310109243392248,166173459780890634394043350048433979643,309521907561303985727095036,288967364398536516628857085,278081128271184132114956542,48258592220999225590016,1049896477030808308177187356929,20365975771641299059039754670260484,170160980676984584779034500592588046600,2535598632218290407782499500298,295012731618618142563156235,297427631166138928536862988,2535562346734827625166914175247,261155131941134673973362962,250273620558495683493511444,20771524928510009045533165497106709,309521906696472113339318550,302263924560206647998693656,3629320636248979654278095131515317879475137825461288681754,2416724941175538743136236749164,19482031767178800021935,227297536119247087384543665,32142022397896549748953515889418714488891802785538114392277432,1465880602580131108274844877243,112439546749821366049554881,33983749253497022640775939412769499190208284443079,506395994422512361358465841276374544400840,35080187691927979258152684537362528532011317576139,4148265315221299705029180837282393540436541905,377181423841334224808806769837268470750356270026965458,295009779274655323624325587,386162717848577725496367874849232686064018241773748695,170158709047117440191325819968521388506,3783299521305122719465619833307,27155877354625513439711,1862084287411306759111644627425,1862084287410189730055487111651,17850540996659252407963183596749285,146231631844632595875175642670782005735,15543159561492170694506747772386780714179692549706731760639004803700939220153759482367]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 115366972889497783126131123589684189851315776309682798635010818684601510772547945356259931676141877496786607419001670356481263987932594550283193419468980063785579544436233765989432803823801672595620599953448009954837569060438472074577797206146469929589960160191855267063058285508047505827475264215870178012739814476423272923655781434684286159196783150643766096883713590115172493654634296550631254512722975454685361533201095663128627141738597305655116227154354249949081046246196387298662619756891477070641757524357633598308417934229861212863297036862165200710492579690526460346630946576702004016176299207826391904729310085175230032747206103673211797389437780920288184274947070322584056582575605427901887548982975694504251222338736997074864512638896992211184490145307764291427094795621274134837941414167824832265831594964307121335736171803935783310493358276798013854429851222612981813844147464741761917758264539067406945484208520801251892758372297227559528052803033243643551707676106258877731018226232460949583574854569287017823170384121960666428848872926239901565972622446526486869504392605153142145872574301923468514505237023964298814072918828148231480579142113928070378024707191789999065367578945164460106960382219605417404280897817472075614308205183338116626779472955308952115064287013662994763041954202852829911733282858035077578366890087689684821796991420569498775941102232496427634601661971149049030156008226630059993877175034797223254041036608916775067545076561233172063608935104273469382603111470503773066643649691957881793632614386608409371928735072678112320594601108535322319402879996718519999818416055472942365838652667117565347986678748448595101115214199377117929341118460464225548458656960097162269453123809932324242975194995576815552377079263037458448121953964735097704847611465651601302851770196216201630118973135341328466820803239243627458556772515752857659354724470729210127676408309082180760611027487022245651731152317436264902149721912024454244480281940125296360736591982259802968585804483869116605369927454971089655619436197418742684764131886611769409430366940016019025815790364387798667763478574287161671999984231035249743278628852597579621476369304295630184614386788084736296403014621510279124820495627952985859477195952318605145068328215006644090825891699169285163234559575897417420015838654716777680039287803465829665130932613901398088399226229046407547582032161046502527024672105825462694173883220893895378312950372749056943934518561754451704328508080841740507407673242058830019164014858099176671923464271860942554302134204305298624110623956115655517200535839114653216034750509591259786536362342724333144868927109195100639434810456211407995776778214216603498968574983677648012908345969594725090867597259373533732138084378717358116552428580270405256797938520609139330309168217265274494927768503201492822090041165600334869988361326093462349534722513023805648276612221463121233908291107191905298548712686918338828161308202987418548569218504859408099687807691335071013112761532930574840190516721423976424902149804223360914364980604297874024376967100932416005300404416960)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1393962747637243261255917841398660347642381,1214273716805753064185319942016451041313304,282921554708838226303336985,19229903306032594525466783772099099,16551674418184000769398235051115052,93546676540340724245679851678708480390840759206449,3387273556539072474077889086004,1023675710514405512932405553099498145333819,27748544975168081707646068865155645,27747218061667197403710,20770772142470139824442782507385423,20771009875323865203289469905420893,288959394504172196780884574,2367161405736433252528250471007,170161143778169461150926210684360344161,93547078051767582522187787124387058048439151379046,51427804778020179835093209040532493433884101850663245778403960,30506011840789780536712614140756602,20771505126306263556753721259868797,282921554708838226305172094,309521317247553995839914624,1393963412008169172878099115097922611331716,3060294170850303987673142149765,421299389349075267984132935474863579123764506285719335492242915992,309521907597321788165472924,1677034467512700373543152785162905922912926,2436547709794907636436384301727,236611995357477056886263443175060718240,236621487644028318372981568469512667811,29075095441968912056996,162184964378315542895138662998074639013,170160007675944926353579140730567705260,227305210901653616742777518,309521317193286483294438064,309521021252756573402251953,309521907705419173802721970,20771663541514236550072381660644050,170161467454786049934808116672653574873,20771663597138697861373962836722397,34536322565486463107807,20771663597139435731136911218787040,170159196122080137613480484889288032995,25475964356764217491936660864549604,1862147413749195516107245573081217633108717,11195671072365865904995880461569725013209105134,11419310161540560920952526444180803385414959864,93546988843340275389030909641097106570318193410812,2535598632220308038011507196778,25512520164085402100945289176784112697380402167737890565047250,10061125052635147214813601842742230,209003787732831455729339331206703761729776074568887664618609624030,170159033565599765058287200737740506088,696978715322273232442685178436080498787306,209003988600086988103123773951965304375101389844261887467714036721,231608475156271386787128387294973403863623374889848807558580850846439515767807]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 9371599230647993073304656510119134188405910189317073387192026320282561571200304675624980538691110795021519738955346536755229599466641299065834690904015404613144636995867647259118394292459020028848444255682646018256041805666008538862990335235442590205107176846877819595421772327144485968906983738143405109588364805458503156797601359638916536891654864288212440869780013437150664814720438490088072337166220117180339683368847712702617994033773736268416533639144734713181320591655024733481411060471772617849349649616710734203876166205040448754212299123829237045623664275406344262692891758822316033444781029707843077313002870241046547360623230927337569302313883555600712090291062584059366308483989767723357986974941758777686932564241068147866507522943473997021637936753438242638301795344543557634460719340218880115072865840629473148658404506414486216379331348236646185699187368667611607693837086070005192843234049285402789731828619502448675470172119060590325100936627776366692464105838450940692058931857018057895545846868952801280840472873726359150783063822853895715928385482932510213934686171154595625160676544345988784959474084922760838515466248103458504626104511745892258939941381817765452602617255713729301038626759988885714838574508546689875304402222992366968370483872152680369890953237707585491304400228019747434068515427053870887183667917695675575503174648110547349149134709389059634432991779596037195387694483133279160772307038722110309796067165328359905415781245320989821146329852794114386849060074968502965016552948890629645811422155658786822067819505614071254844839119300974228526137772203121104395694338014142238049325158221842008358889940459288273149110467700356306904516577113382537858133072268862623966253180746082067147733936072712886176136152024624304013057550796696110098564151658723779679655496594553407342388903243739908720851658769541478106053676928122835566396075718126481528260734174932324517769730098038844906394088467361580849669220898963191672894801601602999863248113817516818321919866219978522565096499709819824592613315694500759051549091938813004944801309901537803335386419118458724473371177819290361558572129038339769150128954993810315571798189126374670841340987480620836042299986243440331942235988559152968923422077603199498254936870761479689058720074397855476668832064892624310423737622815710097308384285777475823467170245622617392318715022460892726129912209315981799268409726731499102269253323189837513487549088786109336166631234998099592010422488244081018384885283592395886365825204169642917409442207424892380485446710021858077478227353561685381083266205046606605951042571366323708082314331020465094393478941769450221728374167656538323288956503319642932280304532091716239089187331609775095529380627809151178731098563734795333400850420042448778056903811502174680844982141352724866883337677180884483043489149343501203691353789255153939930916210411993525549895740586099695447092918080090339921918221522701081859258509157)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3387157494051966757516339889158,309512756895317926462080049,17039163253214016248940709105919130666702750770,1181544793663738137769156596524914416600201,144231542195280534396027303168565625995,25512422060417870796016002966418178269880734919913369753928866,680631866995914133150873128832839021380783,231608033727660340671626850416709205881682784048034654936123976152358985450683,265987294922151439010514158,30830520495764186554722439661012216,36454765969963087643959,295012731618341065364522312,170160332115212391907878313500628927884,28964152526570973050110250131801485,25513084122444440748045165048490104011159973863734854130648510,2476148492572930182280358282687,2535567196015630330859840882128,2179035620733156281831045219793,30830520495763301056847157573109213,2178972751277585727135343855070,3195115723201836762325329073871712002879459664214694373344252231468521,3194962683443349136059023058246651385918977031310438635081291212047871]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 424096128189278165383060107086340469057419100355955841536839322965848259554342915759371113086197425403096160891447424228326485723286984781432673992102439020584718876023005924076941833712563697119523190604423175551029793344210825136481980634789663152289786777671885348567331567635977592888248934705925722806575091808911187932243689940347779222207982329256023111920341455005932077694752063276519996991999117334421884287706966735585942389579317721799172351905002862924022887798262313601984627303466400970677839740547918096691614690313699749066510449432870203396687851809553630166362688220873200507750362871616388600812544087969492654929859723257326841132769441491892838711508133641199041098823824295646867894591286519982520401216042847479787483000648087054977959171150641420346047781283748028614569746604516900478038313983629149655195356657730912084402882203864728192281068316972190560114490187158790372177032697912424959577281732613625496931158150554486504689589392098943824945281274878461473550884526845427701477343600349822877059014242774871996842110988821452091112457602505568114485979157265982384924838487394404917836230769687214698979212008507352138379858095595826642552213800692927303091144683164479285961034785033914186033435000544646350028033915839513202459784203410126147452257604161192812317417548505711025645614184597897154523296900297629906459004685854766275315206958904290579010832051352697658054700084913373029463826119089420891937264632469999433136173362255480432259786676248222617713525067590505014886329156204493066251865060678831202769450543968250819426763038432444910140296164826584013836650971845189434915725767996004801045112027818321239217688240696938664404807277001135631208675347574877193368524042887550984322594615740950021920071376393410647443479582540756750767041284910775276948534945949989551587921953567215340044147006695320227418234372526690117036850644760641435055169947454983179719151701426201930764037327318794329113572404100755942670085574639033563219024746966674408577865372534967992414963054990123106875905418591498240179669043929268333437238821281975762312286401654026805234268616155101195365801113058108061008045917798647834934534022425738293967488342494187986521808298814029890027733869861329964332154817118049711160649625439331513193941784566509561597324738291973335991975645016864253113773495424352272710654801291853879376591389804649054621759837717981676738383757512112851301938847338593261987441187809889916949504713239501745542648552507413854989382829493970994330765862500880522434673271960894555853611201114258203468109387039736739366529711532695329378741328102815866011254254504974106049334704378254566626906879081588203181699273993689367230326431161904568196419511312681761932159639371204290364581675229908378186588356246331170082566740352921360748390170100691945293298284041231808627155295191004525166817599439135261081380)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [309519841453954113461601802,3109858921119466423308212684299,17850105160760309445463618707539484,3114309333547103368652967441188530748566636214702433683024,1393962748367875472442148667154574142260865,122355966513232317889618808638255663951001980705447733306803756481853161563999246111098524,3040749547585540703451766783885315907752936736837620778753,288968249103578110230054658,309521317301526822622414595,79291638120817755065834043360287882895715547531031,4610024981432210894410714139687232511778525597953629407090,20771544757308350255089959535921013,680631866995914133150873128832839021545336,5026863768547732663884184531072116609722822639187569199000,19797969284462346526698982211897241,34388009956583444465594,5395033893104598703617467942593711546035294537277879633882,5174360963117194666684139170815886702287144924,20771623995141681014752196869375965,15542981686748600112579062175528347089194078190108253106956977768851309680999176652797,91354513298215529447546256629430141577974916892671]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1914425690346437260483675395516740925350173174646460441825175174629821425743541645117817007303888846115557397587785727373401493808073326737933167211109373437664349587370370991805728423380592241726745292062768889850278462472894042398227494668329943492141943035304048299704159552051585612297694770907316773017901482334712889435308622453537583142695305106153711880163275159442232607671697723757714541262882783660683095607885896164643371585722872823493012008705043152797552698409763820471969049101055927208699231973834558740779013927963352476161314491540630321987468335137487784846506305855679887614019044851083871940830322525166993966130974726309880338155700074680798603597404688354039948039477266283500733426476142664289167240284131750943033261587325768590484142569015356606745826434629157459192881260698124460907170584269891551403145664605563634934648407469576617667391897413476622121572358954119407754776714584575918543409746026642670220195093265120313040739402436597211716687839376615749388338380328264510472918660291160929293001289724876444493559797112875638273089365450067807423460651343387646689131093926789713092053202308661264823640888713028179210708971346265224973070577045465115775342017973753710424295958977836845961507833902933999289815165613693590295249183993613843468794748578983525638802528678298133556425908997093539833230907285770763260775349043121801012818490318784931028483187700091572354390637785950581864543346121287867396655910204803809854551093462091949074174115813609741578879619084034861215967940559490522269810792103181131400972643505673350869904473224388995666070396215047588063955667425060688340588928220246000414113983477067727608237256282728855852738824842914843572823983902391684834611655526891777967322804026459401084961070651378233084737840074522581191817777254900810717164525056177624641124622638964160888124908154471190166334066091078246798240146716083219180433486728473021125720810839672624991341927088935554274102071849226871318832793561492598604136375905990068908259550116255123410215645777633140849288782749169050949769292858390663447050353853119619815509733407816992558690769207325787143694841737184375333476781871788130396315407341482484991691422018197146588623314336069415573719645086914606768830207721401977898530055150927409835209547842652467043739085191980148528763779700627965838316095206648634264188463119071225922543341432281390555786188923462617018542096776120971896376929930242313530007149484666626967940517329869552017728669032948213867903978290557834027010154385645119650550368654603863332499286716433216405161310847378572406899278513182278462285588555360217961379334758709959205447522948531623157353982879657675410261832370542080959518837057510059443447434699814422633292281821099120097187105538022115523511202386666665473537338151132952249104122821022107717856147575729523041658426426790750682649739856185637710836502784317177)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [9946818448224076266951494919852163209087469623,17850679612090334842163211281516600,421298585316004947517265666395023527957317020093370862562313881739,1197937505223938101509312914254782700898453,19482031696802539784342,550774568658620434343634575660084987566907463408666775,2416724948111604731999782226073,1366659066207492733503746379576787187255450,5394947051038000416612431094701185042107891965450986834076,2535523668783436422144662128797,2535586541190810320817108830366,33982767890037199371798493678756868610201353767073,83086648750906403705342397664388892840,9367750238351931961673881515684724932446988650798666107052,2535569614457565370476894111917,658570182937877378986816580942228696264553105737730241,2967198744014156133020558444445069581257068156343013624042,1584742191379025358923307436322,3065353287512289303144247969368500921482347292173925992739,2967189763085479675581469044785770183029551459294207559972,20771524916418241695876078283933991,42186008169877081323448163696127123557392512267635538966595757378359642437,3065317369648050258874130114480413671504174532186744670557,2060145019929353439854069303652,193445989334196404470040935,1393934830117289168279579051821067371825525,3065326349114110019941659557920025880347047298236288715241,1685195793038322373342569025871726910620820164960525877285481374927347,93506482715947203458266570502998258804676520815726604795352303570395238709840963797895679]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 91032202273846075663801536069379270325525088996653642883957449410811756592391004404967172194909509918591681476527791909608945565146502622587744935765419342847111464571886497504509385618347448647948261603475963353450937175013936994176190018191974538261832614388611172059549016497693870375799084706972544355318829240072212399899364339228851749504064815835433999657978034671809640824059715574376332197819181509913224184134726637351283202694959217553060107442603770166306547904061490039053205862047877124637438821489371853531959877084227563409462858418640541639257317269927532541446108354221371957673964677291297567769335620858150512686744496043667221008914865531343487894468190913830312723566968262264812356206799189035318398247487397798102482239282113352365196392401695009759024137217974192852300541790635221431697393223563887235089500875852409533832064536996027419123513040668011379272981909426934354279684340673437999184165565637505387294481986268098637136775471646474603928933574033993810896440630709407189141858242920778700691711901699413167070677496076670912583207507620685660838239542444273927348521200486679064184862287932065727801003230658729371157751960693298134280231305438920023891412452874831160082478517057839051043709486164953235320529861075654353647979835566440027302705502887018935311681123524205541047906985964567085738709566410403627577824340956637053025068457608686812079502461992983305734363077335337985560238655617911703164267250119479521840445135813612600901649876147876544729354153303270969939306531303301258680521185957329479789249123319427982137027816624711303660033494108958259776682744138188545718895559577347507827489506546490462028685394856929096678996407916265789423037119834132938437475529828704546135414672818062511690336917074353035352533312122844301571259353395026408600510852365495693524199470975597205241251387603141207774933660545559063659886754646358226034702627391130422994865096786850078855451101266501287280506798298853258388605604460767064402286621430579009050470707146698016829047985448470904742328375267639544799649330981995245016618159464868955794652897640829153774782221503223123130809172531624550754503496955976829860782444933839312495482886232801380857677345439977938860609572853904075683246891350686732016555173371635932121478277559908104465087045580382247363623783801346030758088630843066168010201357014183334892020401286042170828494567317527269411997152200601208218321055878489291331167279743338018756953766529699822453896371967690084038490641930538411270147548372131133019995927217213754659646033604840680671665037273690925959700579672692694646459762424988245694464894089030635258912395971634496679536405178666015150061926981721735553163294022699674377518826747491421372720614984839755130635328927633564149114167736120145739450224654145831596450823028535905616083580424465593802631233385319615316456)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2967189763086416328660537837816640253951731183745489193586,285335421148453955318237831,265991427100934502077024904,43849331369401199848266081197862680351461668932233,421298585315837330817483459801140583751222455026412562970825050766,17039163276476479889332722964336480395108305551,2535598632220019807639113583248,19960030355466986186761991059458708,2535528504486714880661361871509,2535523668635592042461983689372,2535598623364970281461831846647,34388009956585592343542,1034580697397532608596266224913880321641466,3783299521305050683860203850747,45676074453686668000429091268194239489810660707325,5321198697385710410404862865035425084978481746057789819903]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 38048149291273089508088750543606324636547681436613969711196210585773896975179881860680107601443326736091182183157407265639864184074146564335961074517648801750522113831197781187170664154470867746649470565245721156659457990513092061878052501917343944750338336462086891854447622077452539864474329183117101429854577110715232331413710151798676281843224221178553876858937635526629098197360570428932692138391589110241176474007964095021169456062971227492615198891451862264096393821174420250440830443049726668804911481358739636378553591162055574842596269622967321414056885391456147017131659801038633296154402264029224911898130621960826508318870767903839194677087279218113800572537064927987445016455255232350174913827044304372195502555930498895895374188069363237304018272983653264977280297038243651828671689252293783148153453040940489934722187590389830479890553640284664537483688845915298316976650484133844043453815969000022952438043758694766386339530471627192728149122692909000141212149711130229890279183584855794800304853533122345190554264210287298418446488768047447157997139719146011668958729173642122387033427175062879246644305174735254246002520509566475607233263615394528880011977946012716852138264743014908851371907498818716625217801101303370948056888045257526980669907149653352972230401558583391887772823015888818822963873916432929703190192014042587901292690274121620097060061916742463119989592116799430110472731666314982450951397449401014714124861393114917811848260374367908355953056680803690230042325115535009516156231999979086788389359964284702766061142479287792614071747930837406493152102890193879684547228920253661000995602898246234643476164027621310406147155396986948557146597922248108841547992325647240827145508882152478041416184227948624874331196483190516151007994428015285823196989343539186199872097610298136165508038398658971791760485351390204538987553693699865339692265429561729424860076103429819636241106164730527248584338011046593954793116461061051786900019486717197071852619843148099308801909987412180509476391801948332242560049622521974637115229570100448118243586820427368671888947769261798668485276716908999671643667266275518797429840875369844776953824005611065567624349829191842176289598894103985309476903148773008189635575335050055558854918442733358467341912642194565880269802473428295422014330701443983381999713921533109996516040728997488641377427723298998512118327064151565990073799804284424930818224259320872847540328890175888548911662913592191312977588880817434247529359643058203416036992073719232202050746675204998518797022354814780820523816601263947646680269336315922905175528193993523248760775431864004579376902593291519826299219795094681264294826270804492093877769745428448419541242815546217516338761349100049697364424695564330774762144489620178009648630130594969463863161635498497841649456177655096774773898291109)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [127327923652521819281058177050139715110452284166569010474450270275952011677551552046320707,421293965393605747860779649305242823447641333266075806387841289308,37782931523471180516482,28188894899585663487294,386162717893179215228815123239846186391609611190390097,13478673616375148292988166048574846437490323806939781219829952862732771905036809260375,28188894899585663487321,1584732519972108175907804958097,253228318989209752806562236530836000146,170159196122080137612975870623984700862,649560388979503862759156018531305577326080397815696890,89161234496092217261047825756295834072614939053567]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1241581011576235523182960112693771405338800251411145537234258671779823682047156147831438857977320884544328252310584315521325296004808871937460665799288481976108568431143853514808181565121321065965395076315005864419094353974146842836539845461534710334115497264786590895325715577980510675319064632088369872983943757777808931221640802087651238271222303858813991908285669468921948768794419158316527431550857473822970817348204440230396182682278861477816747636701003499298913914926631904149192322935164483743762490384746264914799181148043398082681474254219276004147870353022855471008754569373242404230646811213971236474084888836670725507757559092738245353449859511710995061395792080971771836954702143683551580346381815835615591112829604820621428624265343107566415085073310007796634816880699390862017508935845924839315015446192425897934134531935765979445700869529849211722352335850620226152727281691156793889400423282041519490977364148479186573563547638572685928146978509330244943246994839879313359818826328542373246596140574671018107466373551297601146033254335005031500654692070778494263445366610234232538426528286568515766449564107572228740472623486015235543531130109593897363118073131462313664921042473262146437118980803604323423405048485692778932028177943086179257394196465736322062096734339724703361940383844190378800258282007052825701199125983570802216519978543517618915007524643414385233226721873498532868213334547032546793282007470071490138477112369873363895732480303150305370259866805590266040531304711337117578645866302693335685779946145607922825421385059114821781056305477985753002932282139703689140954056185674328484903214497613061693736035159286173181156783536338424428785520722997900140024869103723847822127750164520153810152884887264619627631610505084284541720888136814573674124761719089877515063875641279580551213307127729062111061205223714237149654986216674345302453742946347603222328986500065312935618061047836389139460669384762018976218995353744534100627915631575480743334253414182374689380609277341392026877509261699475543119258636098433710335320392874061118854666392173082347316143245310575264507860811162224403334124798033005749201390961722866789425303717300602140359358419745183354262649329399276926637120370899439677142208552111615012020116472321049629723529509078385413953537639721433335295697039781650129302365231808146739994571532024077307971187736230510488354495191107042337253401087838118223779715874993086796232697968801870273167660571674784742331377021743750587299987700062235801114398304088588658683723217563915976263927854762134564477755084499683009084247637462191065237805620020146833215966197837010984625241269334569416198402028444000482788562956115981373461193447123545870155305256197618897941069922070920750970758233074198275254687046839840887420483532577467245465134748947171586503687814600261501761608418592876)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [265995558306801545015479814,2416724952245134518003498765831,19797771170528532677318195191369283,17526081856871222749514195301322308,295005647204031174551424581,295005056259517751550955078,138854074704104950524659403341556377037163889872563,2535567196014909728527961312952,20771366353693719840076122569887428,5575692682334798339896129305199492124952350518,309521021180690184077528888,5174360963117194696409209141979780315047677755,1951196625802976387225718542140,2139382853850444818098602659647,2535598632220019807642335727424,261145687928841642823143233,309521316328595364503637827,34977260815278487686981,80392269262707496457604076544588847426504640745311,2535567191292615268062612574052,357100002120987682574107424573095585406151314055922620142533267320,3549230175824269177,42186439476367408811387577276080749796861020774873900988550687471862140816,357111451480909429182969841855213361427749051247711124342732083133,2178996933336257329013024509887,151275232597508201802004494266165632487639888023503,295010370038888412423049191,166465043830513566685465402648762311197856664950484073260396307239838822289398,46383186626404536603661479485233057163752987117940851364331247903890493439]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 3358635312955679504133375133460514413082239909224612812272070196126491353681410689429840437117815293170744587276677299881278494052901806894349315293821034277832425132974886521716026918977986913345138281575305354385799116478817909302737233787666426933540095851794188319233199966925315143717015695381044325704911266880250774553623883543164605536616613431125458768608251505798514329905484581327050702308893814485248890432776266976653003077861501205121665971227094679805411126675606345956360261007609047447011270619597450618795446865108943817611819553396701564238626133546874266961365874071404325009892524212921217272893550022538727976187055388252051314039505692044370324268210284347119707013959690980243315733438335394700337891704926155840778219948187184840628772752266129331636291107689151838632955786662832319992302265092824997788982614522305837825718342119926864094656540331104644405051119074264298429740093065601440629344188168970275419936447016879586509019898515136600813993458827679627208411978817161145927846358281291129301182701990924213747844520320121970314412767386174859521444842374997823124084870138176649770139490814080905115086380159331293243968189071439367436376704202047667978601258693204418858148242590368247017804775979014789040842535432928379737695549850681112477017393426051650786629874145144693279817235739831975652744481660081891258210327620865899125471194125861366439060415383682739487147021529319183444319050874444273521921552204932987795110685177703035998671995927079720210088262718929459443462380975599432763554009265052384187710502098268813504790882186904260282732490496171342907167247077720216072546215458608621576924942188396579015265542046065824164454043602984110566575741155162236443809452936082675929113491050516077188146414066828205247504914128032763983039868895177805923135913340559262788823504092304971031214420251988305015041136593594815559743500440778294672026361576108252593891392511035354979729919775856997658324182056362722699379452148468764944412453191159829969212761664848763791874428329600092248136374800307784265641492965940737096187746587066199777017097260425688594367332232636147148589792962800195074789404974242447046352384419349018194762881525939996957698190967766800248759592000879580428225160216044058031586120751780740407225810387951198847311241953093386437111049745995159545906688756298463751171611431892571338526964994999691117274585040739750646839162269292617986661518449279415540590382248901732063338067020150998521110162552627727628100706462983352586000283167639966398070522263530416950054279755389971753543015313003911024799084504768717872217832158182047381893115310277583422935296997980231768175405616577959556914922515165338676939065074716643352460154517664816066016038564654921924033704009457664512911624006310684538738324850771470365771966576255905781)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [18596551996449538068538,2535528505667036179848013303867,2535603466890064579184571404375,15497563588263930024928101527310494,166172729059495779901203433767468191914,6277835138839203726278978996409780940882912530005119095025,231608474253002916596521219405483985665595866973189057131743999223643733872885,652577296544666476773467933829741529648101934502564088,5174322840856977451371709639765039052998988027,17038967250566775238913589023623702496122786134,5321375302685937660387738108648751352610562180008202850670,6277652509955339384270133057783326501090156547904159470020,5321375302685937720277434686733920922164493087999408067032,5394761475405206636294817856389467354096539449455045890535,357111451603592885187528995621472575239536995350444401739784901113,377182886458134060153290605522074959534712563228496380,2535523661107591045145690657279]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 34052334803641974358901433810794717459795059334030775157819458966491482321661945656600421974019426201854878637571965720502771576804508908101521229177276080070897133777981866866262776046029957296691369446530986095819667469935251940389409106672175898580283447461241847916953814262213527238115580848421980222983569673089812530964617007255100187588710887259127480154613035492851428225676315044162129059037196502148151689193943198273841736190305733813356626500201685117360429696125831201476150828155602526256566811368509643533573991779602022504499099191925882412832815725445449577381492917575406706732462334109410849199056263002305085006429044146168619494436245235509097940795026965068063140267498015102114755058169573849468634816765316292596430312677335804038946841554982774997896292007113670793511883021735147042795752524386315070415568401616268689261864874869700876469919834909023212345799778279174855336710961268516820286746836727070443947563366554598056493059290153890501899408071455355879438549929410000697340793716139473320141643381584420115395716562618163454294419992535255413762811288865678507700857822154069484210870036413836162261128005035613486462586377106131273380257737349508741087643337791672291272593441897772531016625605555244195093866130887560270654815294708990697495010524539310843412835034925457057421129681066347419961221773340582269776394372352325898442162621032171185732157492610177591976578794970847608373043245265446255985369360210517004707383842518106746055629549407321857008705925535301467925922346924746003381697722691137609039921966940945558081981531008311564328988241910729021569760267706757301983121569647797891557331022587412040451105412571965603753997770646518130959086028269663135065368020741886091121467236287477350009155816380987432349708662543394261520944042820934978393589773663695581861556565371894128720995359179189768464045465227657615489127999993380811493275781955125082016789268732573528896120208210386506553794058112399368261678608755229884177165279912458983470397062989489821646656164162873076394748921627452829642350042162560203319433455281131807819104340087432515283932946607383273195040681531242694108227308673166785492411812091278621885111743707193352611447983644198838809294522513298696942176846661336818473635457086707327720132869738913454524055649155975521202459813577373800417146842985397164178203597922369682907991953206324727162687491556706774357593701100158817198879077698822652107036778930952059394744548761751453316874577061586073804725748874095300566071188678491767585649971467579810807223154799440964963477894834405600826109089699741762188320887849096588018127828076198799118916374575898052044923731587355357367324236648442613417975468952393480825376822875854052892588626355534794003506758048413087946612440508017377482310056786916957016444548520399725754452459588516332180)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [309521020099766891289858584,24795396738501280453205,1862084285050087471287615640152,649581946128654493577199522882588142500620322820707010,162183422479377574523268365508885369562,34536232504480978457308,766334374842902976919803926405700308672859214653018874,2535567194687464722361937253116,2965857439628924056351542933775114078489459836544305109929345181078301,20771366446794585816978292242797385,44196117412835597498357859927616235907141003963339349695452017,730409567712768916040561104438254665990005277121860480,32468539656637070857096,5321186723666877702647734712204117625162449586438206510036,85080409535697858466352200908467622870,5321186723667769754236406200609677184811735248621166777322,3289470605648823926670362426329455738105787074769431035107832249209855]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 8051743653550894530674813923228933131089630795137148787964258073607111192677389631746520556079125964732225119599843815453720178973034881557982768265684195193285331408419119531522704278066122928353923366992837476653977875553814315300919874572550878656113887135035243027329478081317449349179360662994666681640557210978941959407247841789679736674372468773645834669603557877373749146871758000738839392511988531025251226279544986918212604487590109868733271354905268789736091948430662933084865052902737327644085066441644368153796162601584996105064625390238392620049279876249340748489920444326078545708384672575632471147429263926191596959190002890923832381559621454208690982380436148079173458911643751046010441855308939606197332319756804081488577837097127626829119925704417968499109377782114402612114418655978572425761800186511913761495086706721957984583266213747047731066934666166358562366653977278664729258898066731773903326109210731293314741211717738363454255163395236883189690741608656496667701818092399551763734993961896832512337414614890419658012541044163959403910873215830392630138088926950294648849805261427069380760400845000308872590608811353504530468219195058219645670944145351401512617484871577702092662925589748437660586254666292351116566309436080252543352428990054411783820172847111627013763576748080059268176891718991718754432573230448826488387064959806598264197282715430237081256169145400308218697346492542449659813020720719631281022597286008244809709325826500860124642238014596443845011916081030153697917332873397986056085760814407767081633892362353000269739442154174888147447588654655825554484713932270041510241851828923462962693641633429590896453919519362132721202219548740336935003458919207237346699757628626885793912400870769235474488947012728089230312569723823332716443208556644311786945153584759318732616595115073799832715011496707687428769844365836667376191967127288328005707510813780823410466195434663343202563548686924061244281071110715854657642046074918289954200135434493721775932664955453981692567603494955614116222920201044234997366000732479815602540628335215092300080732427723620011724336677970719860593781058963270153575366255623311132531919157777822755224835986700179566690098672269388641143452591300147760010583690391597844937308819380188224008424541747604584451648538230081689213559043548998888729270175908509919180762674367207302809021612794504375727129149799504172256087334553254370836639584121086919633626718239816364623772648480604041547375594159351368362138455239402251351641067903043604711763651135689761892546620705333654139604700654723775842259444448225326205782280933626743229913368367645589683861480327653707968120047101925862956117709919914071200192815614524750363794652132165210702143861218719652581707046336897277870466968461497017565261165064349628978821508630523486852)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [9813003087995609515713410331308085792603657242,15254035992299359008612283017778203,649558926228866907061491053735854202290338083744896034,79291995068861191755711889904911668004415347807274,2347417236038132338854605050926,20771604178434959040322799882228962,649558926228866907061491024022875112419883270770644331,921985395790887019917877539915415649702263816132089211,287123064924724095604334960205500667289,5149560463522144409717474065618821564407345666724149768308808431031745,28884498559839123862979032716596678,649558926228915910381108218612164357900374331720586712,5321201699675582859777050800588739504237865638051881539040,5983512152294785016226471679564259566603954368316581729766,1043086765628375525620405092443592759348848323841092093346233817912851958944282908020223530487,4697636207559088469034048605494890321649297633711889570943024526829255338570759823066495579974942026656929279]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 936673641272083509292222331185432232669504933292345183557157808521095992787802374295748323478211845711402162190041728819466366179581982337037173468430926735526455051459583242627251839015195847614117290174978460881539364476158296655262883117359237932314951162605194382093328777315362261720634019529285583888259008105893488758199392784922212174620453822726636687306358946640778566794837137693280667085751904403078173447749617114138504981392148975809127161873673698602292864736627983712112964326972848174081262341928525557591788083687217586381128188710609977241254937286716973146756102761366156797536662855359138374122006678334814113809306470378708777204609543677163781778410742612845840036711516386170359403898171608624497998352358048833042249084669189986558849176240860991893195211796102586279111079505085945899075692338553455330316882954611191216592215332556834500637504646260067116740758885506030485584713263859768356838596593104225593806474089860727480872663270555014071261183673132832450724676117392148274555020252460623176774100634761752334280077330696568683387074096668444494769613635714330664348496855248886527007056306779546106364889528786328093868077087668915749312651708925417376817075681613993526338209774133143636343084212692060712448965299577223253590369348699307176509097095077385487058691520122709256321426142126669939442563565751087683303362390753854515301038288097984358185981065139038762094553326332000701255789325190255827748477588661639489419687337612101701718608916437170491625191170573419428964127667003607930125301887885612606997364928442010898614393423830683293094154269824454871820767680190534557615507369454637973673182332105474965165829187129264842867070141986185880907945363244813237047305520468553323772347103423746746987023389903191650350827535749502228551871678926665772757877990801530728045423450860395391114158856396833523038684564436425434364299683095985858465465528929390999771154664954690911812205406324649493832504215238118606140960860123856423110729023397608141514018493941494893077881066672763045277683704168853705722094873784043734028654735499608164840034072733198703779024967780292835668210664522281477836337249051305761206296283273234045577953571808254560357356045922906656233560147834452855263493855497798212133805022394298832805611594292409616429684035836896784891478661148778674781473794288215823989374895990818446972770595180083184244156631641666374645877226403309877643543540657483193986706570727116665457184425132916930629191440293598706372390433155691380606684158212218521680087918114473997258638581103864274334273886750784402343271113646856280840893851106962470837949077763991058750562925684323338309971266495720498678604795627403817060722103290913237518179051447300018917685174304166676432575066123372911066804901629696271710994968366163151087660)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [79291861111922229865904666018417372121567244965626,261155132878006552507340546,36454045292853947488003,46041449863019393730009725455463180701736641353477,93547256359714550323128355225456792172783081379671,658865095573719212306296994030896693794649,20771534832029731627527569276622683,170161468306633891232992272972762732387,377181789082781192001706689119206878612646434601293694,377181789082906418571514173924311920005202211630602186,2534442345196889488437081256116587752881805458579721241789903183403007]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 23350327232265227703884237573451568066855035125875571458819072205480974963547193173028538067269794897654384652554739146677895466626253627664780509717340425811957577963497382786255748636450814704687332891009684024835724566108095077628830580610742410472349456607508373085000193323411948608019412310440144931503375371386916869063730540374028872747490052823349028889475958360639703489951233021416290873582494653522082034934712256101698100025185557849204948360875303309341370867136959523245951070159553444357143961668188637422444598137979276058866680106512782643664323994996373157445327429427707235565413597689014676763306334532339128284145517237943594452884999958414186842570835127043758181712626862549472361992134373559737991423487969254406081643918856676160093597877580089720279325095392622980642983165004196349619329844477785801548340348501210903613094408194513117977202418524072912982154169251506749835292472751707904940032494309482907328493604418609277315342256837885678506285631631724406805485004839076368285178843593143618948226295120506808499024423757401925841743497445114223533833522723264329210380266703770823605897568805881809056856915480688630371544972807396598889684255803623594996979018807659158779772830103245178297179166409960156276422903025756581392200343935741669522345583564392405743842602056614889286979580502939306043608180951252617292009727625023154976641221370433252854824786805906732887743631572016082206905663225227515854764173478420207808628278566730225449134578825654905516203017178564392716551629479165835240075601898281952086333547102928523418334632804830414646821773504796291190843126059647668930913395372046873344571103609078932197547407473006346114385343142781624002093963628701907898043078980209306838083935987665978305864352615649510949093302473000216151525053754281463740966423022884353487713132418493430587830032754353751932021958116037246138816687256013544270093313531727599846039403152015210432332587478888132149010930858522722651416231450724700231195483163326165646701651118732273688346566506743883476423975951420037625427356263957874916203963654247454029513317542057588518691601541527028105480739837710440452962001699329039255196044505005892122708980388200269965185011105764066304526281507814935620376485537999421156577436374446751319922609085608309360712133811803054336566521271105347243680149806087052423086330604887797522884805165764772280103256712297306386192584976176251518708265873632643742691129048441793279773550128194185370389925413667232731533846548766011501863286624850465031803097892276510627655707493990739213547789497315767520987354420419630132555703491830437662667038986420462622690378641757768389215932018435532215669373353557453189995307577767990551523705231108153954987993749)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2139382853850444941243904972808,46042698862644188476770836074121933424394779613271,102314928117172765154336683786472114413281030592601,309521907705419173802727551,309521021829408666232445056,170158709324407545182366215014141843587,20771505123888708074341511910152386,20771534851374907582130056791611646,170160413363811540364402269794306054413,251482546378110280455739720,362205780511586427553590529519435419421521933083728230,2535528504486444453575875582324,15254885853956009137859212679921256947897883008,362205781403638016225322314090720197602561586725771677,261151591103100416586176932,30108635492477640694197,309521022099644417903319499,199128751789932634616372629915128042575823486890347448890966006225,24307708958732010481705990586643867380941571413914813968538066,17525824338742845138919611322620372,2967198744014066930039764321952503440302511008557015095766,24307684438803357341108103206071373505137618238836427222276585,948683695858938744932886152761400452935896008028946199670571382654683420310493695]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1418757448162088656689561878806723667876745714901419971444653882891369140494017729681408344385312096326107947456698399956252172977141919803309054612247133169573156619149661188616612249831073947953237402879200273566430483192337930150563324194880584541857615691294912642470218064892831405153926074863915859911154381013637693159117945359587103423472228449132589160630470452630230040412920116905271461136538756484856459158204410953778411249585127273922188038684622357264218785179448769950184390014818104337484302107773139437563301850063230272568786621504823440533817452383300040079124675646988792595858137854764367172004845508762441959921647966353550304667330728699852851559642151036148004446736265971255976779773828697194122520581815457870852705345116691364826293111899151885036285477709023175130327417413812638547526367296287198129380856668750446544401262485102418137889025250923552900907836057888440024972158223860010143538491209239696239455552717534287747280137005539768278531366350608485491950455791138186390392196540638632978222917235561702091399439000385690965661317286736020465657990943865262503073473527765386557958872598487124854942675770884188932875032329697709540642861329049678090041847221922553666272577794930976146617818114148158792781013189346924920804089029274874090891586469695884009782958292922145660390516527787909642508304068150715278253226309886250139360419221677686355007484495172055471101909013260480305147703173402308709116667341319427597099707950026323505093628970579240703513391838069772826256261064698740876592100696101098128322404293311471913664555617430557154534863183085006541752397473136228911951627916709771648542455263529134557853786759859721346128413257322805286558645350028452574589285184144476663219518463721290907535898881179832217697761524792773094347618078135035268405201059704469673458519144196350911543095127903121140567486539158592937319310701240511947860049627131638296607803539436353477533728932289030512093416608843163551040932955461055165395190378915471803342283429944402958989291201747807236244145516765348594648338537725033478817292991546191666240595826285765050628255409804552625409326552705485460036663242050304277855900504926658613509878706188945453501725103969016522959298241749729624523486903330942349034321892662891303324328169420945218806383814243299613741845668319352287066285428738184031222820662639466047316177622231507335206562546777383912570234149691518598064217844340410378935053735461595945084917222842877002223936804145491212486987901262164025538773530045527101139944608103175285842615219123775375778521615196278590766143051868892075958465922919396198075931705262397768102655304781412770474156089954509773173635337752838805370280096523020932520484092455761349100846476003386512099975589703687307475567845551138900677232464241588294345661717903257843266628132857876)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2060145019929677868381021690384,78926619507073987600050443183276741131448384870982,5397286720746553354763843559018305232904510068,309521022099644417903712887,20771604159091850724716283287853688,170160981271278016495393566037111691901,44196092856979944841294669374439667603260303795631756650601092,2060182498991701489093278456501,286545675079834017578113749,20771604159077386513540159051193251,143572607906006375960495949711672105932,4148395988968001843699104609806526813947157468,2965951230374922315543922439033503756188629651011087311580728903982079]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2383273944913354470977626174681947204785504185027968728575177776129783805832190198485207783353676359399781415789189523466772808326508721540074988720482115415941220974969104069634994582170298655164021260800753470543986462589074604011707903642219641271495944321921385160648104693808459587958473102578136598645575239836361348386635686737635321164967110963781558912065919491907724813666202868131517785763639840840251077857992140451527050459881112371932096552023971207242526524026474007068237521545612712451174215777105790817777286882861888538674776644989067632196031668817641102917264790402196895184859871994003685681589215835146392868600338992438426896452280263406671176236570227788303188336077757004326338182245241557467328042279449137360289602971885776714390236111408977031441613460519121660820777329305315151433396660183635435551485669386207654984143641451693224712455231491266809679050290454806338615973831580308568675564499701590449155741391252679709184435391443164417060611843483696579959460972676336057979574216957129669091518590879361504829315618734938732460099287101242182299444559307093760281792395338435924431984385471284702111645254958079989494341190089080885787813553354302316135897538022076448785980985476527457601749026165679645547586142268986849153368094867747969551734727341984791566668950281687397485979679440308428871664949045775269794826749870416793079105703440124903517252874391587817201571437190726053688472965859466318743987875285881157984570644432131836395409044214866381489345727149139693605120729100185365240813807419604519199449920787254117591140763586180449974179464848723216482025189284348779852206835404270709658636121128912563149448185890722255042231550593977618665764236869015215026490090954329447979879389635062424798104360702644839268308138430635696014973587169419853276997510987753952840511929369311643817402543850804632088914219190060988626532587732915745339341307686726385526387534615651848644423756406944242939750083091940816908225903272556083216871449794023228672019158662761259034645195533449097478095235202248256474854011222752453974310119140140544092807084375058938662511995363133378138124368111127382185271830666155755860858820547214414646536455770520995016970510242250985528433452633837201049921768378152775186826673945851695671791708449691049621477003244203019450171749829303616801829404415699740277377954073015877566510499771294498849103823650931755631976214076315023295892471771533389351884071783566161693079730271561960879446801266587553729259252458971525809828030435857154581910467669109304712421910365007413840015420635388382115362613838451614898203598969301590271494146480884138717021016780478719575223703722738182231662356200507933901659572102364750540700706085953901608088368628857301411074204269058433527034458480030011021204998703495172791698297193809598397547405456415251564969682549)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [302264220284781501362625559,34536322565478410050587,78925236702964709389592634191579548643995123571923,93547256490385645141558626007173070038988283763925,33982767890037199371798493678756886624601473932593,33982767890037199615207218382975652452486546578772,79290612112297435119113842420668748939697549073901,170160169955086829800010488546048105966,70711306496434674279074244795248281387132131259817600133651963,37783183674455060569596,11419272047917972859286343866358539901074955775]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 642728873186748799654023858769673560046484038689306643320764811968325559776449107576181363547195741571848785129169052147682121186459123227852618346321210356677609876735449470269441554667829200938806249361891754951489816889455669843238437687072068681681758455147256554440640550601789057301925071376321325581472960384448141984641635893827042975684190023894710339007937230082327762658451842340621625165375462582157506277280843331285893917207480494702815745240589067748435552565898018739849685511447683757822301199070880807619975469600061401133531301957519820648310187180651865246561845060784008806816575589479866565061922259016770653106834874365387176510406461211305787230907619405337380739960388644455365113787974922477846554388373222393245478021611216502370078095650364760551276464835119778862692843973584828116869722282301638783168578950210547957952301569422164787764423745402952191957278141677814010746875219991655782197627780253133429498470275239078356116770761243071468136603430932865694582012950354816092165812499937207944739922498445562005969011927901209088553943666463310076774329463250892790153582579254028357046526721710450908774069319537072779521522092160987490484772902488228184585139580905385842348873393272558963587588189490076904553071663385917302425729768590447041563663169137800734184135050346046000825623814976471948726889239260647115352675532417979879841905391983612840256141197046501542755793834594624126193168583705692998536786260222807200138787079982186961741678615036219968889918880035113878470829482374096746694679753365071015841052011376657900284472871129106267002506994446135450872899295065007399377828088815215739615714326752045542750771714286715384344758590634621939626572339026029279273073645790685055940437289708722928839537101509226937753809417286197703678314260187237190163493217392114134493450068066676886655960479538984635782715628146627822758964710318513086218673700714093620564925532499696793373768644452196392117362268483943524107478756483388223466027694328763465257553837813141000183997423800652215731155112247504740578848104907139805529894487277171262169538306481417793245236104023414603788551232457066282814175436808708150704449881293279493851046942336689678087195907573364983881352597572491968019811504804762319420754994934083187512159344373209435205814081208093720673855023597344730154147831050509033760007700350652031191178250563370164382598111388523243467105225759052509511354470073024643936302726473217904839464570825919477774090330520741993815183186649924759213543655593264651201242540341882461899672501624921796829269967620722234961746659240207811491260071237149837836011724405832919294852054327916348621039679359988540512618844405033031250992473083702340969595055686933658805779376111218270264465668371406373089137)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [11419342833299028947884925535744638070156746296,506382702142554512199737037401748457250493,454574999820965605759803071,615292333363193701788174016982288349912768,61813970136959846392726745651423600321,3783299521305050712449117707972,5575845144788105459124091946769296540402572999,85080896363042316620249683705732292296,28041825482103433354955,10883939757823756989873998625669652763447844558,16771488995222497312867021495400051543255080660,265995560090341356329393878,261146278008532001342775001,2139341745502133229442694799095,70712140173985519512209261477611493630357320476997706924580628,838177044918550883725201525393435269756381395627433753,3114405120365707479251741611373039164241023607561502973745,236630168396481928782963299904695983929,288960574339203587943063355,11419342834629717435670828586998769538481217344,506380043361975061649217500376461935697729,615292333363193701788174016982288349912898,7895383985614289504844898085962949459171729219,7895416652721513914937390569925262908920028996,506380043362014678148621419679696946847557,8430188067746718102012701243864286421001559878,4148287095951806593653224900031386598049963847,4148287095951806563940243891861682103108886344,8430188067746718102016328316741260261613756236,7895073648095657608966219488320971686562881357,8430356867074841384548061694789159262203010897,7894970182981983146615844005320723543687192402,8430188067746718121828204648585803176698568531,47139003496604618524406624442341544581382372187988,2972677039846907733,47139003649069728096928044896154256207835000594262,658570910834020965341360087218582456384468486885859159,28927161102461859159896,730416140410965654393556641246010673451930775385136985,27156814112127991045978,32469494366986883981147,31879504871771583700828,31878297830102413664095,34241048387993196060512,565752037839379162286840226322805106950470979820314465,565740344354425885448517312278253523143507995070685026,658544238429139676363102869970385384219359766116949859,14758908595999746711401,36012007788691680157546,37783183533699854131051,37782895303323702419308,37783165730425295495021,295010368921936332549578607,261158970233192013135503216,3723874771755891354516119674737,454574852319145377717313394,4659313298040071379485317852270632932361677402082969771895,6277760309225424392192649200118078723733175396232327716731,273246162682239038474313596,265981981647278481251655554,302267466641313578116734851,297431761831604795537121156,309521317301383885305700229,265991426614281858456248198,261150114426746624975331207,253904972629681872006569864,253896560373899528607063945,4512193713694003709455825745265461661445312365732523794314,261149819783396355015106443,413471373767621662277951372,309521315283707463119888269,309517478252862543549980558,3723985993964926137249604329359,615292333363193701788174016982288349912976,615292333363193701788174016982288349912977,28558900489820425064035816133418898,3723985993964836091648558129043,2139411868069124898237791002516,506380043361975061649217500376461935697813,2535598628087192530390775521174,3723878398533908750318340202391,3723985993964836065257055870872,3525783811222792113375952396185,2139310312397661472357356461978,4278467070700948196155867684763,51428049965301943303679395081571925587034753402488882419326876,3367459261469784698387616653213,28884102429907475285752259675840415,28559781940611000341638938524409760,27748544975167638985794910595899297,186104982232517322365671068919325679522,20771386279225018552927245278470053,28884458940920835214720812751183782,17525953113526168670173089349001127,85080409565396324542186070927821397928,691530872677321210459296418401600739631017,126291588978356365786490441421923311530,166828499292906827820281540474875928491,12489457272583550074175723276909861154205786028,9679046146374939158731400520604048405415124909,22529039199842916147858410413855281608299489352513545061431397110250069934,11419310151569972006240404144317350303599648687,4512145822842619429173099827379861931207169634681179725757,6277580686284785179502909860221044250532244986245736423391,295005646213179892297687012,34536322565486464950246,1214211236355279976222443309724670699888621,658853794295781886709487523000013692657647,4278468282136083506145896521712,111947931633,3891376191272148978,61755045704192115501110094581681341675081273303028,32468593693245193641974,32765308862096431931384,610640599262344671413140692208443775684099464984387578,37780733498543997509628,1584749439177856331954713944063]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 16915202199466507744688361432697182622221262689453528400029611941944285245862173642690776037293266866446211277659411659886342224606529789812581747804059310328275871054571961098607296797720605807162783492745207521541271846567502004421953186747807077450347291957069818958584490734161556272784853169855498188170352175384851139061560461415091579770654559430253818520635730556529755239362423902207909203956650745001567510285066984996720866162371914167098149611349096913291214720128758420953123951456948178752100904634869663966248819757514385673033869938476193464065375192957985093699008672410382115690507751037872533164090972292977120563843880283684757044123068579048382793680473942120083778469784490394857079331336486418352022328409210746794502143993936921126186384564813682942771232528516164279832119756399337162669694557137380671211274387290332995343798084806345531296836639678419908132019131454377176808353236669912448192053118759882684603353569798509785505065599832944884853281104413335047562298264078514817899886152967041311441980386343595246455351368732125945921899758245143194339050321603275173873355942557469659596125714177833617776359373093772089251077040205090654469799447924093034034202897807140949460996983514752584717502913507270884909074973188627499717717589048104334878545471090700294054037438596639429328508402701285028991385683066125622367324690726643245627648145147847573722900310564829834995557842271211770126128979170324836371652515092136863038752364413313968963908759764415907350968862266895337765845866447523186093591442872487367345733104943966502411759597647434826493088188049228592019342698259430630725367925914240859248224653095733131188178978216872151465297191254149268616643728885383192211006364952738350266482893775493246856928377713845385223082115289510598956097999265989409065397562480816940485341187811944957436632252164281281063923622719167709986697803635939912136339623012363096902473748094104367498594086368093658831744398129758840040540675364518835775989168401363281584081334256685362446255963213604601143689513375542319683843771866356425495888244091739709330782397384491826410179016496126220254276624543207583533299020000052702073579903818055501445188813910244820610826989302846651035115973379948344668812987518410855702254874118788753705664469475536765302953239851041324572790894739697682638465422179446838572858003840398932757727518268374516653060239672953547946985959671435838611949663329380563326559897605741920933988806036370629194863219166607573808629193701761357347677990439202208768904202491901009595383871203464412995551011526001284037218673120994997661666167785056117000416896449223167686196783005351266491360293972528847916725190825957624460582112569594568604473573517913444623114303277314903034959577811065747505269559224497595799633947682695574142073922481051836527585972770623914639008847030862994779328667733591364201550145973455000454975511321215988519769054759100145719776825718586053834201835788343743219830779042518100524050782285961880645684581449079682110634795948390772113243063514430257560175812594732818099950514749251010900755181997888930345996990733856215697133748787560378116328308752209138905590638998344154274953288252904688757992537233697108357365373917432004971050765461463635682064830633277073)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [193450859274640665521840128,303472260372298475667939330,309517478252838351339839492,222464193483615634893594630,286547592640418585009414152,1238086335987229891461845377034,30831134517649564064307393183244301,1198462580962231474401328521231,17606389428134829904078548920492049,186766919199930102154062224684907028498,249919852403992775761147759165726056468,362052183487934664920113051458534799383700121216037383296393011222,10385792185696870026214208710008856,19229903342308632714966078421950489,549954797872882535423000510619183611535386,588077058090127572922502725360445660225563,11419097784793466888600653375239019559299604509,2535598632218290407786259177502,295005056259649692946292768,1053679842546887887496870159782679946922865423784370214,10973219020360998240373470658198802275475709994,2416681417779997295628741402674,295010369642650810051092534,309521317301386068491067464,5983239774426486698432386884910965839083079936746828980297,265991426019929860462764149,162183341349698050092445177477407367295,295005647204031172940554370,1897333913277517031710620699130227792618145970278437782932961239991476336076644546,2535528504485291532071268737290,3040806421557675600101364429010537640234076001753063088462,22499486811170776104673043794605856216198454852229708949086607,24307684438803357162702141617826388372849953542218275269239204,311022860820519112743795283741437665964686071817015767298690638273,20771604154251276929176833787716037,93546988728967511588187221147875040384256016441817,3451274719899205760355760820610017853897040315084695100497852115837407,4697631722326802612634311741192557142998028305664740713012742922267085159320365724514729931924423085069558271]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 474684145515832253317431648419493288932609696522397970467044687658146313145565585752699000294344726664979259301233214809259802821861172487209375479767019354823900533376522332593743212245779916003679324507128752714289088667189607079351487898646545720769101056445821820643332904893366075024426238671353956432503721929384169768030015550068710383959949785589643679038174605182619664886736305353956249432980312929033440829650686438969653691679371021761752224773359814261309679912936961205778343600258530214891351650067184130838691193905901822880452118817546786897885229843788682891794293080071165475817102537145970276553530817457327387038742855197485604043525484909434954553430801259982901399642678075211926442861831530359939558526032540640525643502712504955023153409964053245718898071326850631498495604784008970816061206503767025638961812422624812303821591628520182567026682821192849833434772259624364939869590126242487306965571338446768368128735646730967553558636568099161540148993378063684148458090470633247685094343083424178125904502043625453087224514681731589739455583170556493147651025015829885800943607384952576114342568293605105338379473339036032487923630479251022432859228750060551275411635268514438025343522693506956812374922678922439738021367798047631395305754867891659938435611639218281975000951320861954522726812007547564781126029965325418123503111401035605196838964636268852516147312811056534788618921020317523768869016881856113376010029696383321173246091178330009097166900794518490465182661686516089168023400682091875926629477082711359085625539111914796805870639114260726655231115610012932872978236530658192128745427059802968379064816241230588070992623125082073472516713437374443654220187074216022501556898999637319956462324773492749192864058511863552763412114540419010793531349642446619274310948624281731220372744826201751273610943571487124906779922776606483115256539204407935988043655727422469256118681977010628018650373733476422464997699197747565926643472325341151498273467098046754826181966592115894299203751901907850176568691167996268372375633447378425760210821118708969849771749019021360976335351446377205422400489468662820651490693459592322116655701095166555156551426320409983580148105127347928342948170817228958261007194989653396111418317574097311488857030619408617571329172416259753074251883604978795516044169478827831820171353206704059248421465578087048680764942444700209151697880093010932150050038098241420989036037049467735521103002095986615812836921736233042683324984089020770231691809352213131605139614249199291585479746097077639891803243978917306681532459009995250767165325756178398257453043821805603459526231940710163167435201468275200181176808845589548993817917163044463936515992359469788222066717894807242673631837306892993816864518499148486178589403619400634785125633113991421234181683340704752003799950473374950985312107856941076946634315739308211094946468)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2746519386129245129964971166304009701633261253533635306005,223678138060719571755393578,9946829341247988720058309941968798556655477405,1608236341443077970792453607579796324279607338550075877915599344796557565760234223,14136488680552815659555058770981780934382011166944873565288414682068673270,10883972486082852686502793218097122847910486790,2967246635596112934897504991127872246982342086140526977862,2139407028233919880201621889868,294999743326995349807457102,2139311517338515957516159869775,2746519386129245108184240902853824549804751980623888507766,166172404917324255171428442548179723130,24517968823644038295307593336961716017453371777842817988530862354145600412,20771485302336689307704715984135069,1897336631572804681626759608571521105077539353453392762494886167029390167572636583,11419310147574498602906571063192827898444440493,162183340676215143111669282402397381562,231611125804253505249699419016944717702853695799137291614438212460570143777742,127328105970419357331869429105277515186081586203449695206460986268194190535681478832546809,3451284598953940595316910226140528951479282494728215912647805939704831]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 33871972438110468114153339380825968068855831744203174899659280874319309121137387130294541382454416229644316131534747004541076459710383270403585257886124426978948897110909213010134690537873757320190676932298948676553411087056856434989000276190603186059212477921685759111656562989444493669898565647704350032135214941112277558069410223989574316773244888215469317812410901249094897668454061687420690011702437653705544339502849556526919249110789620205078168039329521602919437316571668097608302457550339360614532947906170242943843711464665823572375384703520192815063679613674578310274419904504705665207548869123744148868469595799549276540238322036540379179991702513806372585872144877662851612899701550437559791061230013532046719709935040216901409919029785342591421385813256361792967497496134558842376820658005574780239395517112055080537475068172305694899819917687580098570026367287032156426138964352177119309130881369130141512013121715073430863675729388094007636680778565132286602122565928041704465578405342211306577012802164096969482506875755352822349755213609781344920742708342215402539784795675120748377714214510636943591279587719998404802492907244055750634932920267702163654810981826130391785011941123583171681849737799211451278807569321380394001242252629532279105435693303708744862430146625826572102632945380422122529458592275162457082264940895247179795965411554561063705569343695207163176767463238289848024376564503073814798423825493817619468764185494121981297449044982723747633862765801186883536402685932266947221950015537644112789952350624251379735523679288749555196873729456591174319718304822359227556202736037530083445690590554644951176602895220342896512192247082092411227491952110087567311406251211720145654788819769809860962094320231355344370817950298254253961663843515346047013242381618085848065325383945125023585035242210024509984559100830938449840346381564198845116719561815212077108668540764815493294522528959623338743894751518314880534997297393039175140564155151405372871081792611757015856181456747575320954690905545632610137366082589808168747098374320097349221175146017453246629213070552624479601236272645948317537937066778820868694978010591272926172460224964910937712093905544051181143622030171368448455292294241246783375832853401163116335926796644000819140392715298865260155223551905799717406041386421692521904336776375601182517842780736308842267261742973171018578012376406727844960137829573678065235588983124690109237214184546917607192448702336602471127916862942749099710896500633671665197833580077196668155687848417152354183981656675469267895455522280097847355885917437117774737914145302912716799035164291876229628272438427718377319926896531053772640971440176858707293581098852279054108160490115231282263499410194581603538184042959982242946978925132795439580670359058287561900619867171078649793374369931594401557)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [5983305622381909056052145356386540895484685482636522153068,6277478916811235721906286595939955873026100163727638258800,309521020099766889678791809,33945450215193973843098,40926194241251590930967423868227678625033825674475,2534440699089117402416108775574009994508958414036791056036208489129210,5575850611240753618784298112829738450492482818,309512755958428471849018634,11419005193429330775487575127365211289272902943,6277380129528922562971870219084572397676911423399276438863,3733778283067604815995730519421,295010370146974807775405438,90255621222387493822566627963030747186706728478149,4129922732009881355041239885254,6277475913789497416608720670107906746171939596190247151047,6277389112284253059622602716858322060690836191044654720483,691534197045701800032742642441831580493288,9679214949694722147363090755812320948532143601,6277401084905666074379308641444471672481333212444046779894,11748971768414468374131900398765842126840987203357451989342595189445872925639597420356821853005311]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 59845601194284582214587400241259223099117889281853546134220819903232975679691671417240942362004744931417098214596828731657350272397313711594597719923714542566504039946720126410876172473387658268444052479381332084777696410456557122696372170246572771643906877749740428136938696984999339436160731176429711955103440240589679065846608668745909415545562976378877972404444796708254137292909360753352779158237948917716552445112505858531730036515272838597517481673256976857490675598651473855392806590356489541690710810628820771964573183295780400609827942266647033207608805795168678845593966359805999207212672619188830974995559181337370255917670666793657318861731125081856249845201435382900210941466682027792243958738547189395109997414541740745993361974567944584847109993992516218046056996738225114103185323480717699916087141423980847873799629868419120730263574581033834941542625102640492320176212223667247275504896690524061744587964024504367729211156106777210214328815733651414153451758337174234022052449248020133601243208842661800096945775101929114700086260778306074556927087542430366941676368459369052722801379301728232612810129027597846444628559376788741137254617049968375019602565854240020339481641176238120726764069525913944564653332827154741450769596054763174120765282499731119600498698242993168514530968097939850161808331906095141781685744526714487263527115827596428126224202755763270535750121646738595588311022851387798716172000770413423048157182636546718889818992500692099492249245611245989697683439536567815255349398932899179986161512847857132661834974607330721102284175163864858277348170888384192141851391913951747604458195472675119756879163310335820317008583992667960742631042281969576313414637386345022094355012176112415180673949735247947349287159058414005492640510817624292168689869951986821114294264307357334407354751052394810832154646071852111152399266286560404964258350175150079290074685463889281845591823153975638162965804935704492484502147010881508950221649928522121845934540034543245484381888614462172599959184299141144229230759703290112561171487187538970254080076980396684251381237787467186227941214706527072355203891443523662791127583527472650240617469540607953253868077317968838096688191525971754294002214910122146611629893228088874677719586073586655815839720501956303437115341738843777938932300067971813600425176976581134301830952359901864862365046748797615255601206668812790356766282365124048389363295623913603268739230800884461029340182186821528908500600590491479088131306422702878329805946497032496947462097271767602574949890704260906279651264984229289554809999504271841367080612801940906069868768451727089063356658337659280669651183451220433608522443122214057713685060308806449187632546833038764452533385587144211244976556883354572507180346437227115160630751830195856395366309488440977780339877703620216433761497706008)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [295009041476857592047625816,227296355059295987581740640,152879232176882277075528826136543389282,33983659941625871103583064961616552232995210782365,33983659919845140840132879809788042960085463983895,730410298418681158212733080619571239235108521703532329,696982702843496172789981111226475985135434,85080896402647935396644543494769076046,374179499344403075039401469859905815578465141097359295,5321207676851770280362749723175345600182713463412108158945,17849748632817707316207704303331298,1808408307037467365044244141525454717258373718664743604639699551092241352241047551]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 45518715627509570077542942219929270888157768320710503378575645342234947915812311237921601814440153674032663075480331744009817222871382095231870321221441662032477795516733046832545758265669322502344843998226571210703448554545208583070363575277841165306615098147901604564676449165733101500581619713142350110154881686431137568314315477482098619594996537212318741615566652138366565710536776905261379967931699957437207250527442844880993798066986094915603095402737549874724176859020136151228649901376459627776301915286690881052130360494294281205762467585576445521131360309668655426213613014769792756949320426959431756022691665619250343903325981604402126093067934636553316956457822303681604895187769286771540242313901469779278600230887675895846103131806274636129175339065786222261497815464372752554644212579439101975676693215831605003238018378739145831131773364231789221468866406088390869354642009851074298544269104307528734211802204201306638314945422625891662573039052289940700994187170714242911194387805281749314563706779377444057343245981511034682779868590220871827919278031100663674840204283785296837526169300267437130336482420483578394970678321886701228419980918535690508505639079918687669615623722995564272694397148450060129551570063460376093043633855070254307383891178907707040927697696567712388620738745593683088440151218113097449376546052345526689035006280682747510581937173771233620518445789188407428704268287665457256283363745435544082352362116811160412399241714238211525397196383247388483537505726032743082191377710580909575712424132210141388230184596752970208453488223131434121256772520688237420095515476834309871484204415282738005918295395803007520764157150966956323058655913885842917712374901744090292027278727801247284939909960313553801589182717694099164465127838119422642539702736167699713192916059431628701581100306320566248324182682419153611467176704232532113279947312208187610267386389097552151010286792433436391666801955963040809759175426758102204550685191722125675521711612695694572550192394021130184920436333442207589199785662844856266391365283317822102299029460135337005979703926703277657626792220336856195959449975122138813799070081763915070214670408073986359389013015364630596577521054404948745605855960353879944985759353018127842859926778009456688129731710663062418963354643226721683654474230693130520060764502355836655450048032252168817087895497525771083519913743285267414625648526223956507011331284242922123459180139758408814209888478553198091912792191710043527458756394970618375881393797031033303057288415721871365248883073110558834620589663835913246938402101823644575725476174220584051593702297214315233784645412377478621605878378962972457191124864020201203392005948819637184978589612117060803746537340216459013467952886789314015425190256646228411175429546170495538944)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [525619979151377,20771663611648759716404789316118555,4129890081419255752863257323729,4148395986309221264248552171754074667714472202,100367099473929917360499226163857221922,288967807390610255246846243,47007940237203737163807627892786600366220092591089933970172275,3114402134152620987029952389648301892825204814357711153525,295010369642523277441132920,309521022099574049157310900,46772200659904114925631669738984427052581981383133,143572526677257799496838896751829084643,20771623995146403237001118296861157,5575692679676017760445576867147039978719668710,231610353051455229490344314377300270518170195818955624851252983371560800381425,28272518966308232259636776676759638106390906848395563922886217941773838841,231608474347413747201641052977425174536128314182130550023217048491409768311295]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 69253015032451087319315578769194573568895927853566477340275520880624361445014466819337411324195199003199846837165217096961082367220921429085799320258995277845932359175843350775400211666733500526752877860296631180959167089181396884532462487660095953641954472296381921046430053154120727186304665054801781512646798895353680439651260636236488779943353230238448096452917969842366437993846118214515139009947548415597779190981414047491427666249788870405457792682497032954288454243865255561591480222584490175930422230958097031916050989772123719512726459817461926109567890037295116770591979330348363027750474678463604690932643160786730746014427796286673030983128667073474884743604312929141122282512613101234602551846750931905062022549622685030526087276241038074397768021917501162548308694717845978686369044509644433832235787834631965910179153200631940579529939106639369279037437841904349920847994218449737493697000013957433225096899333959589255253389506457039592721357079819195993213666822933791655420350828287126507837627101831260830893455106466657230776311348770469326743834680295568369298432973902551148339828603049695702417613965124480439051482294432492480428149964066891741294543961951125811267074503757486677441368768573383196918570005865439032493039340365824322161654744570981770853821420017093555686146551011367222034974646134950200793995028421769606518930373143541573819483770730105758380667394345523859632827576267374782763358937020820509305184725361248700721593581783576210234294545649258823438154247982441438623071096949893891862663063937610410947701233795529018462449034922666976357254823912250285108850777388474940027943603912746734368708789708208086077849548174912024471689721052291790298248486871350064759919457435471258390736673674834024000088006814588621432052012827806570887157972557333589766431055754678143039496042016555952564750861310995688657229998825099565528528508741352254531735270517201173935714888491846803101514213532063725908852410251132362250880577596850383570710015040876023555305033426149479487030838696286501304360471129314931422443012839039027876485780562282045581989582684034306215995568133408899314523112160090422398008409791051428434334172842178657473836161675695019243650617705526776161535185120914969869295345777543412175731124901016346847101868234089532105203204488458328257870425008147514634403519969872958927453848197146304078104783122906375797556372718536715898568439563403704389333819399112119503543616087076360987672080411864270915912536947455831674539301846408431281676328770934805064250118587992232214725872849365033943994693122336079719408511016052168937650010080880579641939313937953858568930730078231796271778112313531393714244852878779037044341645464779525332543360523077988548693731175636167196156302344898908582466872373940471027082859947622844704369574750280307907882534427915010057522372938547624722687957621)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [412262447948007033103248002,124239058352607228393562359410718467345039623875375,506380043361975061647298984949602224565161,15255103678543313638742456420062008920461077418,309521021252760979771419563,46041583825397554225571608446937104878745739193297,45676208416051536216062838080028996057627804429274,6277664493903925464133070645226464200834678819153234226147,4610117773268584726437413363291144220684188589823925808127]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 812758025979728021053013455062552299344737182797538063481843440811677968220315786235366254833325948564236461289338236727989425667485362868184909236625279920290640508755240831723446113800040706924635609588113535081862035044556013073471906398594100914241210338754418849317733284198175045002120575045802202374250166989911913101926683907016536355314005299180377131911376112266618932446456550056245021052678140558815816001939616121477658191138735057615147453248699467170024089153530334013826826150607973357015822959802670402842899216395331329858575009085885925723309845109156386401173856107927033286347320438858638641275841684529635737653418542969941537294446800202472276082326744973797580322753237247601596826788284705928854568748720608161684904322227597745990396553364322390807455244304626914628578783228444624191835803462833360335237905370767277167457793699901169742989174625723308043954837816216468978666995503485517647748926301834412402373400099343726480779999427035111111785729387580996140016667303208800182261321384410065621900175688757072023554758733470159840587745002228611070567883712430798075182169221710024352124809235427593930732707125362721939540848576374779862543833219706530005941037007384970457446191146874687597828133252823959706027901538225220024240243997168815206961124876393482716608494299949960393959951643142513888063679048359852173600966400290107097442174718750257295094876666386072803193536677277140653663469358074783616562502186976440634996301286375623061535823792970600416342530985342804436628642847529016452146024924051854254562383409874508410981621112056308442872032599796484263267732418449718463389264593538391246132709560558249531241855155683174344937368617653498772920386624458827307767616148959938755046528760339279486037214261724193494604478777174726192951284786165637793790068432919777396058119988670585175902029897310256310060266767618149743786930508408640470714369276433004559215051945971506030424426751596128259704389455267494443924687041139860193611555018501191584633888911920959541052020009724658813482244130819238630219306930590617600939066523523078030409254618717273010310356272287507229448277088833546512134381460827026041640487995781539996633531101758007372959824128699466814446428932401912220606531148682459962143055051853507342420155703665823930489527492088672108616646909391238654408188633552109718447750533521127539016020892100527893959488112047310236725604376522181637356371445454351523011361900272824836375133951623897707056989823049384532733686291772044515387978142542560755354481371204643984919372023924101701578353033488882261964169387271867048837612466583427979135195257156551513803232173801376021253312773662537332255519082900477830207164728136402914743971502425499866841193708722705168598797830476238724612584892842265410530865157173572)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2198811229291168968606778944516,36012007784290412424207,506382702142554512199736803207970764221520,2436534405707068896059181264023,295012731402225464567688370,19797771156017879625717491373468881,2198845085706867772596064840943,148219307381624932238080345750983699750,67234472603955573070682115307236841086230911905069,2198847497065253061516075756846,5394761486733271752973769865994980398158876620807597583683,1608235436486083458498162147723932165950252198646591427075501595760602132456795503,357099801180097534258579744382936101565970142376482614922424479112,550784799705457545056564771454380150421707067270753765,550784799705457526447048272297818245909456270553378287,2911977038403924910955481981630249421594451749961749047623700192030207]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2618419522197529083931085942197643858770783534511704252804174579648583990337478592092615488281863495054418494098208341695379893129532682000531994270528790151341107679677495993418058865562953481306860196854798937218088721143688974026825865417649406647207694139149306308902268656338603708945079372819076161172733535597197219176728549671044314675767957713279779820641155854629409912736194030880787993831396097407260192164646214252243734357321379173325900622066529708870711434859653221501001682461761885060762705792065119957425774764974550878080873899556308990045344903734608793815732293697447000226305852916947717595346500311000387894233572083453276736213380422003239067043712086358294318620333592750332163326427618090448414446861878869555592195307919965308014655748212172959567985722834407202313734910775297085683136513146289677334427983648141666603256876405098735942200036883034165674897972866487146119277370523511393223311427659230577598143403186096558043583551803136561980425115446529226758742180385599845695872502221246346169095866408264895161994908579099006029885849921751573728520430212266562019870101119828412162976490178701116459719420106646629517972849495459441296291927839760846622376512885524090577213955242795151475724562049654710954756829632369570191623808326363534383152690945310630567262121359544689340768168650570920625923272625385291011444077875327894203088360095780643611421245174901395750862434804581509106063320099865216008759406306086708157229441026620011353124125885544919420085034624207545512372892093756212850470240775885188010702745174963965535363944480950729880839898768143245029429903124961631994795302547557954918193318763102524852427181208017054758911776177883043383088081353166084056690232414654993940738434555731515009161186025545121608824483390366765645399647493875706279965416453126629833059408730315209985612324097629421500085405001158861784289286731822343142645577114671282231713019418719278565502788649210497914670475481077169922378492031067165678845030088225190098329549145003964311910862897568818710937111546168549245107946288937852613386825430513027946400207138045748224679905963357487014975565906948374334959256990637482780687634083004432210977202958219673952367453577476014093295272170992056859022019057193716713367585874529784274832442627059861860535498299637552421804322810365790784760403496293577212026062467240894705084326554811495888964661982920940943325575200872874527807304271469110622190618140591098867063317548751810443843959784953904883360599453209203193445230010504116175772017265543511296119087056258127864446351358431750858390001779831855468981708892805647183431104361563517642994164655477003863559222166073214284567328261519961212282015553721705303626714531822258779945029097006269936833308993699712631496881685506804628414634301876775053609177904017735401988676641310025231394946796790564853176334703230276)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [8207333081535598389910255810067136811188743694,89155926728150916601822378999376903066777893334781,148226447592084869775325148184008683271,294996200885657632695414536,89155926728141612005851884588266576417355930922818,230931693194456982004690860,5397286718087772805026272129117545381858242513,365345402976140336230079258429174883914882697693256506384767905759,5575845148108984859209041053894630153483055089,5620446638506046105492112490439926876495015933,3733767402735228284333158166527]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 110937831636783609302427830028910380563603217170688869611706706740395664919099616108892971110803506085901888840990373854257676109000989755132859532240888091066323916440218564757744825169595901363192100874742801017227393311843118502966806416382656504871361293866751306652742562432569056368727945328792932228080796316474279779936370372702520068023898633674295595219598424247538147006604448334981426453516936872855193926472136032723797690755076889884202553542311924798205697693096670823570796383455052904757236716724679475983727900494664354041176279587475391295008148231688451512149195890709233361788072813466635132229489024586135589767169307554050428947460597056353511710603951093417748749985443102313555375664651162092166229910049685476002965221674878770983750963423995927864530477934818660369386640439173352618877125544595400699294427732850672337737601599363020751184558313043943798115161295852581556817573576015240592216918745430042020146959368654632563441025176388909543330844064525722012593634507153287059175585456213827723521744932498504871005694168076656519372572789777201833336028787250083050373069232285162868779451977384301085089854937994838685500961592861309051903193281583532163215203868597031241423682370273763806175998413964697264982954623222077675925797352205953092294478465912731873156982707469293437857371532704059798797255120453370587860382726050843885600607348986117320447390867783146892261235511087238638480091659972855410121189538474162349185386652465567243377839354677108885319126162560166336984808079018855683902440769022810849072169139966961520184547210528941350971701413410849275242223102826530673067455289060616049322493575896701153940695035307126415062827829935890424143527742490226765793143580795367763214187568551776847384160432949587686768908133366409003470207136313672770307492832789488352855148198500289022958150307339201484896470873620771913754118236925362522908021044510824386331064246887200952540471917205355969521770675336763248403213473087673041160207292842910250323806298868071193147594916660830163198084907144475189235058050355869294253165573279397785566615242017274742651345217941373926786375109172694480881736220825696145424796969963234498398228492431943949414254383089448490571232036472580712223557750317908306000403395279804715736217597108087892526537799385539562216848351627950376808153768900512423197676499971269010180304443746596321455713279378581810024503717501539175512069923470061823464297353188986250715269406333123168665182747564201035847997000836820620140591321017896428279345072827517492824762167655986362237126802484074694074689180932932814929301695455695993648676510892575685506389170539273689888130349897797829480444446071552632301528889092173543950893615458235871229326649175375170411836099042280656992690652025045512838891081535288183258840458453451586237159972102388690780614717185320)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [658848476329073825111485732539776987951243,1214271058674002740981753396306890189205685,89157175569882034316718304999600171375022228238755,20771604043019327310904456864002472,4282249466801548178719179073218825151174013430,89155882126659190312580311012067453962994601030140,1393940147434702525843169816311921201672703]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 30100438022633119386903240062294045978796150719368442869686614400360155135177040775882311342264613289282682670601639931417029101452920928500635343688764331255437950079457855034690273888010184201612162423102766891613159734428468168318413117728131622393549734647010764300929112020619696600246182421481521636884952335357552634573569331456666810113822698266586625606022070775090826157426467468189151558439007759884900570240292200803816429348119534172600726577600930551710103955586315623982476363889488963309543710028000190242639998190457640147606543650749970520347431548217875676136838743680441534435429913307804106539098858832815055881347383937904416074452085962382270079632954658759429407948434182364346154452176570464545505105468810868246870265821764593441596638962963784595029918983383885411383935744953731430759005749373317755165472042758573147893809155731537641713903621332828904388930759624238447317350050879224632567957032899554313140903013018547148248960666154279381168205081032755994754316342508045940423747265318643598048798752776712757374130921126626425328083797416504879645281902340540325351386270657806458380931310210299135868719382989299351210325739549851783409637152660439217579126640623008339706536334138570413718834420697315689786359942453799412814490861990912759849710037848055773043416514934624202131654255266872161355143119612777045242045872315352637448216286581246115872927034192557286890306585013860191348879276128940204458162608771668352257298513544631688580520040423804789295790112026195354458101869085117205016463305665632175077558300865438955411843489817921133081384065175713047053031393957767593154318165200705829927454093547649204061218076560891537006427248940744054869422454832579107256145436280017882819861897829666989947876028860366175879393761694297638024463079097552356571651268196722598088039462575477789281972899320501635708603078268982610664466178869903318822568931335688119445386067936881764167100433363072385451775642094339445920311906041599550836203103759844592050938996288844382863265400572718780351505209166316056281048421570618571881410201921032363609663469980793845873448877496206786170902615335558639676186096106190972527778463266962799841213469765342752771767830190323054187641593164424321673621676249192910268219436408943211615033792628639022678165014771456945393480707138963598658349033050507755661508577817365578145012857415045056683164248125051320865215135099876514746211099596936316750445766062402941016454848092834680526122832208236305433285293295976987292298241415331540284099893833106475608603125510360950662627556880734286291412540611765879523464946588357911556452867770603764153617340058591057624737015153830929704733359688474306923087915726996586060824026679236993072398873362534481140164661464048153526741872773911897168969122273132452352389700495989702505)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [522735529560698439726135889567069703369310,261155133310233358740517603,4148412319862833469294798413753250189681488660,93544311969806840456864275796632289133587451212572,506395994422512361358465841276374544413469,5296681770657066852570236778501791650834423679377239307039,114741616453826454426903715431179524102084602819361,5575714479680087218839071118045374155466601250,2416724943979443842336330511173,696954784917943419850766515666373256737608,24990275915936674039195353844708193,5983152961592508202408701898253696172629721313507392746451,1852895992775807412578469977494566959926764997448668057597370901216379432533095423]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1277734796116772339565918917715289110318814909864282751859469935804905064913472118666927316844608440081530603773244794953682797714905744789361067774251490156352090348342030695796247399793596860646862050454561523029913526672880414558021128052371164685166039611757219171625762477661456642569005096594777802699601076589915145128332265420367932542319422837200203107616317258122709277750372049230187748351638795288892178799988441279177843404963375008477073688459617477272150357403009247156983230524502995402019233649181896700144222826204707555874509849756923475364870450036699437606823809485665050513492922946905895353648111063215520188991788608063308172139012624037378155055192619236715331697036601925099579642256893154954844487491964206679598626387480128657297345727012385900866492257742111099530305303048640402751201114245626337025092112682666998101698275438798980023109241484469127999762445101812674750511645474097185698194995844230545750654615315790869100338590007237150656380399269489260068597290467712410868014510622157090411659379183434863373501163702163708508494693193227519217429347984520955679505133569708490475793018707878919287673036876780877997417896617290823751493367414047966498183375672664176769102547936030633615604160098163313195598640497670738922116656194974633874226803099297676296076079414345410621053626763345720362108272676901361456741535903464903689865482401245975016787705638264083604233714788084108836168945237416285822594046885991802905066209774798869135601397690716746538707221359867222809124255577406604513533524762312435710026528931319886136259477890869904106361852739594131430866591312486749270512203766919338166164552325276495645414929674947366532102182315231772508480862968997597462193409662474682076429186403486051146839897943829247778416858751834282369343422872077987833465821033319689271000331445222036728376159037361049817787376871289448808017978030593928659942220133707536692209380491506969079370299363198824697971008066412685743065435514334411926726645434588263336168624367560041071228916425046315983457373575398633594118331971900672386995158026914962360578105665919860225636827909122773311194020949266512271891934292294062131883910348650727607789911802910869085083826910399760921572884337087837855136668343894750357382377263867431624756749513559907278895467694050675826590342505893187634545642221925945693543502958320698178405610718936860678147772358559669837098450049446523766699474882928397289342126974243418420542885297378242017238639820207459545610150421902093937834958705367768977012827392925851652490699360333127714756435762196447330474417984313676715782230834753466101666743803909383298333669553877075197246513704138236068317352860666761157458488764583772789813422723723219708016260094756863062480272892973193859518070077331008482884523904634245580030616743904735606562697550524481715355611298668949516118368)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [294995610878112840958047298,5040474794911282834761700636755169398739301516,30587111725113554492909085973411017,1709663027287422631483229213035055180018893,249912469606897050685832703600873993439,23964548511852286174893274754455396797622891727322448530040302080921040130,2178967915869959563756218250606,4148265315221299705014673432299112811255690660,5040518369665793692715454110888896775879980458,658562872441031486484307516430459574937213605037766062,1881862310573575060661037987247,5575714479680087218839071118045374155466601904,279811905220483191107787495941193790917,374188268354096389369313671113856611592644388192908798,310711646244760480199013887]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 17013461576623588404671917741819143787620696461299250604418815253750792849164756587435484620848696961889653750268457824602829604690335047236222350450281321465926734123258630957137898351496600002951107429158988733714076452637481294540634282778658934531762518534063662920958155568406068458136345303796116611549358395911669226522005773378178185428297362488016091989995962858711395841653598966007225081611879444216413371935812703267039758709391560004459281409234214956903865793077947126808203146404021009772061561169965691057839741148807412861878184127055229761988025622764344373784505612536299832566597780092392164610869287746363401046306521472649962420337400247130620795470670446514664790556943791740365024880544704247840487242237627229761307882821019071572757728230686659410976847561686035804465157486769868290599536312009236719413840130705683319835845832155885552176120833170369025717210182428281551365923380121294577197525567745360298909052152123237784399952194750545448614593711151999144231578187715469005933752699790558124328266931530431052676360622765841990823478726768213670332303365033090633747193577633501958431816652634910957427223872677587963748884487708317876877000546797433330802850381380081714861635060636912540221736297555169097035609476254164734846150952977912168221953669638361782870419455010836179142943397527018016754517560494538165010190657960589253907134564329174949938446303013667371873337518566021093413506991082681664874066633150572822239740286049522139387537209427344942022106304667341008217149342765653152466630958603706311278095913077540774408520614005731008689935606448276616912591503541786766307032469975783690930519859716597344794320619288619709157315126330460612992741504076372310522553354295357278665571254977986301729120504786976800641247980201485315129551267875251540166446698784076740108158848837053820994412872372622872859471125063866884988576153535480208750441155438446539654994141509843905345081072901064545105515616212625783589085791311458793713958390157123062712807950125721447834789108575457305525316855713451216603785698919474471865805215956451521739881360387046874102851632663436240919124095775878074365533037723339510896567792832836304654198003602298134581700412518359623922643390251754024537776428321330711111227605854734376798390018435033252869502856514719547106756150757584223245041101145004890083414118223341132890352037412786063873123316758396373289240083360245835862686965515069748008469199978125230543460574367334257167098182223157366877317843677286402156778228690246839536861655890296705840365974722612762817700855153716967238450965042253007531848178765353121749466041932464058344149615537599408024854945318212417748582831508758804554730598347917742946672850912113970326129564506908307074296739135173054444281569295987809202683680484619934590220960548422448473568661891756066357724)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [13737890668181839253938872870411922193978619413,309517479982376745077569240,461828406732355221535454938,3923565767502018448967037008434055227916495502848924710694,506380043361975061647299002966200294176599,85080896432358496339493670092348061571,295005056259504555800033156,383169561291051125168614091233398093466266022248576969,3138910081415918532880605319546052345370598052949970778083,222464194294377922935289828,1630468422245345334552264498973993066904350067605474228705881321443775632481318894,13918973232060429915999423398524946103312315835791765760865523204805674263139722145666208411285503]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 69210633582124872340303803072728819105846017888214496653092335912267160950537185442459752289091988951926387815349955735662954483372580871775759927289764934329457201667235643790007504310761270729658694851926610053268421026127565128897653365818697446544806181778134870318868565359519635649598453694754345693518568458847603885441480828742001157126778637482706977226352239735339278904568856054121609772672159634159737632551608840092164974190615082236222618204460101979157068040659666978593020060915367325535578722697236446675070732662853900838087905285831807291015933906043969160839436757871634949321979823872058755211946892234993586818781927553979249061572077650835950517384593465787472968230969575574552969703046244157971168407079296486245039300659814879884887065561674944105130869143320434306657941548378744910942344033848412411545030184567577307584637530215320485792586621028770913620023216902744621691949931181605554758784867986943169404996020547844105247778434952599601053998669537666609671654320033228193643371847927885391265606792339551467885861733625943372378044557112781668243748453243589730373148995120619081782137412860756416081637832496209917254389151126307549499501487486532965495287445373897049721183871685403718606746622355122450074461388464253977646243897645848424876184463450446338564389781628245484778302000122178686004538286747570180775859590338130683567023628065120142788440578577414352092744143387023201092495326619953422113449398262096510675440795711125427598198043377395145919697424634324761188842219293081568814199973696523917486875523116081787203427416035569238774523009891612767010389623694656623722031102605766205770191450190275972280522115953121604920616759932157508276645729206138256309375342173989833003209987913998654297842590073024889859175154033977352436435537200640434676164344160032672438109649257710432616515348817921962594134145721964396617742165982207067559421743584182167075077676061529136168718873775241442153272128799079547671576043354667762813964716241781095785898582716598146647531433039978892365691426079263112009822794681603664417210295439538260683045883769478503009724029314497558634203132867444197894932253948494659958709905893478074544454368446699326804728342098150243772590456061937836792927889671541858480718702440277583598284328375148819978485412998309267074421773117379415909075134865982626534540917504895254533624041676825710370972452207500860100366837365619749342103216567133527296827747112286777974337438309623836830162709398379897365168927221735763990399193058295167193381171801883052759705450392056770242518307063654482629194051497242625078499311303931044935647776004045357439534605013016895913597154193121431508074973149594636576466817241804740428595317804879822094867538595005854692188834201818398610442191154249069050086313295329381427533323157505519834156860571305938812184996247073884929814725437)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [696982703249649478249851419846925911849274,506380043361975061647298966935203446651274,17606716251562299090001936396483000,36011359208764097853881,3138925055961694614426192887608160535952718183916657834463,3138910081415918521994892972653364524916898789231822502388,380164713657078957350678407104575290771381964419758584,461828554846790351815932410,226183370435015009730034000049299830537962558453864328992834636573282220505599]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1125292429714688754382808069843854976590952447586921879537529679854654074351414288808898383916542592405872319904654797840852490645781899026143037925805613959490090555304510972129635536389029622912150078629932124296907758358664172567945928400846670877962668511482662508873387720931047198560585266859226768456624979892248783915403303270996059203703820165987889462081875938537553622869647814962502452382488590075192907373030571082336259103395078362708985767527963738841840112819087762305627762956533554493103248677314001543386677503222445801454383796003914319690818646586424285315417567339578687760399658887942793826505755578573983247519035903932618577054399475785571148678965332316312960104088884983620491097180373630700554063089614916860348492310092809298856958810698589306336940453263940578503445618077885371994795128351188704590234927720087137885348753406279016355080115567096567569889966778846979809248349985532860218368445082590515552526052261817864831123214907581185418987068150006778063648285513813523023642117652505224507606283979135921711147799954406975166012074210534696549026160958819957938615108027782407049839161687914453802340302609860866141458317523601208141667582706601182825094987244916577381458113088276398093633328313999309073991351502032344399963927740772153790874371815225759991214788551089257293107491876399310461091147008277580933777745657763098428967233062327127369885125502555461056251946388056784704408976588787606662356877884696207879479304682761651750884747007304360534988786204130485712933501122425727399828415580526560104777220438522846701850522393096806084539734586111713499773002480635585524274002813225050564985436629767875206362116087624472068170740448960696903886318932605055690386188964597443589638282717575931385591699559400234584398096968210522811560602819406464724913181885046857384967804550472599789024097577030867340811786503444040131898615268925992795430624457049779593817392747396267603492209809588892706487407535197721930917603304341038930478742205054369240664206045941545271554113092345785251376739361280168353389215494933719658035697910432014170466460192497572750590497454370332986897244728781575948934860053996668283425451898108400194933853161173339705489865391289425479108505324354325380242570598467415166843161166191031456788972855177565210947727791520071963482779484032407439611746799661888697027037786356326203406566734363418199232774105690927017036914568616531179317953935797823862757614224406431024879055757614107042388732324585505912570985213457364788919700283461549369615062722601806311523071279624427104304689441349687742677550534741853939205276843170120516307839856024301447706650679550800391647028067333380812597014023989313546011265135123157010987636676758095449011697366012955113987628990441497668090704791555480752040642288677007980313194806168372395096558053521112860067464)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [362049372572458411758490993590468074276105521166546993090814147098,6277664512540925835474202492147528734581869758391861770787,3451286242650447399474423058915826242341707790318376535109470152981118,3089870224108209964189227350100491788451608131019117034320,30923274868849514911027502923838205284919659132100142444228719612594355028,309512755994518851184163669,46773405079833199768582137035708785415655961262971,383158965404169590410110221830540446715109798589365197,383169561291040239456267198545577639767002304100301774,166171350073457306536847184107223808993,27608711027815825117042655358754607676372319677299112597026030596251057151]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 64366161556456483327091459983509441930965692136614865800944924517209531863051076454041436730084526045843627150155886398469966639459595135184917457840020501745724048583061337795434633996133297465631446294061851624300893331252745938575757042287457655994985566279757865852458103770563477193637185846646391672206154162236930513958652458259341143903499279514949847103714502863670132954652190960311848259898507177085146529479728119007519970441361763242661540960491407372821862582188308297943289381776857072497394676183895486191495857111622732614548775711324291171005559800254318934938194820046771441961376134113954743037214473032929596090794553406506466575288887257823332094759226033495904740788857510376409030926611545507695983961800642474799588581332116152793653426846197334046175620270535471682292890374172837669076034263698677393469580288178664306651229932464125813564831156968115667808797754627161524271335820613838000948926703672170242749114159218584178831467009482866472123460499481653821613561376312408867151474790179107308282327445586253661442349207851573581872369220433426153815571126421314279877628097906841416024446696292269179543451076555060369302811830856974404884881243351084323799352492221578387892579120580505943052569018830636929045112517210559010186661866089718681499813384342468105566753593196317736725349210222611580332348048777191751266199556792205404326189526358623310496896628204613260982457744107795574133335214639070212721644148025544641217368719559553502655671524161408551683182775153779141218271785332236286746374202133873451092932068244571596619771253033004129235976424246329223536337013727250900585705339848330570849416065778870983041732035649917036939385775815224190821389214380790141182180711142430972087008737442680193078325028582262912340401154165799431477386285461107381539330839417609497195048385057637530141022725397453701253144326361778339405187492302792339860589394102378477470964040065619877018705864060904015141149555391572523901469131386107653321456208028111322201643864580704926428566510182548144300531269458918465494034988287934283542006826563468493706390459917210934867855893128679832431145474889993602764313515041865172295392732044951486903712716213336729668931405052368372962981041169685985286994865223749006561054958448477805552075624345285010186934274411188990984169448096541847599887944906472318769448658886803316087228346874649049883438944749768348293846410842697980528865017801460864017589865286838306239685586194478022928479824154811673133685680042280309875091334838441870783260064018931700510051541809620954577573481888213128457550114685152122362103301076599664747093697664560802222903355636179058539013112796279562625410000615703797776544058970682894669881728041496621563946384649311456735738013604335216390888090325923601319755512)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [696960101424218933019383688569936004381886,2844590119086394379547682519644435484634116511675005402375,680626547812013886773141707413211130232276,278395239304658434590437253461639837736700902239763925,359219934093946760669813034164393531509541972885503457,43849331369387907568308232039133642280858865499634,8544942326664317503000358853739398653561056889361291627856747953219209125850889424433564210494971,401546502256307952433064200683608219751624369639397060736088342015]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 44033699677268501982462629274601081465893725296829882524457141255121534944118900991093777138066567470839795435945082823747373802864097199857689780400422982558512238606939130009286692032140609581048405616949677647038665228683742923299000161159108075350063717955722229005673638288358000334726066662730022109906747056816102364272206156356458451569940144969250667772169884578141548833614636686536547553112964298149119391094428738302910015560287088942606934269141710287204691829593806404676846600417373145225701822689392898268579635891686091406078729640394802562849371113015177406640321188901544990317593231162713487118585400946837758325000270413368529605749818799489610216394585770920654815682330854233778630694843006131786167144161772525287580565459572465495328956043259019008217436573375572873127141994853412109823127269361752233768834849032867093950188544306355714525456129831643173394081800402946323325389489408006538852131125941242861386409824236429891022620681569041031881793169625416177833515914297650072222189743786127819744921350344325627510600749760980989953222474105846421495154697292167100621916698788560804786281033887173447728891634901779561955089171440315847309712234680062704340267632002010490410359959603378551218033258392456949294639063194329391112468929532583954799423610098195013363758077111572398511156444797529474579139635446152327990067874405327004016818899907776349247574763772122636390204081765144964123360869830770418160888885020957006545016584785722260426878571792003614927349303018362481811438505795964618714099999270297285371208126483304969858634982114080842250082367036898008133946360904639354247457602295589273631516548275287770594373461306489709311235633014315813640645606196853232913246357435683107559438560381231563856641320047531946163491688244851107825682347928787927271054101591796892595787339643329199535861260761639737697071255955095238235952265470823045396231311910954860945014557666551286515720985803985769045616336423249647299762752862835732748124039653182964450423354921490844288090971985491206114793027691307372214815148098717993132000882829485924076779790098909125363168440293704525011921063278995212913642963967161237360306641213993422072534708878285455773706238327311461413263017663498322453386542538867291458102961265887465924073443802909090723102024896651369130521336989167369282438487085938717332774588842348210229371412165083172132077514583621195170485397620052528614510716026640183650090035545154082828485556594371355747009969604453306583801596097909715347728255174556970920373060344804822945575387918580713573659777052688608720944769197871029609997793699137642759596354140871541557920363828566409430856796493232556677518614259980340455740123061883187275369492212460711851118615503770735281226327523935838443156723361434326962144380490334961324)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [7545650651484356249083562924048267]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 396 s55 32256 (Replay.Compact.unpack 396 32256 85677521130971521819677130050026146164766006826183054796085954769620106356514447836982368155773372883838857692647282756136394383190539914985689975023449622867617715476439924794719526864103534055830770822936003327220702725817728241672213196987265441667365012779097832742498276362663534710980575564130824608035825715085538544890464527764208551518256367434820031253700001255685932034269030095262890609566899628965914027197960998292654680663021034140134212051905246824266158057971753765078442075767660874475279299938360009530794616040362944036324332671973508371862316240833927246041111022099065694878899865197300727534754456954980107830638631792664993838672747509492247838985277137236815560849061183490217920148743124673626574311743718692538959212026683471217863598189801239496823409148894809775704119752646440068231472012397813522139805700931220963580684754549503386281277127483310445782327365740112239743014769641162469743903012190422951935215151951515307948445494230005100355632193133997463187244728985179569797489897230082766758440959605574059245711405638431994082013542079936025843784280127212186615234588892201300546842335377664069166033437255876127256994562626418694510978294167821246787294384156464063895337868450578710324965996049835210906841438553268922094373362610745995982263618325653176689789133943892017637720900045104228408827406038306949648848238850188842301893651676454794312533201892380618725164367434882862956953980330738742824570875070447221454764110699309435088953168412437781973763047592349345764401013898616257894752692098239407015177883851463561720015633410640772748004182175467305612550781836795018618311696462000163651648451424576243718955191125308837028808455374107348202583755344813792157412787424082546003443416097376865217127351906968623088022649900452767158246431781698922043578781648780914467091563410303158224577375841611889775206420717359817791639517555413909248066663648819263219864266933010517539791503327627016913454860975018476868243049697688500314615976313851354647267989679553542744179145126648611005170993435550671979246550798280497245306106039846797928783781000823751478311497353680249484337498505131085708)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 9903520315508724989709254656 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32651
  rw [show get s56 32651 = 9903520315508724989709254656 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have bit8 : assign z 46 = true := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (9903520315508724989709254656 : Nat).testBit i → i=19 ∨ i=27 ∨ i=32 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=60 ∨ i=93 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (9903520315508724989709254656 : Nat) < 2^k := lt_of_lt_of_le (show (9903520315508724989709254656 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (9903520315508724989709254656 : Nat).testBit i.val → i.val=19 ∨ i.val=27 ∨ i.val=32 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=60 ∨ i.val=93 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
