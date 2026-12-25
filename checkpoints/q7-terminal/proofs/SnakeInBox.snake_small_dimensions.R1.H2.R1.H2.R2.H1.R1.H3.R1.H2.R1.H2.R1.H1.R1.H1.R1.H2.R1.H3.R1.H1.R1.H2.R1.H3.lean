import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [5100441600,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,50583172648973,59379802542094,332092513292303,340888606314512,393665164447761,340889143185426,393665701318675,464034445496340,464035519238165,2911758290802637288882579902486,46981746711,49129230360,62014132249,49129426970,62014328859,62014591004,278079800105610851337310237,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,406868431835186,420063108370483,406868430917684,543208410681397,420062571368502,402469310664759,420062570451000,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,459650896138305,486040249208898,521224621297731,486039175204932,521223547293765,521227842523206,486039173369927,521223545458760,459651433074761,490438295785546,525622667874379,459651431239756,490437758652493,525622130741326,455251237245007,525626425970768,490437756817489,525622128906322,490441517404243,486042933760084,552014168559701,486042931925078,261713567125591,512434434576472,525629111111769,543221297156186,512434433658971,525628573192284,525630184984669,521231599505502,525629647851615,525629646016608,31947657313,33021399138,31409672291,31408623716,33021464677,31947067494,31946543207,31945494632,33020809321,33020285034,33019236459,26577834092,26576785517,22281818222,66311589999,67385331824,65774129265,65773604978,65772556403,67385397364,66311000181,66310475894,66309427319,67384742008,67384217721,67383169146,60941766779,60940718204,56645750909,302267762492004626020765822,274910391472255,266113224183936,266113223659649,266113222611074,274909317206147,274909316681860,274909315633285,257312835670150,257312834621575,257308539654280,556419732115593,547622564827274,547622564302987,547622563254412,556418657849485,556418657325198,556418656276623,538822176313488,538822175264913,538817880297618,279308438048915,266113761120404,266113760596117,266113759547542,279307900129431,279307899080856,560817778692249,547623101763738,547623101239451,547623100190876,560817241297053,560817240772766,560817239724191,543220759761056,279309511921825,560818852565154,556420268658851,556420268134564,556420267085989,560818315169958,560818314645671,560818313597096,552017925607593,3723878398533908750322635641003,295011697808224143180173492,398064284766394,398065358508224,19797929666750622442888318721102020,468440545136842,30506893365331175986269552153202894,2416735833167861125340178550992,454574999821002989960433874,468433028944088,3723878398533656513547049144537,130083280804198016664320581103066182614669075943657,3763492480381300689685440237802,36011917996005155180782,28883389355891336869634975299932399,345287726633205,111413072118,102286266615,36750057930947762262267,113023029500,102285611261,112484978942,468434102685956,111950074117,102285480198,111412809991,236619865813851644096680911161841193227,32470161148251430588685,308312981921943310526550286,228510151053491476870238481,17282603826867026243898903331508511,295005647095979992025796896,696981373615926283982748220930853237166370,1938453072505124126963317885607733932200230,250568889313218673551303019961871634730,297431763849446150641553730,3723878398533872666546276143427,3723878398533872686337485443396,2416739461273719718727813075269,101210689874,33207976841616005435733,16771336546733791791863159814881778714424381790,2828570663971066210,112486027650,101211738499,3733781915305948501027127824772,91354959443790588062777250682542507287217298018703,28558900489821163078034899139006864,28558900489821163059899554081837457,3763492480381300689685441286546,110875087252,94768959893,696976719776319439693567222224401157886361,27747505070471363116819264557584797,3477194569871593886,350532849834154884256208829357959402818682956226330364426807382525,637615539443058676635619632841604237046262357310411263]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 231044756665183471080470453130371710589368980276925424069931866472028836645430072892641046643729318764203462529352298441741076904344076019690535009403701142108835766715014463391670353948192744368173503959098557459938556537710937197468079077372601958437420912596643651128008934882998713755789232517573715239057791758994539827912973208077257445089424455953013676905643660490118087957724529213846714287418639127449441599122840233252036725591715301736023421140301786408957193840036100064352672173771559564127228819968102680586835493866904812658918191396709289896599362827352406068178467883736721525534625888600795805733952484984741635991395246789883400679487076266616191897006517471018208451295326402588110344257399295794999100029782753687132055087486881111808931641884423920571603779379631792815696959659852821360651030307923608550279761338216576677950928943548905100620744890351198431134100442283703869431421252274899379858924466095855460221329020851360826035013130274702722293354501993689767873944474704311282045489793841285723631804983448477381787925167695004207287418615311231202971697670372335908449661870088805270920018105776678893390830436716131352609598602930536272978650898182574905985796829871519367022430888136984302739257262819698352524014648930496511491762564867810424062964963071599364331789311964390788832164179602275359396098313749563171580285558170931404418292009741498170121856989836950869952361957063146796102485719305919524758200819230240061273343487041508965674498976545813199773481742801218892541391791882187031958674578828878566661293823572866243117463998379959556748789558692514547851390899145284202766062251519113297590278213681202739410391025680570246117553777621854336079321184483948859877282214483972576883603919002675235316167466275342319237340062119898613538552710545267312203076451163544275518983750647821297506798201421611736319728671102359667226888376435607122428395034602202390788602043314617692236913673625455144578939582822098928664779715070525654963472787140784380390884403524677679235457398615241688760828368564786570741651619102995811356356570324465201196989289738667081982780226767040161312363301245280553266817685739555990822101398163759001189191780954731148085558308441161885554475680481206749395722409420306771009009261089973967955094027932678922279167608885481474205709305914313867149134800367439348051608991143247083099973790054602005741290036181980360629346773066551676181634073586379108354497671630287560577291929325744739700425301830084520616398280010625709565074878887515836279155588512744836513194900923502934913744930583271484099937923224303822019330270557519020146541784243805796564669191046666483879113797120297158362103803718706251891713454244498001061624367749783748033098835217884807116026959167322140709479271424489314681531464774743925858424108228167226089431503741883833449383426500312597791254434261454772302060405623862171812594932880546309044432939914364962550229698202298205693452432300461213158478516003229776045908257936607455131945267991082070085198615664261122159331940985130138909738139797549261520713677694114585885395085928681291895357951662815691490532477458397890537277058566514519674839392547673686902507750695616557172596669486565845604721560645195635436244914786210812778333323052939591858206126316581610032573887972580038361617181754304980420470915664892925220653731186680840088792058176741709506667972263409754197910649309174570228669940609902471731036809148643003807222816686316027575546741509272932361150096812922583397689117199733511902000626981834375120932146905927352111810541071795505482935123256731768889803593756074699981726688617353472623766003203544951891248459260702994544459778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32470107067667943395851,30506011840789485334709264214954509,30506972598331164416485742591906322,3909597323735077395,3723985993964926163634930586133,3050483746679072898637832458774,3909592900726428188,111412285981,3773395996563080669823899800094,696981372966780231897218115857675073884703,696982703574168056091517481936670884893219,10705577402895226992347561985749063910454366780,2228558062140731386156382589542,309521907741522755330183802,3763492480381354750475570647675,85080571636512317136627024050283909757,2466237714718169757560147808911,2972668251002507921,257530126738967899341623998,2468265072335000307,28558900489820572764194748761084660,301055737060873274921718518,3098725050708693751,2828570663970149112,2416686261009979831326678323972,2179001770368223919152820294409,5223331519090638650491416203917167622998521001387550675738,20528215269236653302680787537269534,3603145811899355935,295005647204097169408267043,1377623210552005244576230093291337766507348,33207976830610420044631,30506893365324092436534248543589214,39195906914,319167042423459685991584611,24795162540335207420772,29517817253581004346213,29517817271173190390630,29517817271175069602663,30108185121534821667688,30108185147923100734313,3134852824983638891,3711348765417247597,26861305980577678693230,31583672463447323906927,31584104822205959607152,31584104822205691007857,32173968282603196322674,32174472690159777059699,32174472690159508329332,26566410312165588341621,33650104160455031427958,33649960036470056162167,33650104151658132018040,43388579648772437709690,4143711926126646140,4215751927441757054,4215778315720823680,4215778316257694594,116561923380099,402469848454020,411265941476229,398071264023430,411266478347143,411265403556744,27452034198080779260809,33650680691584670012298,31289353326164871091083,33650536567599693697932,33650680691583862576013,3855534333513405327,4143764709665117073,4143782301851161491,4143782303461774229,48701314078768254817175,4215848693592888217,191337842971546,186939257492379,472847183614876,481643276637085,468448598135710,481643813507999,472846644646816,32174977212080062010273,508035851195298,516831944217507,516832481088420,4215875087778288550,2047375332365407694500056957029581749097387,4486062474086585260,30992789678531565876379095108883373,409780054101425289357420254657293197749889718538160708276448269250,3763488852275532137509664199623,2069153403604909313644324564816465576989640,295012731618618168333964233,2416739460830457272853517997003,2535609505025602480425011155918,19554154459806832385871187774608338,2416732202847744546635873948628,19797870205724148533510801257305049,101211411418,111411237851,102284432348,19798018802064361204413032713819103,2149321438326321377866848048099,11151712096894279737106813166867458809428481008,3451292827280318882991762510641706310767210995351629609258298443699199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8795103003579644972497763704335277835297899463257582811534903662262347029443213984748044377707327291147899577708267954091630382454935762931271099631429318665103552146485945764956656899056252045696213180506255509464472605823619717292451726355469928323950709942141363382427962874761750806153451347937508222451377099139007055130005050350833494907794002121001028243184899434016715022281653071586228497861891408208099215879370610501438565617797850750822961121522411966888569809279082545758077364821765283477311802354675741788199947139722253244676321529759862795738574269673160744527417015461940515206428485031737530388943780203872607593069042908491830832521044470099440727089109098225969829221298465498161165945378171027365786741665053220722894294039777990427093591281998109344439644039653490462525678116462020128763589133054163441262014423200369879775320678799677560790045382408736167284837321958513020618782816290554539321660571884304782062452416256134407526234399496268926369444683484511698463575367290814206787936893023483136661922957749735825962311550634675929914622494217770689967374513534434146498104503534494563390442148946027724664464641849527347543811070660827061112499341873178427012745206812745533731449691660890793177972142430588269854026304474507484843100089121411794748577620657557659017762975698812126730037541945936445853774687106298250936665164259556565712727261595044758434185951251963904796951149787582278269216574673530468786834538457173953855879320837391765712721308757100751853317040459980846192486089677671893840034907205652839785711500197869314638742923675888491600987785701362650767032531590534907129624999595211506274162467938492863614310646500277657490790313963906004512996425770448893637864435092713240833382359550406687807124541633750701434058749420916759705074779950965445538984624965008140417530407438485042521408458646345390775167655749411952617648202097692988916263188269489804304248746411350252824679948286774439701452987643844212459291442576383519328701314193445093249655292764404819599380127467242358885233055060634895504806146547452909564924509138997153106682175319362629831838714471379804392047168665690543937576548488537833451293603221912170318231900482141394139929581708237353332559461300698468889458811997234861381697286041773874208747439599044451808730977471867853981748348185038158768271437615686028175060425218269158284625000056076021253249004161789762310619364368184427872826696800267840825931818869338608807701429590476518366354856327027003195870851627098211258122510991453353731470042812966270047565320754430438821430364494830482552846066978672531709903247384987833837384674745341847165817881713269251153139344323222265999216877548382643867985257378891462707386826767000855286339862232586630403507614153426882450393652131153633358693540798030353242407832089512509769787549515697119131981439578255919358272723033364704983136645378043207288738090883441230436643484308849455266494408444476705655119605116207484607438336995488236374516012730642052866888861234138885545570376821123580406472705565454112493359299703647893214826400420080797406403813227792319783585869502935487326509917498204959089793396506539574648693933652649505386838233365766757773120272600682933729571054737196775175112693)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3289475547184520548618425186245064028707031984274345711278277368845333,37635699906033354150935,92082574361,20203696715578226576055978371224628,1137511580746470614783996993217666788812770241674646584,32027385062549857801274,2416692306082340262381890442299,2466271571725911845520245134396,401547308005922915609028420636806013457549824222151916069652632734,301058098604396090381243551,1393966071681323238699775541481266995041446,2466271564641497293737410827432,20771713129250330392972684065051820,4169522296563682141103287571630,2466271564641623431916009690287,2525698738683375951245570020530,301058098604371898172445875,2535609513438380746304740889780,233964330687431858985564340729951556792,1916635794394976446887844935023269713548475,301058541002038669656855836,7847140514837791645316033302692898682260385391293930411300,1938453072505124126963317885607733932496165,3763492480381030438512956445991,459410703171527897864082729,3763492480381300654490598872362,2069121502376488532259658396730630276781355,3356914911586669153858623850942458286212434928613197559087927870985596,30912660341609506204669650474177921,1125515574950397651098009421534073988658370132133549454,126832604193640699767925852246679366090979007930725420402228068400756304727509224897123742,8631972789051608322764595488724853165201670619470664570273,15482495632725364684552175789640362420964400387431218646949440314780672112382685320630,9318494869475087276313826681906664571736508766345911244215,11374692338253528000999674354067571808320525760,10385851615283155049269660640613829,393640733709767,249912470448704741061580530212209956297,1181601951116881242089172329829217628231119,376351237688047841662508045304182542579081237153780260964180276083905159337466,3833406444676127406831995051667244509922430537490023573929782370996253639889703005866636169359722809634507835916258219519]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 408939890367680997497537330165126511679549337240839193012252690481015355844386450251314392992025848544397329378345255358392227935943892251992699103120058732005678543299505920839401487837979481781805981049391918626274264253352914882129377293115527085666404984650264647655383522261353789760163401852827112979170345895782730253348575402430005663855257944940306455723455011240867340972172765509538539138974748713083802537825852146778357791718086602926124660513371648575438301308035384695371948222955275688450626788710309701869891562173724930892639247309593772849712816204009120300811666832204243088125303451818377007791665845088806026915945719872828425928759527137116963277165604444703063839066307595798855746052693681235391360928119334270056132439762828062782519423018664087276058661661843774878863546847361024542938132490364194123755619720817679469278402596114174562524442279898590201425637214355400362005191084235345774787811568611096542019637316436949917261352310135884565094308741454322514019028096116355989282635052028989746272361729414751320641258412952620854303648759011529625272695250775581115806721212294273678353113080443750530316547215178273703831772111688171119128986326257361812228917079629292117854262096726154886838248979742809051308308511547721662964641649974163262324966611774571555673900737209945215937598282626756549614115351358446630449878405469304583701288480833099280886971230865153507743532637309829421164417628341884631964143880646269654523912799304399252364797883289126736843001394539216571279149038019448567353160104521021202447860778174491256188950601440323900843173361355048244191682472346181492033045946602389161140427120303204015484850089558986158181859693287273097639481173282464271208575577957793654587748530071592472953977943215764708275707940729579327825525534593867636368951492912079620308161720723209521503452802151096749853583872465053791479629934874018420377293483235752636814934540177501392098781803144775986410634218307395018210336779557189579921127863836351128756399336499650636312059982744440583661127224358826375102458057769318679270536121324322742369979266930428195119073192775814232407497320577821517962547233340531440271756932676207059757228640017684764466628208882975244794436544510261183324405679739491385542037733074927890280413055947917832988393893638368051961657321892938819573315832312794713065931032945551674028745095251183231627018099850330486680370456040435005395182573762602194294508672616249860216238557374020352827834603211605015557722185483516273548090322665248618383865800487733633077034069672865173772167526351799678848130900468987476264896523784390059186101239041791750358801850860159503522030284434262953494218657662307643179400396285374440309498242312908667131220090659034036995422210940785865077360197208310557891082944319488767133741511292641187867144453366419480830054966017198267000730293743089381676541)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416744296976998177242364417647,30506893365320402961618717065877121,19554352559233979247999911381571203,547623098324615,4060598090105047969224826230408,3981650504696469226,275160580959274943604685319674409391852,295005647258146966304593773,251482546378110312668206958,28558900526089675608296515823441775,272039746142385536235870066,113023686515,3496097431305398786334775842676,468448596137845,2416716486811801317281138251640,2416686261453242209024809801593,2386998669362771676685198956411,36750256177291491481468,3793203032468739777818262509439,85080165988320243955554520523034367872,696982703574227489305465317472948042209160,2109658994280714175353414522765,1388496958548881500465190639003944322733969,5983500205251256596992917369325406441630578376510123120593,77833704934866114232696258289941956480918420625382,2069121502376488532262019579972065099388904,3050424501049698372590720620521,3723878398533872666537954482154,2047343430893508856516154993875841633621995,89527725405516079049145631983884544194447355254782,3050428136091370625695795517439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 519195158701192583625118266096636479144760260298213234544018343810049365030974224328309396955253637932953027917155172920104425989226050976153059582378603571994458793420717565616268922959186999980968906206128897774871124206814150173095210100168824630060051350845039293147783574352929042006890299907618406177323416443659581875707361981268523819874242868193933639671949520828969938454003230741488271177593742739502283535124730019875232238880030124506645576550005020164739637853235111351293376827199852753647598261137804336630889168949207874820619242042305127966312217889104991932577584838575749040804197215914369751995399897651433777975704321027495039527725088686951180802384737569122158588484651965092798333666066700412559374684860772216049369995943488660495106265348776703406492591252540139246406202150100547799716942512070788724501522452681938790249737066332352818111947713858571015319458240762867984891086599862925644353659173872844431216321403820669004239898886984225710001820579151954412198691154007319156701195192899018502777571471954916294512887080134686401661253357167457554881886775232429779371684336821765564457654218989415665373550236606022317647373816237402893550043664120914108146795002311250047174869695382395955668348543804942384184347036886052130111353114893256467792403331495956620524673825193280862106822835547673343218059143602965709903429008125817185240022145206084416393052734939706449954903421645864918300137246988951703242370111094100135854292278806425482729964035283621579483748847391005084555911827900598014816725428119180373810450444442319701209772582247787859704582422515764552647809574211184675996012440741636532140855806652222017955399788882608615335850710008355052400216968537202072301852158668130770099012588781983306999742196653105996181869034002365952439581096028809637064909270336288472738853529031091697439205293441887802197143943653210727834691695412900762525426977925500890606342489729122853486579043790731645099565961960730507912454937464789666520780156232802456658059159334202708211923133249011408832849802375678269406556054457086867499588971264926133459577422984827676286499885444633221022924573662885239464170823883683058650099123043674213521103421302543658606504061461977290018517569236645855750828014651994824427617512326596353819950189194996649206454924162529386911781330677413725958077848906257179153287033380745767174321367751440599323679734772289712764646008321848392558644997776887194087518470891895268633392737204265788099146250507890554724371011181408652748189556344954186474507503790829487920303280080490452105207973055791668581067631458228766000256553146156559223469940456912143817954476727342150029604273233231119545676229931036610500607639831458757462773241492188029374530875329694431069606189362302506167709328136231039231731077921016520405704477608765542083103558883375693368033595966429987250834789044103896019034454818100104732933696799364)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3405101791461775380,309522645683396082896181270,297427631472515647007332386,4233764126655846537,4630230433353635978,637613710826493961930575330599388783020843505340225823,297428516934245611226208544,295010370129103360006691130,3733781915305984529824146790715,362053791946310293114184144398760370569017769283443162276369635669,20771713134087215127826616226355542,309521907705489559727774039,110339332440,20690533973234595540424794495195481,4110115682525797128192438311258,2535609509748563508814213519707,114634299740,309522350427347328759077213,115168024926,101209381215,114632464736,309517775202462680950511969,2535609512109710710468713060707,37783526058004213340517,114095855974,85080409416844732296273599627350251882,5395021909155120860730620331228499927002355190570007763313,396609387282256687631588520501671459129332451584758475213037476316,112486947293,3733781919438559667069225146847,579266018482581056417855564720954935996914167554336361438958361071,318456407884629354501668545632862794126446934635439174739501094420416272800249,15700775518730202831337289706166248827486444028,3525797111177821447951516572157,696981374102783355932857712861949483686399]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5776353800653708155211599044959869476319732924750892638180491608350495470199116186984205733225009336623907050741316253757240352362280554182402200259436675167284748839423784237857580538978662074449623712084726154360270887765099528114049365358611420086208237366183142893689155365625772262214391010154681294207191798036054765981503957737698775639521673543278576496715817031385877471476005052709849352222222068637893490636967925339702646529170732980495781079562728729225012713347006076928114182100737693762787976579555342814785581410358588074059130745239795187177539724738464540232963746307308994097598626996150441898816315160509568216914863725320317174819585283435732914318610341803637095811093715957562294437327218591497860722636233315051427942555013457632570309377193252715448740761770226523286280651653040830767262215239072852191245916346111854121549919429263325939498515400210000395202777827824082842096478072988099755322556431826869170564436074200133833561116971254854142564866408026826746029303078250954299777910838595886091591674063334335612817078832788927373241236453399754357363031702778596010243381287918020483773948061726763187127616642882398723844557154967702430302672447881956661330246977694929068932650409112056096039521293386416308289208136316758271831870945713437859867833542472803973618552425585312038692535967940928865678317341475085708542377950718357051092204995265645799620575515945094506911835145502337236920722527255714065297372595266438512034915160503954124079841065704471837595710952690829683315352149252985246985995853561946880480809520957177266288895247564544492149572105324409229704573731379788843127501187709895347142815240749463344656015394295215449969113288041269348916040491802683338121815454565864717499294754121283861239815218115855444692988753686807094377647080444782026517275109726503313634065086532483562989030243997809796910525270762815977829895352792834723530205073458959009043008073727811304478570508003075393875873096461748101090490264553910773727107023578193864931865812734680688838204249141281316177643368795701395884345127560424500272823253732421532711630309408515828428133098370494743382041360132398930043208211603645266035901475759612583570118760075011733115189700404394447287835088905111640052240602701090806439584588911621712097125691341202417325591560101579650054297615983419390215520869194200917068227555643770595282728079721597424681389626970500916978165602304197954003328252884078864634303263785389464400116357402257428217816927974790492780786661736545177975953782932652565481065158786517973802630130458700201318528065995684921929472844505906389205405655741480466406109563746420949974984296170259127239420938774169541154979278650209403939836438299947836160286607265562971293447315979347720728611831464347193370687870856183497089289915894191361582214069959703695315697144272739137822548325082596817339156045)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5909940410886059517139024932351003812698251535623698094690,169494257635361510844028435956245076579,170161711675713076072135289223885757058,2069153403604909313643881680776333404281475,20771415992205140432098727211342481,421299991484900353821765172670986940789809236855645114690330794721,26612432974071876165585884099517160,101211871983,3535711512562530955135843834608,2416692303573204730794384956146,5909940418193567703793539523369427976279666633903360809831,20771693319789193640304440762833770,5909940405039562193530027334511703649025303344706386238329,5395021914635752000721506274492318049688416514279754799998,2535592584787088904005767175039,261155133526665655663467392,95841590196,237277583079404843588110059891242179514,113021459387,102284041148,696981373615926288814909220071280999537602,309522350427347328489659331,3783299521305122741461758974916,6106183663081800767614864005966138997897759489618269019132,2047375331797450693488095628601432407677950,295010370147117757171964927]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14782612303579700802721901454895676865755442513006681773177499088124307826615693582356696064918076316334479356153625162128590142535881202242675087964904400280013925940070211746756261281669083261738566672154116794734661941859298058685209586399586503928736671101684397637694984302160072356359770924134966366110017672895588253428460492476878790954066271200943828721738241717158294652208327674481563333688174067497469694438554698109835326868367930186360020170471629771254405531931228644387528141457486648389279178165667731035408980452998417532933550081795427880913176854433319423213176110966039405941893637244324851739232605387178302163274060368550885771139623307758670228039739618611951641010030496238869405889814069120737241854198017879806225908479270391297693151626091510895291115705632277688618255300509033642800385156627243662009641147874920772441507134067857968888380496091153365023194374184086135286251926651847578250221871116029720919191421551408497262151179090724669297562336033198602886650799368820459958030303441176305899273739677251666693416296708437066160287913247753532938955232946631650321961306010238436730837644326543161822814816122585983098707136088463985240592240448728697505827451771707532389429042243276532177800930201974048308097927552243360668431069097090683622858045267128213031495379127272294138039492688440966064075671555121282138977916777456336696253287075105088580214004195099811325628387427434359709147167690954818379269772987156904460300177050778599363970536996866269119922999381099827228839958684619257899516111021271027617154978149761643746338017232349951430468634099533330138743934385179504009004925508242844115445466195595794078582858164411703478487655161955950090150685863501213401268846712460819280239309323114975442832009074926815602964277622030224102868759967234618489518965800209423315901553255915791490632261469066226204541291391396014522289075651036225217420467469064001597030473389490957182823503104780413776254558378497042496051710526830291888793313331476225594631738766832980076472637225818917014831000902385857784214038559904002850432556244732734279193606023467694401106646818051052930625695124807615901902020011761904718354812082997587292598470018630422801889009230890308015462678188824754503447094405950731666696220431955741484232611592660947016856776277468281203044572341388215921809189557929740326702608245360118086936443522218915807754921034258773272679709703740098103972767382567183994791421964768889558592440500245668667237376061466014305311182961826902658480368682055723621427146641884051563311274213366714139763186941267350400764282158934032267448248542230979926386583253632624899827985078988509768167357619927124933432609949006611126864038363181328278201866339702185051480503579717039716817193349522478781744124846074445889267815359363188949099544310668233557537659648162667732954268056)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2416724951801295813707712207873,111949290498,721428272099555915209449799307210360702826838797950042,275167477691614204853775309866681637987,3477194569871596911,167502200840368185860295686196086316424,2900663432448318858,167502200840368185860079440819627007374,658572009681228442503345722021748460593464491989638642,33589779991652124615939368074223099,2430935529451207314821165053992432952221126723991790685262102928372923538284781055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 345145797894311083759778949412421165612931481281030454136742799247534373869960670213371783740017877200435574995072271458165088524104217888712584378626302340001684276798063524187802268942334030849371379318567284524031964930846435852916514325600290813698488726539105390342282001109353102761567517485339218615303172597478452250679714951623299754807529282821653405544716026989820357894974462446834355520816630460421597640627118563308485054769784514268564773926042955974038754398051319776092967326497126715972552865680003144689585711067667009475314680078300565265587674489467296444630349312622493504933768936248820618304812251549719247705494188823359349308841488410031803458715536389666839731256386192009636842629747336188932130830222626551426649938471064865360860482513677875485846968215416077725832605987931255934650098656075629535484842368431943828464966411426102924275523763545971629635570438516814613230132544900305381268749192661067606414933369057976365218191164221028887707006914121409862909700677389591152311635314143796321841842523532522528668603334537225894963305111635598913831508961800015177944893417102195523341402287454505541834759996564735859608651127163778106000192545718248341398589158166981459414437298014743871209231943436427575709601437704410880759150062640069117628701908976580644267681567595989084324125349284599713893326610225483464987275471751867976323142036665677267639327242876389288958087460919440273719408913374004514743157987190929998841977519330676969706769963320730449244973914237414309801103901769833726520391444095604532998060954794515551039874207557090547338942280101161992668861849433423099087421727704371191426136328596013149699438665941361657641453092676443455547990135002663992438687987550090678369108916924737665191408209594458603703830765957525780903225213096372038793187766603960459363500386623617272638228376823770757687241327412071604187606069990763949450221360831872881759319604874749854361737896099146505240280190215819270520878969016586924234858433312591542112032880646418568055993833454838393529445986937335941291199487523341368035940961715302595675722501557715256729487056314874572812016448655022191088548942077757002176720258511191220113377940114164194777758300096929478394924957955234706036880164163802412165172127012024795972621176972424601239022176073514184644757106764629350152511108904002333183386205853337309883330683483826592626933926572764208888719920378284122055631245122251382474062387545966674975970829644660736216886196023091563967569645652029213586253464160559706816990805172527245095691364962765334312808308577566953512738976878989649408152471480314712838915126050709942824638123009016183049290815148877550547323080897909869559609926651097824358859786934150150445300453302544406922878444957538535989018014260420)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [77831965416823677493483793099983257287525426372125,2466273990020326953752115191327,302259202013680962824379936,308312096280054001072414243,1911588588438081488895001271845,26947491522321658899104927133483089431239713343292358926843583374853512747,9500972305029107014597327841654015326893481516,2139403405146746744934171713070,301051014243997462827769391,3783375683779422487672324595251,3621230590160051764,36750112053307322605110,295011697808224134318661175,2179001774795568617424694124088,308312834257920928134241850,30506001942105612290022095569296955,301051014243997454774672956,110876401213,92084543039,113022508608,91545837121,3909566521305734723,3909566521306521156,94768897605,3333000191993847368,4558164037853519433,115169992268,91546623565,111948766799,101211348560,309521021829358088429117009,279293744178296237845061210,111947718238,543216461880927,268413411711560621195206241,413470488450011326327758437,538817878433383,309522645665377284733541992,538809288498793,3367343204000553657863777164907,4053725690921361004,525612734586478,4053699314453061232,2139419128709628192471013138035,3733769825604958437173826887284,2828601454055202422,393664624467575,3367337155829644656380692012664,372358007887384040822152826,411048357058066173695499900,2047372673909416101696358834950747172675199,3477168178373074560,3477168178370846337,4630195248981483138,94767062660,115170385542,3981650504697388679,3723869932510838033847187840649,4053699299419365002,305885389230775280165592716,3733781915305984538622387297933,309521760131528172884663950,2386991418316611182935186611859,547622561390233,305894982708713084797329053,85078462236202976420017857306657693342,30505942512520507606339600282033823,4053730104537194150,2525703575124884535462131932840,36601799413621196594858,295009779743183624014012075,102285090476,696981374102595169701268721568162486296240,309521021829358072054554291,3377206820907361338047855206070,37340551996459176795832,4269795122701573818,308309292032646041167404732,393664624664253,253896560878414829542284991,20771713123204816301605542233120449,85075865770822368599975559560033869506,516230216621349077870452419,696978714916476474264982386933970236350150,4110115690790947402684741459656,327668424646346,111409929931,91545706188,309522350427347328490184397,305885979526554850129714894,58492928645972421558100986090490568400,2535602258555117275268959968977,3763488851832684163550658043603,30505982130228542017157719531495126,3783299521305176830838654836439,2535602259293131199588933607128,2228519375481486008107172142815,301054408372735064688074465,309522350427347330101255906,658851136975565636971691910924628455464687,2466271568036058535243105214195,3525793482629349026009961340660,116242685685,301054408678979835053252343,113020542712,19797543371422103634332423969349385,20528274693979708235415436524560142,301058836167914263832043279,301051014117890070554484496,20284875799048671740443613452082975,308313424553731295431008033,2535602259293131225977212673826,2466273990020489103136084238115,308313423688925805147922214,3733733552221550857218802982695,696978715159736631650144885105955707690792,295010370147111160102133556,2188929472002876404135522213687,658849143133859179823835915022408790712123,3098725050708696892,28558900526089675608296515823443773,28558890615315806407566541582212926,4323598591941189439,18256347678913287934654244387069762,1125508632103991030462686182256869025419969172814438215,37783417958417406107465,4159633288820155353187686031178,301056917436033109177442123,301054408534926234663264078,25962752096817538851017276966018895,4630248034129551184,3855518929074495315,4125695326173929301,3367302095947641991225313730390,15659842680596105442085650321678175,3723878398533872664338930376544,3723982367187467326339911819105,22717170371062338806881139238248290,3260977809439727459,658865094681134689895133317838673648688998,455778612383807453159628647,309521760131561166825889641,2505891698054629703074910248814,115708174191,2060181287704392399250813886322,3763492480381354750471275683699,2535573240645719407059767664500,305894982168248144163708789,696981374102783336584288512231770889920375,128620753196453763107427412763645526889897198067577,76513320826,538817876074363,25070296340731645169339422460747650,4630261234711535491,3405119383649787780,696978712888096815043700384670390925533061,85080409377229438570808282338099339143,3387150241382492785279350120328,4486062470865821577,551988664082315,3387186512698874105117072891790,305886717450398385488666512,170161874024146978508079233787874287513,3405132584231772058,34399838300349620723728113476444062,4630248025539616672,301054408372735060392058785,3367340786149004507199608332194,2047364698541441415170712255066095569477539,205376111140952779020607747143664017321,2466237714718043650172706365355,35274390528624593084332,85080409565408419409273415886410096560,3723878398533872664343494795185,137391190420599654524171460926016194129685206802358,3723869935315049426208776003512,85080409565408419114035370538346454969,111411503034,3773395996563116707419159273403,276875892503038181134442428,16815404409903687393688016553646282997443993539,19960169131705718057456368527974343,298640689741153570307317704,272040188053505202720513997,464033369694158,32470161110855148249039,3367343204000643734258934489041,2466237714718043645774659854290,3525793482629348993020049104851,3783299521305050677263940034516,461828554846755164491030485,305894982708768070848749526,464033369759704,227301668694507496554766297,301058098532389076026007515,3773395991840173693419876523996,305890112173789270858407901,253902021276796855387791326,1851340786573205404646491160347910930571232,25962742186043669650287302724788193,2228553227175755047148752347107,308309292032635029942902756,2505885651211994240328923127786,261159413819881673613484012,2047288275071379202564536148503400390860785,2828601454055202802,276872497293144161027923960,18600569266238751383785346266028375651247595519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1449833891068429716444143457507847367900094158452448279199433088117499047730187610984303813676036623550428217863818887321299099033081414131543398857830353040955247809936423321809516293838501666531529576269840542068902100358199881027326676169833946417915032875613694101169034607910933645512856884218729705675262428255698079984009460665562591894361381097659657982067285298106742497677596165831112361667139100337485946850401358154667373664816335679975786966998669554373639440625022391080592227728693106502107914554282149630352339349582134555352628483853332660093137989935410288295924059051929785991701984258399728109194051990115351638319536782456117609351698190957373634959357488264676522156448898863655153623376695340892602640625296773338924414182930403282064400211880334562303649960104981695205177870363733912186901292177680362525366542884326763143193114724472725187419823967874604490922827703331560568337383660381308104827463630345205727991180860651477888835903237659409165841869290103032805247770413994960396347438434720818206966825993522564531514235063391909962483622086427553487164308892692608712864364874323900204473535167937912881499694294400226428307169529257513165555326315629626442868988906671114233955738247465349916727385700661563692911401537106362868777590988721881310192066791074442865817099919455797401826952571206947179457535437510874914344813593446257765413380730012738920949385762150553865503663268090885132004590365962965096092085263189131823344632755749300925409958427366575797330388086153560652700440921442612787472985036813821793391242997594585039365187409570810689948459944762301869501212392851536598415469924336065816680248402103737230312184843559100457277167673309825737111855235753708920597388157944170085359006257045383244003171128567385017658195292099654374798144498145449292669075312975247313447829819119349961019990669884592072063400293180262886854796830822510010131351954087264017415317271386171288276789151177688084057549514512119176008265086838258626726798415411988889446369142001361831925608275578357294245918103519189732250595095914635968468191425376447130647477981153645695440330030384151470381133558054743737439868140907647552718120549815556345905014185408199921530397630803908974603742067390695142066471557358215144326219517312734106350215135443364645472050509219397506889492001429581201293433518661127113567735615949102458214318538449706201710837565626057790367079284430962640399942298051357366937133089573368436906286589139938743695667802468462929267459802165668016287448183774981586054373043963782527668137392442447334613338128770294016603082864947151598402219674194162849980251273891855275473977990950290760160914462957786275468330754397206043893115149808881256198741752415404703760531122122348645062109214828138366615149321118468015040054303250265949048898813968678126272785437286093410540884697278466404870901353562093762230308914486667877788866029870577372090540371279503677916767036906402788317417092060822499202226643683177870237670115917903390715240508556749828972405657479663809712807775375180176445511753477224848703455982352995559685250827523100277660569910070739002760236220756682608829727892850282651172121120751531151836644270396467880451391294299207041277565779084617204821704896067074239175689898836782884801178458895579480626543822075033565112512621755323914672362959810972008248137947350175664225897604530690967175820828899433851295582320980106511418585966948731537733782606590628482958088077177827525168189422481145316747856271108923009023952247435991729305807499863337532722113409979434209844853831678518719502074394922488219353827140959061196392782762789004932664)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [213350911158652800849216742856032133121,92083494915,631625224633317973171051116414000811089925,4630248007016652806,3377240671420984715371491237896,4485992089236021257,2466271568036058467073384292363,301058098586432271553437709,30992789678532008598214867998973967,301050276302176912354680849,80427705743796209186721612236208447506,4120019211105230444888230469665,45677323447882897803023700617724614946240108109860,4630230441943572517,15745023091536398202709564798879574753651925037,2525669720921750189614031708206,3981527350535790640,696962762638974782829834699979537490386995,102823141428,168167706273830821572112055185643937850,85080734143377154207030551772196118589,295012731600610368238526527,277818063068330149456789276096889233474,3733767402735228284338795323460,4238846938763663436497638006853,276875892503018377040207943,2069121502376488532259658396730630276259912,189425375231147869802389764286326644814,2900654636356608080,23762162853617411596370,3723878398533908695342758240339,308313424697861878548537428,2535607095586705494855033200726,4594091676042862679,309521317409670403855229016,275160580959274943605189786606227824731,78562805465716443806727869477873541275274242334820,27586206572935639493346091229552746,85080734133502650473727616095751118957,27666474501114692461457323891499125,3169357424292756897252252852342,3369037809536082039,680645160006108070821134200514281959727226,9817686608908242480069699531579519,295011108088938316237152385,309518217924320462598316163,170161711527160271948743985524848074886,3909592909584801927,37340479921228655141002,4125765703511384203,85080409446555291025315261403993481357,24989127030200700483504968248893583,32470161148255189770385,37783490024808610930835,4053593749522489492,2535607091159018465829089353880,4486128434318418074,57368042929064093573916056778149371665431847870621,30830500685096632955806388292821150,295011108088938300935807140,4594096082679308453,151276125046607164623953087647121260655846116401331,33798488866542830002361,16771385549389606205713556529441638531110543548,500530266653338143456895166,137392037848919196018428872005521506458925913645249,696981374021683408729886701797839614025930,10884026937243248534600095947478644943449497804,5068846839168498883197045614524391643960786214813470535448036954906884,10884026937243248534613395312752691284942168326,19960208737324494452344765805175049,9318321265368873911149021615724841558600435135439221629203,30992789678531565876357098164429076,2387020436816935488611519832342,48213658949332362991185637406048792887774232632056551374954787,5885456414713423216696800889670157359363832566071601766707,257530865419563517665386816,291385068013400438760284481,137386863580520859698360655193359660743264448586050,10304702164991478401066422056657221,1039985999959138825356941495696395294744908,2535609509748473419240485953870,3367337155829698741366789120335,2535609509748473419229479870801,37635573774458804379987,51227354433116865714667608605620948763700715836693109659967856,162184477164676966329528653120705012088,763347065763900121180263931021168461154701729668309412,20203587728492718965585551045697958,281708053610262798514528680,1393966072005891313583303992896390014181803,37635663831053085712812,20771713134087215055784415351218607,27748544965491805048157392490766769,302259497341747723753038258,28272990846017086607951432746499784876667974651336564948016183679189131726,51227354412164778197306616890058614565063731576418360826929663]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21502654514289732281149655966246175976119408231892033112089437267510770784820577179662054423958505517707362366429229965973045577078857630121404311368220139777997998456769121490480431561481266152389118768749592396125122729972583368150627115025794526016706011558459026504055325129119542075619136947925530721092179786379042354937407327995794513838433657455149464887653300612058237682467206276760780029201476484049668222389660266967629781092464087972210836806271942468466533401572023469729867676613481544179113440472952211550112929189987247442523192594775101864227275400375327058036779641368550392144262634783805430194865880762490148981895244851401982964229023575302105113179140724623092943971149360003003564661329569007179009721565075748433588606728530918446003507445152433148351361318261412416918800009986424029911062744591808922463365580237270880330866269415878014640335784675639430262781658803603845293781369627896109921959560370719138788216244177851513348228845213878564128815880539091269783587615730006753401269213564590446887955628353713688935035252691581210792339193831721453843462009054966390872555950846118277212586527129450855676232631790274975283553291571178606393085453681403619007090667418420649241824469685001790258784159111095382348467524704538572557786358369952177592772810893974214908091715415312702241136428701478174593790392195096451529638210699730291253137569245450856373268382540963624488852134006514293965884533600539196293236688139166417091221775267605492141902410414673278561753479523907334085780220260990637392232958607671690135989753378763817272102131534501345219973103862906688997065850603867948485505673374070589190464643736105238694133460237496921161935670325265573556327566211994078509453572503960751611027745978242147916971511587220642904312717652404274688539681706631811548925944818436279884577761111136766159553293432645183789790509665192944587741091950482453488142593906918167800902361947717505367376839416188884542904158755525389616361964134084033813785021693811055265121202297845886071291915362392722955997378410540239391144234920379911455826584042794309395110033602046188799981719569905238203514447942411508800744425331819484849395484111251706675187251351646051863457182660342932050441671289982632433502597938854366161575181541891573151375525222727894667193361977877577493846018537079920200805785937512735363642491589316583946816439990361224112645524364009374465694859772844181192534516395208273122429529131804722740800778305580651909608374429541062895237790074357813640997187227755618325075802422394503345615908886500047990383512744881455461015800334302187436043640784298078220512673987657780843027802009832779949300797210211792917627323038626889234440180341109583509841950511230914950086895392434234770540386285415282374946577736785077483266506363774922788373790992827956612177458245867061415282769339543038311043906972122054376191944520096372316625134307301240129815802473212856568510525628442191130502058740900428872868741435667580749918572651580575385108927177028821552429868776673347435324246387166441339881828657891450933924693428130022109)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [37340551996411657495057,301058541002001273374515783,35274444571820121530964,37340191303813672116824,58490900147502390790198005455852806747,3367453216250228667713392878172,3723869934872273547238477406929,6253339161641029494325319747725335576207810988537643672366,3477198972749947695,102822355777,15165884363526664913933218418854405305583412043,3367308141019678125708655862604,114096776083,5174360963117194696409208404110017364249682837,2436534410725430145578361463704,2535602259293131199588660945849,28558890615315806407443396011271113,416360263961302281967763655680169757893005662466794209042728625131,1677079670756219645431458629755478557205486,50825227534324406443157845762669601696715026117951031257474041,1393962083753946909462706743786357786452991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 83085416416357839567694981368681361154939815156060028236658881900213189343450358816746149038705737679324925819775225825588425578472688329916273542986903838162703531902936933219795361109544352281688268304702074655940257073508981399864454707585227369132148543647578924581867159493607822396855306823900843943366066948208346899367920677962189231955526984000455072250779016333728146011512633464006303809582284358892413595858218705040827031774097733107344149136245698867823180883381453329781108159010974309920993372696137139252462587511653606475152941245436383733804469292451190112477488695261040099900006264786062454644196750114885288771893187486802029498905204271788611442354153142512883330231384209708378880835712219574475080819402708743493988588974998834580386453213601224370011041381594925947950081927242802599047931053417853525344532608004394925963574745833543677204995446239937047846440020545725414592885550855087610912586139920559134117289747559716837426584501067660573367389200520676608227873608496507660101632569250286110623188653485917529255366192677316075960222241880590026921245658520207006901572948847206878910019096876069666919158945861102865259284432590319963330401403095598188347675100068498189412239140399734479840073342913500444731133240436259714856676502557994819080026754067588988047398446179872480233527476073591490105888094479687637976538240825940366821059978822562097443778085431263358101130937249039082698522931692957839515530262533049654210787364560822159870119141915409215266163104933516439064768020326041198123218086982131088212595561849528419805769690649796179058537388425513754631465924531535032639765973881356180522225052224696171398778619194997243892119515987203134078697252488249110327360590176830564947514670414954695691288389045230538196562303024239565417563438574059229299917894160561649154058167003533647267121858460742017093937604057822553099525864030494606698352419232634108215947341797196547845089267393702707541872088692451684169484867081468624742790470743422225384552624985071407086347717490425100863869104835547081453331867540349695164925002228759640551854965422831287474922370347245931568922574847982003868543181255403563492670277270690275411900862980024743125570084369693676144292515845866476464578234740411466526240351053373168712860088490677726974282458871846689272092625228447113542741771799288703010357065599764340186467180855032647992232508968182464812160099575738079220712090630464933143953026985838467442130584345339926585350663737345447088758027452029357514904057000329083344444607361925571488829521072056916268460182739232962013361819423890873418180145207027645604925432308289235023611730541611736913844574752275717653747415326270635278512752311566742969006190643655545222000618509134344535615154238851619171932117511105927511108867647125041860531265075296895075968246503213423428263997728659910824868)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [472846642586811,225993748123297664182642430146966594753,4269801720039974083,28558900526089675608296515823445188,4558164054496519365,20771653705711036570010122649642185,4486062439458415821,302259497341730127272027371,27941464329175300931887487544739296393879314627060047972358800843349566852,20771653708129330787032541903136135,302259497341730101501994376,1020757329883428998073206974900524770460405942543066509,500954137036049498684588010755248139675028,22717170354137377332263135310554525,186110175648617515027247293419416593825,22717170371062338806881139238249890,36750364263684964394406,1393964741804221002479084519859043618006441,696978715322035523773821349377396588553645,115706865070,3050424506805154581182138688943,3387157494051966750919270114736,3152895787706754482,27941464329183537837960390831883644304947946977670055847192365178200401359,691534195341860557127450378257168260015570,302259497341747719458072019,3451284598551740103829494815743471479858335379605352946679627268105710,7552895380291110379442145597815986554250898316559756436982,6277859094680102649433667624024448299550124756936885511679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 23169940948717375501266183505128095669247815980157767379811141134043632679402451097491590239387161027312613572282027398255496056727705973810662470112896818179757222119430077764615661106089774903330413519964271597050386328220674850348568562656208292135325076250472551828860235279429460918192937301087482308285073963055830199109928415974330207037478854338514539351035629122737593618943162343535810240289095275935110897705931700158518350466293035482185475211245055756342466838019386285541731379748731412346081728250456081034154486821341617076758175044851486730599487300658448676013955012616487076906809746273390722878628320531366850853946247781731854273119477487624430553326246006770730557178575600733370024777116139912702348793828976598228750178225234869546638081907420757021366274655540890312940197444788973065278901440703589051931228552181399569792454525400169242441610353011443442117547613846040512094084162192042142160697418333451106790231178783780910174924380112338498346311822002375592023764962576667115099609095253521313277296344142067822717330955290498641766157033083473191243927755069907934468298117777722180554020204115106660906779664162960141653019849858610383669069596007630420390139568212768065453286773868754317097556544603385775622127037717325253668098946779739659952109865845364746628235432784025958793532924383246635788723029708111361959257765566233974510218535270182948629034347396953001367878130301047675251428246788846616975762109477374869645932167577684012893950585402744706924277784282292545731684208686608382462760393412840893367043729875052918462100818504079064968063053721971611217696980893279584798366580922875166746097251465113860620851388640633711115525031766727490026926736372423425058761544146714722026053485998542164433975548232032327836240822078439283420632589793652297242692304678818698109568730738100468321486502867504920664344442696744298058951526248254415787512022759144591927834417735557586701459751244510271534287677994453149793841855474934477039747846784086950989123660204027327664984253140966078897059600970794863806284366275934334129562145016182892369797174568200396516873509399215571292494767412610639400901297494572589127464939685592940179308443116618321943673088510571653100000794575916947147812506216600442361976671943029146861802940985338297159436866000222271105043948843164094864531046973423937589979069977352667605709167786914431253751242918325466118796679743448366031100962858719145123159774925848297999860043591675751082470076135510170799022228569748031864244942762978649277028015456989936178997642506000343549613262509605071022698840124269075026987710736696161585393875623546806051035945811915860172544855317705595313766794492053809970326082871659198678479123996923300628962178205711571599779924597406767720516496587310630568898756281510569450324977142137215978581524327909573725602427962130296861340483295307918352074)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3410823282370031837059577950845218712049104312312957089833537644144188,58441194949686898075197,512428528084547,17526121502389274152722544131090009,5709682301696516845443603174216382146270602852,15482517865710682153769027842715582918898670765399699114430337600331891048384330868336,2535609513438380744113234323058,35274372424054317786739,35274372443847674570356,272039155990525409867769569,228896475784505333353473341844407762813607677186373511686856989154642160396092,1377623212498373719080254356883194757392195,33588581533914097254983533853288261,28558900526089675608296530587428678,28884409520033919664532302991107913,5397422866262004092265109251983708565042505546,30992789678531565876357098969737035,85080409446566175637804836508893456204,4594223630059448142,4269832506096920399,1897366487975846542962225387532540933085779583345858931784612104443672989387859792,27747218134252147844946,3387150244924393752633693906772,265991427100954327112656726,308311653612226236653709143,19797890041791246993900453969012570,3723877190198438995841274095457,261155133526670056931207010,3733781919438559667073520117603,9500618390099699026944337134159379922770569061,2535609513438380717723344643942,3477168185889269622,296222099457449857416767355,19878871016161662098754588254840712,10928590305379361873846536024089244825764276211,50222846459072771894985511928642470716072128416163994777987071]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 390878356167324766826823716516996296464112954085894853011653014305281413052774666966307335142157243226077767342371330384545790619948400369719655809416018136911399874447637931503208707760963681534300485863669732701365130113596017611404981796369232112407180814219607738203687684040958432877929339590471947267003189178703436503123404494187544498589857881070461257999316699736270250201891922508324794391662043248839780181240743484285424000465905060899060392463567377529941730577474633179015051918526457859657109715995631771651247359186836742464474281120571010985301810840862448504504899009479843421432686530655627633945940930129475433005503678526104101543026256155063353132722234380926618717737527235080593186403295886166747642344226639760990698727001473945867941788385233804438414218861230727232184567386910743924459074106722878394425943229185131790214632214739160908377192935046703876943667944340294240863034726732256276335606696617574475088394984304276373758426540740683645842394441478905862504683359017915035017658400265341784760925996096030721407007406226764113236641419695096505732295016748414426038168650541682297895093892552076564849918991308879160027537396628947421038982373240061324291670681523280185884600903050989170500947284648953349167886601032428566494450533725192918820974997686336328787041691451014811983346928022477487595388836114933727677996775529294309122984915750182690157087612465327607757612065294073923521767430723356344393765439359954535599401612557121489665107623063327499425026609322413429603137338797316650340527575922244706803974630060111058635883292093707849464888653697758907868129361335572233466043908902628605819983971849284862271478005544563937270449808205065498293040903045977299553575342508384948628428063215721485339798573730101716622152857661169958284574997964323800016791099846269868982378391654675575376243376161316013352280807252591663658154042693167696941292936751780963069906914308545438500839612572933581373303214642437073698308763501490853757986286630633264341927079649533294723830234838559801168609814449265446993813478343671384754876061785088480424582148775036580262196885723723692332587502625135935276121995708854495030121519724565301150349631389881307286749970725649325090572319332202430650576476632056125042360730614660347397891850182155920802268103691808036400160176489753886552965039885055862095312325436906882368129410437578362773322070782246626588296846529931169689798357434371798813277761644670129683203092476978225557691418494638450505208436571174686222989516754666313212332113635703747377610803196764104330522371135157693560734744681776523422399541788543625789200112198094611677509303016092374111333394952624773469004603887285440414103615661112331722500660871730131618699804893797380579945664642163086075934605506273041648634655762011715454579187839105057856886600845249089223506357414765214453347715286332)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [460609592719251970575706142,696981374102783347463882910898697907349537,2179007819424666690570567657506,18256347675286510475810356862953507,5397411971243194900738650048891019547103504478,5397411969249352907061276239535308956682987615,673530479117580098466699459183130813353133419493369953,733405280515422019199483334087845204290312384352463061,4110191854149645906175587264726,3050424501049698372588841576668,6008056060906232485751914534180659007709711030787590695220,3050428136091370625695794997561,811318243473650799548487119374744941144389,85080409278156758284847949072724273479,85080409446555289696609179166680164680,2525689064472805861821340199242,49217995226992769251927236638883436360336206314409406619036009,1388501613037614603097899950137735268968821,696981374021653717518251031100181190551937,2535609509748563508813944891778,126951659389628234818737558537022482819,142237781341096733752106957960376887684,11374605215990840502780539647811508465249692037,85080734133502651802055275002784917895,49217995235978084396088935588762936881380329445642264526825904,4679297180071427863963828972472581788258180772750884573066803378119722136712345622452076265583666672842680803,127330231016536296946968580204549324777637822506317149691573566336068226199324061740935679]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2750160822079293688951541860883092117430480565684849397931253079828368301731893852629249302617168590243137148356019550541636834550385613018256021078706447870360761150481182433710837691100551875581040763035361509075176665833668087061943390983719303436037953320358947241790354405761503528244669640642263847283625585542848102698422807124913501328658018838150387504063177157764807571632280922235434291130505038804972721497807869807857774448815087161069742340750219666944688784520693933748048427736907017793141046250812187844771271609000240499972601570072111378088140798408699295387780143684687562894165358465195727577110548382553986589721304439918813049761040996322372957382680901540205165545984367062121500128088191564808611168718318796342735641035072915663690933421653685211597032013486737330642430193055713043636397051182897215724839996528699750694359365644399769026260085520367167096382765422454513709267178819234684337253916664435773151441100477643955434743804831262459959818903536977174107096030780121583869665273478454248086050273904944466949883063061737151311525850210099477878205606182583546061796985866465057225802846797562972745804707592594463880108214351959586221573439951725185141066820555414105353882284753308229509362170415001871702497037537133911554670581044264458321003946019917653599875961096203865277381810742630430859790671976185296179212819123691453673123658526319443899602260736881421079081708814217216409846485009949474298829686131965290471123803837703695479130128053754124939905416434901039676741411698432262203186713615056596039415035064029167619111944035609577646629803564583698022001807832343855163351900700062649491336233621477640451360082764556216595050741877724049065752490410282047420472815535742713930080160457465648550469793953042212050092423871911885661418579417022093520027349222600354012852771792879482361042368368716651725804557918648752926471268013399141221509336681100782273441539504977096113061431832236485746338730914895207757737108312372757723016005529021639577292831010379483012641829028425463281453014830793416674668179844977119077709691550864683469755301134469878185104103763799550485073348156798739400982172631626781185532896306607189515836810792470306644726179138769604569403052982807516797697403655724785605076328268590610456895459551733436504113326289645732951780935862390781738232638639204155389099650149007710339458528957181462772851221057911114689128333889442670917179526513299395970360443453943208996814251818260768315107109797932615958174241337883372948228263339776876256658104059413638653232475939646978280762697843097660340228195256143522621727055777875929875619063252802654095415220902820192197444256436681364358858330798591424648045262149515219855948615607556350582096628036268649026135844519380202365705499687804263099296930924159053012098490641966649213244686780)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [89527011781600598343106553452136180788793222736452,85080409327713050205361769213288131143,2525703573353618755830309890690,28162535898442218900838169756587265042880109493765923975254833515131939503,2535609513438380735317409573567,1889955794154230371494108865056225021979857862862499260364435947352673647673617198,11374757678449827597987995925163674898116815722,1889955793601834537675507601698571047734492409945608969787847424966781772077869998,1889955793601834529423077103767025910709193948592701383700445385096467481824209902,3837508939080608751,265995560126508718927522801,1039014185523917484736860736564235888453857623291575460069838664543951469111778534529320758263,51427535058806817482765975919555317638379477809651237411367935]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6438866857680527314146858953886466603005899743632872675464167566409951940806687915293353418388156834960662480011557160424440980925524672031094866817701178230727812526545954744135207390288698473138880358068361488212356081618465992465169016244782533370279407782419086610826969241956021724417615289880658172823530285388255361687012291937137085257644428858986386427060059232589315123044830479779685646216572246227713911157663219314630011161750882283075859960360948963356655567612381080332545342413969993986191191875118127293008744644976474982590941392767483047104652774509224640397017623944740473493739933318348027358770270326010423049538981962058967510873502042154877361874056770195458123218561677667803534713306930934836233420233078073495366880602031502961646724871607618862593666073351711678321978233291771058975833633248340137604177586543994874044868936404609525569517442284816930075244622679200164080911272401680217445786270985194554718397030323533799939896931079598446475682487243007734176647467507024154023937998409312050505855335431919778601001197275531737775463672365172214657183251988949329163749659791763386606676633491082285763589192534311004372500250923971735745525151362071712030534710829239813367675201024136378039950652889963216822131839107345407921860792208556196600920589663150776019243296215604749655065278734829869551956538716356180015817030281281919985957241858962110598990915926682904172582667629242202925051115785408197690850815069957505860527302930994267229424859790303611083827861550117832473414220370930902628981038976212235352762481410676408315649327057210812063832342026131262076026740073128416778794935792259173249213198524356757692470881934820515403811960875077846237231834578082761238734857318164080801466677554698937805442303545138417712446079674909745558870297996824251106169087526152747692722061307585714092807997233194022559325517832314855266377244325434007169804512418549331008217647631735687422191067360047982833412744387737670370866831112509606968201430429362613178560005700041333925109871971928243584213447168294460634200006987564429790105016438836654702074541386912988706121969202018232296531435299506171938893759696120701242713996098614995740960943370663840744712481730296314254675503773462755678156017510368300183791051408329479356784222244058384015050652825023087799940395598379908119958920422466774971464522872894251849556869643026249415023958369902543349809514292029196368197431452362059698559087980654308445608601232758689395791447469103197080851927823279289113107147986481466014969616793180702753506508318681839315651140983334810716385433463912957749764936004744474902253634293871781332241760307360047399086637107080023723178196204879043563692252644878698782173039957752924134122213743285582057811380805904122300)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20690563683795981453724519863495749,82218076064157724510445194916814339956953588870226,658844488645086475197946986103024988761171,308313424697795897379826785,295012731618618159744035938,3437809557915137913714261253401099253857204398374474885344967258418542,3377255186353266526451082472816,278086736225526344729144689,2535609513881156660471224085877,305891440393341992135470461,560817236553091,3437809557915138114267362023710793125145608157381206408352507562962410,302259497341747693687254507,28162535898440812192483372573734357709580888585079759190498658738566999541,2416730996873926539914798476798,4594096082679311871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2434773888937704519683061873097673276633836326535444129553302895271197318919311454869587653982566570985809635679950318008513972525713505216728533092745784270762561933846994327127576975437350707340342192763914514415093764326215636383604045583918670229491590243751329124916643513770928853588546183374479744362943862773272419628056547953710071044787384907259373487923564831067230129384051726781539958389722793611644305128009023894659595544761176485073354128817859480196399920800914295884500337837809820365863625780283380516702916621171343373565794943696665250891667491536453607173059337987390119491573781240584157763176086306375961043238876373915721389661398321270890680058071516189293582806298545235502324089755509860110041838201530467591060640730188300309007019533176160258941579038879495258648736312294172401191085867408407345213968457122743364774955757952721167195610406371255261827876784840108406627747216783818673114072999982936550332134852390760552520047759037281201962836745684971971007566523737337619228766044711173722784494775456947342842395203943967853577319946760023204183237958055855741136328345757584414796014687613849523459666654655754059646567240580253213661764490767934905545395280482508460122860151274294932623133170153224655751942938385656911523842558098799672329704176773788727857153260686816314846393792632816355047795507823184182489699857259963706952635479059933496219253112884655812710244745860240988226740930011073207579233409185268563049024660664328257759438795736078663275147826293052043345363825435713972047849303590829641861179965811916574615547975181475503720986130535431064995458563245751155465217530780856858064171625601405205224979532336367516263066721670249721456345280539354535383518499742126813839983117848258534608528781184700825456152838874981812447264920424446519687251703728934239866763454062150207021158289622925727947484271084619275713370307332665038439535334559230322266103354864859820273473674510477328401604637513432872038944858568693170399492632756055751478608214421784957055418957178999205631282109547705734495487704152940493342325513363496964414511460615455164180962735319534106846105512161407445870143239864496058036267396752839363477269737390568768799910720332161835207412852846199298738698200916691033812492868560702151115512497352177491003795121193340636909875168358187469034404656730086830505351367584853804489180541049231755201092485687442421274804385322796396345885602863150151130497033087410322593833481749197898169952078365550398681155268754578184569441568212335761814926634324607741032730968613486362996331419456307243179219571436848252014858400151526247135471274292382859573208501890971079981500704548441162793071249788806458418994193377338185144487413518965108193528839013817864951819044524715512213411761237849064107166024215759669651432051570934214023218207444540884669)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3603145814046977589,3723878398533872664346716024374,309520579431803472500272699,37635916076618324094648,37635916048028336598715,419654487050187733607697906909313549213594297180843399834652520127,3260969004756774592,37635663806857926160066,37635807867068273143491,6277865081356184566142751337950961747344009166211897372365,1393966071762452872272037522319671197085398,20771713134083672740419935598292696,1393966071762383533127007692584784856624860,2228553225847157128276899802845,152007589652457156501589629229416323765476266913526,3763492480381300654496773189367,1388501613280131897320932553352704697347838,3405119383647629055,2535592584787088904004961873664,1043089250969577389652129750945087572500595428857735356712018129905762220755210122442635095820,83086567334034467470276515978724126479,20771713135295107641551540827729683,1529994602086104729265390968916284338384666,85080409327709419738482046385229803291,49017127980445708872144508698865806392955716855095951624875806,1128513115656149547521669260328633063972963357056577375,275160580959274943604685319674408873837,5068891273817662316398268707093436846171802016532982515839997735186298,127330230831246335321236772383497619054604808681518417578080453820386049936832827559915403,6277865072216803399586527663723397938958254553212182474648,169494825839859850747184156176257068958,1897368296564417099014221257087240223384270846921562086222016213552102751284375467,8544987153392101593004036647118858858701879779765584188817882146005911094320218931326791864168447]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13818451787142447127316509207334346840635294549933742339320549397413022323344659087681542514004374963044730203034835461869077202127364250025065344620054972382225699629856023690910735388607999089425700042906355064354066872818881654374077921201807144863772392220005365007555476582188421659159598427057808787983108995108256379754990136660395386574266590493638493775016763198720888711543980031473566539414869803627507866700475749142333548901935861553681241278641415574816013095030897900836711866258090313953748204864293253559749220774036829131607271052591797720866019316455810528903734069748730877648751624147607399494314006461407127440699402291390941196392086990590936891105681658600628170604216376594031773892427120686025590721065502740427259110618654388497321927163288128584586185240300090361422543224796450285210933396690749552628019031520022309345639004441045204246237086230465994006735740019276783667574061744420854877227020396492327234999838828853546802925204335240376128719197756795157045716244272559981930286608310542734384455606494309447059810965933038458676757141403410459902833340825905519408452803192537538636920492992579258793710645682269645616854025416747294494263304459826784167725984726401980442326838282088756298148299584902569159212988602089814477284113618470239564260876897237884966200494347568330876372424267211413859626533974733475772347806755314607770796336828182146580228603525610304146576774693072616591808817573199521902431597738006829762944686179702988229443717207587008712592766717970411596806631899133815685768553655665103207033278056212688686527727886207769932161600060746629023330708131744669122150854649306178996042596737533943457626677867387852849069397698404627098155648142757006701105447615874105538442045690139390731563413242267138359738438027251815895809184791757317368222572385204535069311413475214464967107480624729365207349146436360975757454145385318303917054226556780962763474783794817481224535802376053204527897643764889149523894028705153472088028661400870260516329812885946812618596163453486233068659571984952015531209690104981373097414417425590148060440790812087153186418608389155957163626329930395471333587463192867738306591472958466800561485721471881748502435765693763907457490427196186003808187284567248024817281940436954206559227939641912779446573180312910009216148831414324814275413401238736152020886069646786136523770702858046623124042208266663012285085561970995303333928388461107011930196387748543819248612821619902623038030597117461452828559985345088548310755513508989202460283932200745901696021074852528029862991851725207271376547248283989691738144626496169860069871850296412110787066635423644744609321041197474194127950911826769157021351030490242660183907045972745463159304685809537925887856902313153570228933001595331188800128307663867559220520914466726581824625593241277916917757085061316876252599879532557361234894960597)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [231612340889211071657205602198634277601371973368781718218758393140109063368711,6277865072216803399586527663723397938958254553212182769677,51428270671613208391576198471474717608586119962916121027293199,308313129117545159704915984,20771713103860527412232169717477396,20771713129248412454085742837116950,2525686645587860659281306333235,2525686645587860679074663116852,3693384937730355269,308311358410295443220345030,27585225991437814779633172836823239,27585225991437814761618774327341256,170161873994446093104884662605880504525,10151792288128241692079687796299741449536945937026879631660,26611551472499923318391359467467054,11374605215989866659952534544913617235686863155,1897368296564417107248172090109457549020132067394899492829311189908142978282959229,35569538438201992589694,37635880019229707383168,560818309378433,3333000207026237828,70000534683178242533115134480243998966249774057148504430537272606977613357724098541784359336233284007,2535609513290770745133011087784,295011697790203145453449643,20771713134085296324112199046672856,1897368296564417099017636294670441731478644975685007288035902731126900924973724132,15543241068266821496737567746706693399660001390302387179252192057296581395649103540713,4594197233455870442,1043089252487287461701824640329421924713731194278494500072869964468291262738191157339800252927]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5068590356109926457781662089672667473347065236687858084137078207872770365348966033203603401756990435550064681788852911575970009386394373237683775982523348231900342274846202371713606193223771812218816940598669493059033476970510533283484383169008046690553208213069639410268527034609082355758324755362626873829857801709225002576247195119615650623324767728438203796617240635601615516896091401269292891952336119772684179235082189134124361969414534862909405402553556190314325239906131133678042238883927812349942208282006727122939919614924038798649201506504963946229762513327568026516082560362458814732334783452129543008204712697490092763662615351371312217702226261708175699259207146974772577851337423521767170922637359575299376429711902280117197043081054891461852210971932642141832738806803939051712541108156874626870558010188844081642171317562951237593827703415701778205396464146547584515631323479558304351762184287791905840303002003696759164900735053765151542831729415966403186739299995443563887117445937087165058748317463429412358511718615336516424291863648625469903621998539163168873913508000017039353333633446892755758289196413305798133280105733700669526305352391295364884827221196450858882054790934683218645866120785181304219749809806618266963404040595293302696850284305396144487238643486804761841477304341360748056614226654634510136265801809653030018826437211637340578118994812928300018222039695956694352120233657503724673687775094260361998183996789851200448738351994200021714641498200602514882332986484405094027989488678917792345062148149195274484622576634610892820213283811980768839120191490791000142523835907663044068657135332955010883486376889388302520410495394498399114296463687021439256254749427113786333120280725071137380290639980357355796998663716041873479549279950339105892033193346639365756981706625417783198623483088752263465631475270509684936370067703957003694226556305485813798060173033461400719091842575699156225280310392195389535870941671601191036379613793720337836031159609378538847630325540113685647705323952137560888802537647192434886745054852133816705441802973842278010623536236842484756314429516196990709681000393867566227245368565029208303051448839959748819709926328442431922210242853212154663712549516454007186470370216442811084854849834780510257927716326593429088837027469402213467173602790543721956498697234805290611518051937329397645208334660324631841611821777524520614130673106418032049955047703263678124858478502542451306969511077443272893202980057715526669772535630525794825813469084130496892608545260117191988971047684273465953356190344634265149820454233860742602063432885784442084127832307562761361377152548065675498149931031222278247387551429434445063595001639387087402776737917770405751875629940798837650399307212214636402949670000546103190187104232787523533329111571548303938798385854567239449446838529442386744680104133207398508)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [70000534785032528330331189664265069820881209270219622601994849111294252631236544950610927305080844809,20771713134087657903736380098130443,309522645683371894986715737,667516031248460165039283364100076107028929202350600831,696981371668616879535610481117577068819090,146228061833518714852489588747134677654,231612340889211071657205326825784150396638656996443828690323466363525164053290,11419370059213399892184681947863272733923816244,295011108016880720856888131,2476175089826243235139169104723,295010370147117771401081690,2535609512847940792173610349405,2535609511667114938090986910559,151542377351283815596458987877606110048,250569863037253999955964889059222500193,3773381483992360453135567303630,231612340889211071657205590226012864586615267444195568606967896118709671310324,11419370059878013721671350785151107366928823292,1393966071762423156875243802763170149053438,20771574470292605952603313021432831]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9375292014250406291506863119244563986539983188013232164765641983975359763483411331498032491864168287979991188312398126055058632883821055070403466927948689394088920854838844681110223877051208358532478759075136201849913842558386101512679607766986742392380740498492651318516422598339824090816180619904865990899081401009227629873222472434574601424446181679198712887668374023833402918813198358522150507957996379008336660928981334288767010842394050053927501808767857911001704545560100075420724288238802321772668532812222611565500913698762530597660241227335949384875314444518111396694670634017643033525019539609794450576260049528117672727086154847747979487436711552969908637448263218218165438839864610905284858751039600301005280518307259757798745621985954952071711915949199179799557064667691178175596773956255979288926722041613148432669019293995893347397590656610762917192727687831895426722940001335878938810226411860870961913431540373104411788898763076511827578046168502593169709573405137940029951854976721147044009642680237558012017297513380401756758002762773965488892108428120474179414008375145984719506701544315413556258077381792444513131027368104536869268952264414802533904978162460458200645930985053378598192442746184359121574770910517841421792758577806015011984552111848713902854564408578766539354579181356825288094331931356058848626709502792894637987090906959581743492939603427775157149357736349510648900328179190108682431473522075395081665168016212721439922303385078582222460993872320201472698686124976951859641247814437933332398894059814661742288913203853992461120954491834670081893066675237947233242179188909833972046631842397304667359172356304751622344255224459825006953819534443226625731441278325031608075070902633800101198930150218754240265954956356458777666692401748319642421848638436686494201656989916042055066762203680364712590924406031531953706919937799556270158017217619240926233163549179156870297394064868687277670943461698225913458737557922896940207317944470939798996283042328484346205781278454166441735306389036071404523809924564907697433657769017830770175029932145354422922053137471548424860946026933827243061073828689029445408753253259692259800883735957055645410633437300295361444236186607808743370480010898534994900364945521293367609342481041026523784036389736058383720634605953597654776149917853100208752900350889473354640586220375062289447166766015968189645593892576082403832966326029008074718463150211511215918086418093624059129011311165853108146840040893913530752776941360036127137849546841042625111095444311968173821451235445099273967569283127533936867263436848857223202523971611752445332828211892183829977747782453651224823171727420618162157780432079530453792706553874724094913487428575088754914902684276355818117613319564910681347381461779763197606517224575859801221344586653845889558882660758422339644)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1361274370817997264504687130654354963313692,170161873717110042143558576968635266288,308311358410288846150579441,170161873717110042143486514976281900282,3405132584229156091,1125515574459775812213600940895481980455807484165895498,3333061792829814091,28272990831202523395654947121173056146172611249056959017252259503091889484,1372178029283474065472492098788478952682836,37635699906023689303382,231612340633076763957272852037904373612952524480715747177815099454742015129075,83086567542025320065109055647579518456,37548627850637380570013633332941056044949104015044075714010554860493682175]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2233569258410204735099923865862440062473821337004180725744275926155149541049727822356914914269869280026249317398176923344897374698504871861323225397494360180316890535558977297516029387942187588970785622042809562479437133754111434570564032299201853876830009588027660677815148624361145970544670509770950746130972936008787694404910813970015506430925893060960341699859621956849472987471669569731295021154657161041385034061521391221671166182874914998810621302909357481268199644927534916654694866162502741234726049824339458899105987401696196677602871581298030977166382550141567050576393735922023714118044342398602413682526109689834101717400752205379192915342948325472458671034616297110790649129690269504541981001029657655401015981007101143404269502456956828765831937865710289936191042789431942544150740651366654868463967710371538167831333049942479905231421451176614002099962757611212013731221915632024349580135116706437058162939597839433272827120579006478184335698058499504570247103413607016623061610223507495281055359650831784747388256393833620272059656199687059931200749673030022003663219128374816212763142122200089759921967938549392690738655610249379604460314540847325090502911723097840611139857651117450031538802425761570428282632813526068754293981351463169997742794112864304713895618950112234670804718797534973489904095360028415127690006071598964785792699126152486970200755058721103593190483372596022775929827631435744185348809878521802464166826207252499796215212879779503486166718431959071687038675224482290314423307918672706351136997901002968601663344779799811090867156388005440325530053445228785462446732828941935170557815162594542842057126236651706771810509571933486149649764902462831748622950950599750027592161621979537652974275748207982341436815700952375471497542570433921865310192944997195441386692627013650358521378896117392063103736079701982788718000369452570821671215077455380181254374637823227766167453682023599557162821465865110099119920999201158729717445687802109727633229494608675404615850024420941343254566626202021455102404809124999060005031977602132395367545886203439111568094060436900401280378615996149610734338476599585415252701756151963539021960756227832470122261496565124639685424138385678539361021490323150526555520049581436129384519163082376802466012080572133075473157743892120521394979077960808029434039021411570427012412369373349371750746003897508349830240745881955433068610320868287858474976111533222879813965655120230766740026959129564366153700815774021068429910020670695958644506653827900893417057995806248761706335670901618148156063999615479962277833442990546887308454582489545011905271548055665246308484502931197435461836718861855704796726306734082228084345146144357479590601443153523711545652642217075335238747915246965821385387242187349696425)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28272990799936128412741028554781544779682516808826981158383604690697205468,22717160465124173262914251029002011,28883300214535773545686455465162544,2254115479218380338013271559651699272365875,3367337157157936372267916507004,33207904783986798933887,1897368296674845040562065533627776821623402118969882659418240526146862085690505172,3763488852275532122107911190485,231612340633076765765249707521495522046499071759461462361325287092272773871590,421300393955108069852671012428862421758986140140661016840152856569,309521760077484973330577403,20771713134087215127835402651383807]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4045154601861722261847872503360927979277127168001785568868562866715986439483868943654881746681515050902730270988651413912380755460359981769873786776552539995363382385221026585452651898949338423148262449019166778383920366745610303807868749719250093095383686159933474205023840662754040645478383531522643705943649156519840750566321894402760081930839127816792797481243826121998801961715614384307475892724689103415807781770642926441354589586057567333006424720266753755708012866320854357687135867691583317857252889724195881462359292377132743815818698672509295805843307200419059520423209495329134270626598474558827498340467657954203484917496007339548155995339623568281016544900069367628555236754992655098952463051043535116126482651831652915420469141901244030558332056997311002050027632408335815134915746122778842079906097118879825090982369399198252563806982144099259349580030668593978455064212918270368081551671903162490782517773885400736003726419524260445520648755557609445073578952572509636789822254330720442556587753422575300540022340871130165827831059216384584830329831651907834116228954021878244729419078136249158981456276857478348516207960815151346195524637255315077196923443747707839895502297485368740205636425483537465732239547716430954207472842212354273094512556037242399230115380664596347750753040411008068268804933199969796915638652826068499734670969895770974339980191223322096028711111129673198753857655456153581822067418170339400746540702329702937734123229481015276221030012091452138143497017407610200961303406308304499742823520521444100326071133966512117968660406629681118719685880934378450438056619431848700406085726557113229226179216947017850778405204655568294012864957804683132642542209133402439126874326635315730658966212314967054068965741544439191664091045677274670812655987491468486338083660576298040104263690866128190798358856940791354240504466907282385536554156941205802659097190360040301030527104586950701922553850081975735990178227273656248579860413363461946359749762631073478655774194486822666538871197615050714296719949624794059964268175728736629554640667987153901859446798444918292524229135811025466093586371847049654525462002652265004046905832876363342049518128137306311409988781113250691778493420250930426612292169267706813868928119666273433781790093939574112338576360599476032318776181021535469273386895055246135500270056614621926019533966473119678067478291967444136702560713046980988718887452407436044650666026640595557635613036834704468804158742293515166931105662481071989693895424917969705510574105858780064491824602589433536194099174797465615444972948741129976432755295268265893270350352003973042462181546703083149204882341704503725839964413132195503898184374993897492107626480926315494639150627581911456470693494096741650826629185476992542244138809898053542745850050307084761330212524907936419876356272167252)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3451292822257828175350906498564410879061272429361479562179331049797772,681283081450843007844086177127949739730059717969133746396232267922,3033356054449632739554532889991452367795516703044116161579539053000858,28162158455896463017636342602876513054372809988808627392743558520112560336,374539887879742620762053688683005110318457000432545794153583703893128493250773,2525669720331399946787579738329,294999742732520198994540765,673538885071468238494947984493957736394530463054149871,340164111333489532340845792142789624062596742518732843539679120994670182250740,217135016518841074703301620571057785233747889069369367191230490867580573169929,295012141214655439283829027,295012731618552189046372653,26713858069393739004211,696981374021653712680776631060791145675067,275163582785617728869485053829187287383,2179001774795802811204803115354,230705837755278531844204657479422641331501425743169160405229915836285010196866,152006206793912006289231765706030704293301541157256,206900552393192304171705722410760188687272850335633751313851347174854176343890940862151059,130939343416618824950044408346765572500,308309292032646025866492310,1548324404690320787090876581903304399893465742531971130493360454008712206419093594417811306924,2069142770024421090913625362110528729528751,3621195402294606256,33797804233620110850484,18465763008412380742259518768224610347528075706,141579090559563139274870355720207612360,15482362219429411306768719722192734385714900264052254429016417688966645884701347789288,113745616050669438515456638457306537239573387752757723123091467909215861752570483320662620192872872447]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 376577095308292416327553467891988069981683545873501217644484238124960739972306985629671591868495378977905051737739077043965235142988208963450305845102819509724262043334026785294464347647527877755199446703473350668824347066422598006764768522944330885940783778236537413315920351519246647395219351356919827499699766227046513291070449189805171088937309372478878804798956505344489988848176819473673715358487417696421576538101863391359706058693328648957366398960408118715870314835367325350526523110024668564380258019588538921477917355706141658976238849870838168836072325304896807260654835899168232685140112590926790802022973914128583010210442467933582582467939795280818194951959588561918028735455907092857018470547360671596903677022896627853628339436015564019518857562698493427885083257015631580369895106991014708671314854145217273026482612262550657563831270745797732728989474879259509696476395563883489573364586230469575464626166503493491189190248217636206711651949406545780964028514151396133862499205758780795079485897940835895950337052718159544240892506150359481562644725090745820061931136202839614902590579457434442177080442932424170560058080482132592999511127267009384982398309263583242857537295041385574233756136571292160965690981725087067040460363473921799048757580259600687621229752089671809459066500932357693630249398160703413278393702419711999002709637284251578465271063141930577517843071968080924998465958089028726841511031098783309855380422793443586888750836601776854564023882010177098462871908009821956212625426963039074496363618065540319027247402025117785032875851141051580246292334840428540948861489822704344007609881912369262570451077560710346327913531608055773112214100307006736902949640164487714894035981327902853616528366238490178342001249996884836945115591733933805194964258561964055466694640716467795818404739332045267178923251253572769487016676252847151774658003176476108305679101694591678733914302436842484895182580278501405129220118443482797797664339405907840525858236210837259913015852903307360335961180467228250758072900142893500679253945156084844481533043894619161405305921196721174290977391716860062641263231517409086204790611748987348692458074609185555773788793445279508587635068115272524217068754986564089180092888455292422477189482924593595317627011102660234836840583738695735502028971055939072946512569453191609481796546795584445817734552662000890907192245327912401482507895699305373628814034883554465547180064411557556268970081284631521720050987390313031586965493851675053713606145677715155868170101442359622218797462945838099962492675325474201571688470023498106929104893045322185542798362186215345706471755020597276242392855951017888369043357302665462284262784824418736575174079571892141590861713865916614153059198310827267371641298163290712962500569434487048961132218057982767823963082715877965881324)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [327668424522390,14273865442630990773737380889439089728961919649,261151591571659518334745250,265991279761195515935079100,265991279527001735822719677,16949764251165813772858667514742539347180731072,28162333710361148906763263851888753881384461529981810849900611374640675696,538787542874994,1808426400546502473652092638776607189245137597819113591687851282575195031195990917,28162333698840808611643954684291798922052950218796604426149807925469002710,1889942222118205702111401348517554975948080979239388842427354994727424342127688690,76335810420511957555970106660444129889218402785873544995486716,20690543876752105810274801710054398,3242778654321261567]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 79257906904659194787961888694033953200653603665914575931141167439030429613049395822915771264864264596572445583971455684542416884828802566212119565434089992200093228702167145406599565913002755207526808195436542467096287555465546124723145399660829168390028290479834702995157496216709512038295860851345310559976426658756480435443084598477451355825751027407714059425094566741822824376561562558569579208533263328040341455324332486621260790988542092612431205509455748445252595942763776157654320210261593072924067237094271653419407642913034722574299402873679761391236463518591821683770902619651236421020437402507661405516695426665270124789052051245042164585249762518550410083347142869195656167329188097804540611451742406795564473525298533777737509382162360156951936681182988979793372561529937843204504850585398078853492907967071808717059615864027448468398255572874641154395562830425644762466488599260962009723272703048693888317070757479543007969284593821466951884714681629962890594137365021332974297883721954746038404562969480117554066167298180691935032468630840105903832037094330854904379033488879878979935683025516272321942992928297490304945300599401865444014242864961997218702449623302089644370976715760124861311600847284483839057449458946252488667439706426673221424908335383464940945386228012138338181895802392706732714116810800468905309160542658569419635989976611650635253271867488113888549526598945676742131894555501852429707420330207181445561472082083864939093330851749400374666536075007035034403708281988307773109779842413994490763229922649820122812533150684593421391039660316105293751072713100324527159046952453050785549171311853288137253997854949871697784255082619451449035356140590730596682394166805214707748100532786305412677211751523992043032455302532677217754530886098313121017407297004026688438593181485115833290269039486750468051208726131600275601514166805174244726569488342742157093940978819802426293957165413696936740011188793682940463335649617048624338242040297217991015939614151793940712743220298884902585495841031462214033048784887292683063441299715505149481037869705329193904113561453443130388919901811894723227472463902128957958697576943911100845325776240576623064224172554299591556574327094562828117347581805653976228132494733706903713934356112163296950487641374045976307938336770833798522464870445408201142828934074691848361432896495484485885624868361896908044639509983782242421379074559539842806419583667193543826890260230439428352931886158261594471165744225974882151957706702891307659902234285723645907855436985437056919554653203995205519008756295329278932001848138903761477826722263338892549748507518983837357200684122025149639999794862667781560955589192601087698855393407662481580054319609823289993272004319841720005861909925762212736869377509373)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [36602664210315654478973,299847991454552811915328715,265987294813891301225675980,2069037098021378679838237494041271326293267,85080734133488141592878647091749600533,3437784875346778394950856356544797588765869150640493505081102318320988,297428516934256610372697437,34831632655246777531790,3405101791461588367,18466002567198693132480786587871155486526881181,41524680625475127546084292058069802282036396215416946529147521357107019180,3723965442225992714942181817775,332092512812464,51226667803275540627497798150098204304805302899772406748528054,230706058516793588282862833437884340763845274626396761743149054785061596544449,127827554267762041048475492940545236050638798488314411730223686084589945153516161974287871]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4796151443858415678104439789750100416179940950687085505844872628323182014479702741784645197204322738069688265998498737259928041936746222931768509689209598058037636061551354242510162758011956059070727939852701505292181181408790814618327214011858912309538878395043273408338646016299100722670011608897731173473155489824355037265322136371330720153058002391105240667498974918821091964352574229667599853489780819621411710976532020894330737560017775909363308128776022613871455883754542208422582269782999220376243351318199279062426461384498997969920690630442288572585622240036622568789547642001111951126267010425338327686136045030444289755497547268491711923121555422907293537092357402283902245055567711872595329672961296607461520612438611325986670856858582997385458819498124996594206039531712535772600400658024565653160510692965212541189985582858748540071295762310106041914631691165591151201028117741418998357291526277848618213604838726434564162721323860635153304931332002645019830287280414565111184356012991070976601681009445088549377765471877640523689239802487446891744779013411945183360245370878488693369567938708903471992010357568053835781423123826308582290146768035616742082974031104412401927437237352600532317279855743513667118224631589227408259120550342843043655166818070607919194531587557584183438508456849463714843196854400134925958252083504830079585217219342515446055333351316601288343026230808939973214717389286282523994389146081397843291738677386270801696898464934505326356659161647125794234326666117565352825236031526145013538155292366770827052548346290273530548910323118962964272357724287153007460950811667833834606100376328043374888811325943842281196360707999401574148772263520700982742770650912222601871808594419682921374368236434703343498792963290153223670327880897629790176581592695616672024185867718902854735470158947820361442953717100774570366099938888481066109686430603500627799558796371270812911694499223274586813804110277621659852905724670975447442678928575097193155159671798241241079315328829316236737575678404133069200088134297754978288195334051699955068522568725109163523383594235364851453176157614558127756728186558889748452655997650293074822961038238764056209149590696100638313556931108459663540311248503814259045998580444928877579126392411121912377781576880141739555698239475328180449821860950401827481812878055776312067108531866060143421254999636127971256513617288057639998659704581760119342866388402837071461224594206304111784717493976945020096532242009341373480825010895820939705626012052936128109805407030580284702102510238436297309817216523932539843929780080676821044482492419972338405811169329630495524432709764970640428024067400379862694243709254737164004618198339491452815144505382968503430085077712472310561085395780781270921967063395488215934614457992876)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [37192869922289237245604,37192617700917553020582,10385792154261403776670171677900542,419648862546281633528567425898152835717943276286284598068937899990,10151980874821166886933178992676387484383743624006869827553,3723878398533872701730648801251,308309292032646041974292453,2786651539808753125865855307815480659278249542962547134870345648226071320751128553,1039000259076938047284999190697280821973636233077522271552859991475027813850230279160635736063]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1473603529687009155248076798274642693112094490445241444536488239684777891520626475294287047913949896035404460674737787304348607771867279051413765473621283732030339429832728262163020410958480603797355640713994713628905782844782182955033266794618255623078663400632782367362921904233530585390566312716418292051616348401306128341513006130973963747686661577620235222750512353058480776239713159685634091160426515652017915505323119056009516857232407365860641768846734229828982467017151403522152845361680749069515546245005608222100489020556495883230293482799886946459343921052946757432507487677673613515223299656468996959388950373299451992356633813727549565561000493334075886699715815430723520737479201037389560862149519416764686907539152396874204096887481687775138893673050128536567045251893797130819381135276179247317049971089009122097170667678358134665899866975517688858898199985880483055563225247609466592931193656543125570914464052889140942661306919659958545707749389058795399600485097300723043739981935303705967393329526829629306945194792829896762136868691665435919033259354619316686684075956856822750088875161814040518200317709533469244147469125530414590923157190071066342331280566198051173085124858680973442833864420865467126348340831055638917034471692293404654285998944705745979161851605212760244544839674487580375179474923725634173055604009010592441450444648185644151836145308249912837080444516799683409969266406408139290785462197340442057937329037964378003008783429342968100698186736661071588499364503288398681789533651605961067832804873863844018100566787463238331158384489111035091103269167704883208074816627151262609174951691868833753936159177298636396743577104680249225239237650037578979542855531120211118569509069412879556438735287574675315263667214616184088476949255922578770503120452329573694948753688509373782058426783043304535501092777472057094450741261218438722917822651388394871217120512890719971663348782923808999660368224269732832647855008772354715653366153467101665866063815256178036582342138026491869257057021813239306679807708792464044394863362528031473260910234271451492858321606565689292426564486039052609657397005927161026908771148980020262499854651565861852608003723436595003483605801223463592297794929190666274409066474137571120306380214634270861180813385107223176708461280200770033798557182845322377714530749330328771580756044635875364639475463448260676293554504809120779973095830759587726037666648914563762466251726038890720687455416237883098522781429280202241506306170233859931736869431541780618644232719675104143614217783185145979704829138252876439921412685129812781134370367819344567931771233201527660116590388372252763502829155173006488042104670673644870067253974157644023151869962656843776177139809961354914879259113216133851663175846207162732)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [4594096082679316483,33208084960996975362181,1889944935995297201709731318728335147908213773303171932236643614495187274037608612,35569466310229545762981,28162158444377326945432677787145343889646187433124567365044718324622442804,28162158444377326773706364012819122248346315556952244077944632393979019707,230704402043743882593034504318981019167412844694793128782541823034127857107421,93547479497851587666353536035258180382998642967014,571201628446688914801186442733713633090678262653805641338557323172427285157072388600008778307852093211135]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 218676607979587815352062965217826502163447432512793008358667758605808464245491995933988241166955714884146674108357669774538597108093270623374496072855468271527168885863996226148831935667025901764644494824890347930520037337468328009482439369310098091749426226163545920215798630275425757737424949151031611758642888694232711313245567588265093567564024023882932435113166747852575000462202409879158614040190864039698356760763156452059909979940560895979839067107324211893610010619955533138693614025319984601792555122994880204451467918964555549336680366330860781517023007415562989642071815671102035663429642852527984540437947707286644967755388205595325550969495013751507597363374230226644751941610773643216792156612580637130338604733509815228614863068985049694401775281406881800699339045689214929230472381776201322880060024117596319346969277461268646907428216953318386050683980168099513190640197423025135967561736185614434191192685153172381269080295731032796944272663769487044568700974946093271633646207679958454645746011183948144258139528113975614198529555937462586140708780137844877274217196466535195194797350789521169855532507312873580931707474483017824830897648857992359910413702589343333288400483514771523940974964187418596399458994255105305878518311041295331773970739241521741604234924349935981353787738173706686969417306842799684624158286339247357946133225224224361722812266849606358036835602557998538902025981434989105868324337059412952883264248148358007405860176944679994092046004585643609243020217650328144100051084078037548870420921959657316958160926005409781418412404353104798490485406244200705343030011138710356279759611417579503048132818134150273990546882002477935951242224946179723176558842367991093464781778480286601699732692304333374637202339247026862892014342292338956727442551070443466567553162226103301968923426421325719814428747763973979330086036950408926927446210324317392383011253647630688562224038830652583322690861923907610111422902837544711901584709118775442770562340210284959400419378804008401853670382404997034837559308730240638814684095111537079346775222334324941257499473816665736287428082124127217071221716728850290387769586699762703741575126568177927317747815118611145114566185963985690513472910912244119531547459299575462406120236960069213910477257282324070886851642959944475477676047778250752178660465278150281384681652886805164245184473489817051021095778825917398804347082994963810192446195794699187712001388927441753705775147040940410962341212508358585332504772748504263163286971085816998190411879877272698213707584660722812713804120288954822780823233136141233066047141613468155535928807297567610686371675082120001425045952322275211685890745823734814966857580052706327027714543127704991328889110897160635465891464729242842794326769)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3437763481979654147180952638283584258506789076786666878929532824732192,4594096082679317025,236971303337042981392007714,30506893262560675186564740404757028,1181545458683631829659652038791913268494885,35434119718,464029343236647,464016995140136,36011575443127452582443,295006827147071980487459373,3909313615108522544,3909335605877948979,3909313611885724214,295010368921859365391843897,3909388382436475452,3909388382434509375,3909388385120895554,481642735682115,3909335605878342214,4017487970317320776,2720464469087765067,543190959211085,3909313615106949711,3909335605876376146,3549128999011893844,3693384937729835605,30108635455094245343831,3909557724138586712,30108635386924524421723,3549129003307254365,4103794495912322346569370000228725171992248927,3693384928871465569,327677014590051,48599033235748434352619090057816639128731749302886,538792912634472,538787543925354,464029343171179,538793987555948,4197618765568033391,2416732202847744535641564791410,4197618765567115893,3332927621004280438,3333035391398331000,3909388381899211385,3909388382436082299,3909388378676413053,295010370038993982719672958,295010370147111172987044479,261158675986180504375542400,309521317409705596817261185,538793986900611,3549056431244460678,4269685152475923081,538792913158795,4269863279803908749,4269929250501575311,4269685155698983570,4197601170159846037,19797929617176841428231210399318680,4197618762345890459,3404994012745974430,551988125057696,309521021829217316309451427,309521021829358071515529892,393660598141605,2792522055609631399,3404848873453011625,3404862071351165612,3404848875600495279,3404994012746760881,26861179837974454256308,26861179837989486838455,340889142706872,464034445017785,3296967015183106747,3188794843964261053,14929438182671795784527610983105216,3404994014356587203,4629973125887443654,3404994014357373641,4629964329794421452,4629973128034927310,227298716170479831587111634,2900529283439936213,2900529283439543000,4630107279459369689,1584749446703605406305039696605,2900458905031951072,3332927624225506018,3332804475701969635,3404862067592544997,3188689285478367975,2436561009454662877050690355945,3404862069740028652,3333066162691523310,2416674169685748197033971172081,3333066177724302067,3333066162690605813,3332927624226423544,26946952265777174238354315432525230910117360433447510146276189135482503934,26612115992504192394536138495116032,4629977526081438467,3404862071350641414,3404994014357570313,3404862071351427852,4629977527156753167,4629977527157015313,4629977526083011348,4629977526082487063,4629977527155180314,4629977527156228893,4629977523933954847,4629977523935003425,543192569824034,543192570938147,551988661928741,543220756857638,3441027209423045417,222465965343991384744149802,261155133346521670568657707,295005647204031185825710892,295005647204097173703246637,27747218096864454394670,295005056800169633320157999,130083280787847178787715108692435880935307416847154,37783111678449780802355,309521317409705588227326772,229723652944902799149253429,20771604159083880686265386021045048,309517479982482315373724473,309521907705524752689808186,309521907705524744099873595,309517775202462693835424572,309517775202445088764478269,309517775130387494726550334,37783219778036588036927,309521317301597208548688704,309521907741557939702285121,309521907741557948292219714,309513052187373504032686915,309513052259448690256659268,309513052259448694551626565,309513052259431098070614854,309512757039468324679861063,3404994008987878218,3404994011135361868,3405128185109562189,3405128180814594894,3441165773926581071,3404835679313478482,3404848875601019732,3441165776610739029,265991427100947726281360214,212794558642941571084338007,265991427100947728428843864,251482546378114711788471129,262354761052225871796814686,34831632582670418068319,19797929663126354065530604550767457,30108635455098540704611,267204780931709796950393702,267204780931648221076177769,30108635455098540311403,552017923556204,552013628588909,552013628654446,552017923621743,552017921393520,285334240503034159461450609,4269929250501968754,4269929247278515060,4269929250499740534,4269929247280350072,516831403197305,4305958048057803643,4233759698275681148,4269658764196856703,4630221644776752000,4269863279804302210,4269685155697148804,4269924872050852741,4269863276582683527,4269863279802073993,4269863276580848523,286545526587043738820199311,4269924866682536848,4630226047117837201,286549955228785299640730516,4269775323435254677,286549955228785302861955992,286549955228758911361663899,4305962459794523036,3188794838594634655,2540322667446682528,3693261792425296801,3188794843963343779,2179001769039697793960267760550,2468265085219914664,3765255598414250923,3765220414042162093,2900529273775866799,3765255604856701874,2139341748600321390945778549686,3693261764239573944,2900458905031689147,24794892168196845519806,24794892297952102761408,24794892297952102499266,24795396701117885367236,24795396701117885105094,24795396701105000203208,24795396632935279281099,223678138114639618760295374,223678138114762767283831761,223678138114762767284749268,281713661005989281802798039,280502669871779273676964824,309520136601859309996360665,251482546378114710714729434,2540322671742043099,3693261792425690076,20810305314711457547232,30107626648766975493090,3981522957050463203,2540126954376938470,30107626648766975099880,135596509685301224903184765609305326572,223678138114762764062606319,280502669871783687829603312,280501489100014571170841585,297427631382417280946881522,297428516826132819005359091,3981663682461058037,3981663689977644023,3981663682459223033,3981663689977250811,3981663689975415805,481642735617022,3945564532533773311]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 98179336847862354261343197058338422859994243429911036173784283708797857453216573762353128961371537989890091991059791596592904665785959936289806564719329546575525998071936660398201619177737626909895805669515765527260832369621389447517075385521255218385583745013828198284630570409412215449477007309476337684432930076975418390272189439285006121414407147424373070498035327538698614370312308622186857860902288776603142321520891760483455478837900051475875555626851350505672562397120208258411565488198356259161961867426162832634249223816793789318167135769056785565701467103799843840609644272530208570094077921635789032212442272975878767888597708718170839677728607000400801698873088021667923986076429496839027527263172507732739119559010097398464648089394036987578267541289633225219299405614574399326921110304363446699629787451787697455935611235864080142650836829129951237641147039193798557926419291578979219029196695676581753687866405333196329279102705213654349841115950009319786696036611165299928460966307673103336245898966087699113847570855951041065654764576324437779890563402238751160831137589131248959003826353651625021948165779425868251079995405585523870010681800831861564075264950536628173548466738663642971325475738739908377737548670797135715560120731411704920948587380189471763380809532633674124827677980739296828534090189771034069154826821064884784360832608510647014666421022521909285882779465380808238371597214118348349922682973881137350499971986941016592665147959288881860120544918350491042664245031042375056619293214471958980335081351401310240725990437920132795754656601515796937323150604224790760375925107426004248989434330454560197516955198547890456448843410709812720533760226502462742029785547509765610628090849909284571932003275731877681274824795962840475863292352026192455883687776817934038214995047401222061398410094215999595487852609263050972625588451707325273000212054333943611126562418918949900621956201844050443952436975906017968981649116797514637441343726744860919612544963295032787795963465343699092017298597961667971679869053927483660957684704337897300381807598571040124236856461844222739584117168846990731548492666380977640907701280882456756467212083785118616810301842705185751598580384148827324255560437953971052421548795348916125939192009103310549184343985572906062451017050651904535285756624516480583646013249712967036022675628851218289785343726547164631630254946346316878022549758300753589569860621409533356986674926191753028541916455582585357064993040153073413316633048674758714950398480674175020195476470553067494096444465038633572055521256851031579927471368941176741718600102769496100088584470573401523662757885619875804380265465239733146229589925988606601917882338744375835214894573857761279919336467367001740603593189476416773199258164630287834773081886219538317658320488606925285325739371983214815901592983005037519433101749338353552247931920334402799445800538129005363795760828450582527959694321302644737950901099986586748002582565844897321620102274463480676371889635479124316821001380683413747962680731166710751957664989678280698887823048260204149657885902013116620254796702674886288438068972027261289363049040073475015097545927902607489283015066745936632388830355850188107969730380558317306497843193359913351429442070595595389001967577669832945563598911054755137350584084532305818281783255340318913230642809185752097649446590195533578209374693354946906438333100997463104634935567247429570893607167406670021015346182481149823922712267978360210765296798280473584300067832982113711735633424587345302884472902543534541633863117853790762455041883694827555139935287652274269110956597819754169470467629213665095031300772426695107542906966715338233640972838850833905661562124)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3945494137751356416,3945494157616563202,4017692479480087556,4017692487533478918,4017692487533151240,227304030166014491901707273,4143749286165005323,4143764709392565260,4215875087505736717,34386910944130993800209,214005550966207418919863316,214005550966101865803596823,33945342142012089975833,230931693140550127528690716,3711348761387058205,288967807336567059718849566,269622632606906276981490721,309520136673969689182356514,309520136673916904034288675,302267762383909433500451876,3134819809297482790,2416686261009979831313793172520,2416695927988831702742238643241,1916593254474117787731016725012141701088299,32173914188796843181102,267204780931709796948558897,22286062947366245024821,19797870205722967851824703669191735,30506893262559937046592414670406713,262354761052225875018040382,262351219097215336421573699,538793986376772,3981454772028720198,3981632903649838152,4629973128036500555,4630239236962796620,3981454775249945677,3981454775251780688,538793985328209,262354761052225875019613270,262354761052221473750303835,262354760872077488655484000,538792911586402,538783247909987,327677015376997,327677014459495,327661982073961,340888605836394,3981659298641626219,3981632903651673197,3981393199377564783,3981659301863244912,4630186457182520433,4630186459330004082,3981632903652066420,3981632896133645430,4017696910007616631,3981632896135480441,3981659311526528122,4630186444297618555,3909584125302162556,3909309213839213695,30506893262559937262784987995096193,3909584115639272578,3909335605341078661,3909388385120830600,3909388385120437387,3909388381897639054,3981659314748146831,4629946733313410194,4629973121592476820,4629977519638987927,4629964329795470490,4629964325499454621,4629973125888492704,4629973128035976353,3909335605339505827,3909335602118280357,3909388385118864552,4630177648204596393,3765255604858537132,3765464512067814574,3765460114021303472,4017688098882208945,3765460118317057203,4197726519855432885,4197862859297277111,4269924863460918456,4197862857149400250,4197862853927257276,4197726517707556030,4197832090420266175,4197832096861144256,4197832094176789697,4197862857148482755,4197862859295966405,4197726519854122183,4197788097068680392,4197788104585790665,4305953663701501130,4450068853925102795,543207871759564,543207871956173,543220755547342,543220756661455,194651372802360576362464468,3981536154948093141,310712679712929322119513306,269622631183768794732414174,3909531332636329183,3909531339078780128,3441165780369032417,3333066177723909347,3333035376365028581,3333035391398724839,3333035376365946089,3405128181887943914,4630107283754337515,265991427100934532141827308,265991426992848141084935405,285334240503047353600984302,285334240394947768404559087,3405110588628550896,2900529273776129265,2900529283439805682,3333052994590622963,2900379739120747766,2900529272702125305,2900458903957947644,3441156977833559293,3296967015181075711,3296967002833044737,2468265085220177154,2468130931916424453,3333066177722991879,3693384924576105737,393660597945610,402469307434251,402469307630860,309520136673969680592422157,287759176700890805498823950,309519841453954130643535119,4089701713528898832,508035310175505,3765460118314435859,37783183744840985625876,3188911412866336021,2972668238117618966,3044796222642996503,3044796200899724568,2972668251002783002,3044796222643258651,3044796213784888605,2972595670350185759,4215751927169205536,288967807336567059718391073,3333066159469380899,3333035373143803172,252695900208841591641130279,3044734633616622889,3188920201175385387,3044734620731458861,3188920201174730031,3188920188288910641,3188920182920201523,3765464516362782005,3765464505623528759,3765464516363568441,4197814496086476090,4305900887143367995,3765464516360947005,4269872090124404030,4630226039601644863,4305953672291435840,4017688111767110977,4305962468384458050,4017666091201021252,4017688109082428741,4017648513778926918,4017666099254084936,4017666099254412618,4522139652303308107,4630226043360200012,3585298547746293069,144901349133823219849134191889670358353,3441156982128526674,3188933382428443988,3188933382429361494,3441152570391610712,3441152570391807322,3441152553748612444,3729418120178451806,4161763684406019424,35274102256442300450145,3441134978205762915,4305931677227500900,3441126189897172325,3441134961562568039,4305949251964781929,4305958076243985770,4305826106662471019,4305896488559986028,4305896475406648686,4305949273708053871,215211524550189711525496179,253896560878381844193461620,1584734937823747352389596235128,2436561007091750084027724612988,297427630913880183925654910,288960574339203587943449986,1862017788374426322114429470085,309521021829217317921047944,2139411874859382312565744092554,2535586537648440792181857600909,2188929472002606168336065119631,227302258882196275537266066,261155132968157723046757779,279293744088092273029694869,34388009956585591948695,19797097653767791632988659221415321,20284826289905448847676945359848859,222468621639056402794038686,227299897410698060177753506,227304324917506126621853093,253896560878381844193494440,261153657138559822728283564,309521022027578026697704878,297429992673582371053258161,19960169120815644304629995424499125,170155463524823686767427400600671012281,215210638998255837792585149,222468621639056406016050624,2139341748600753815682359772612,261155132806010540784633288,2139339328978659500904604517836,261148049256180663871882704,280502668286327467560158676,23761730499256014095829,166828499292906827820227497280958907862,2792522055609632216,2060181287704068120257170523610,155969288980203687767852509,261158970233207414619784672,295012731600467404611929570,2416724939404651450613618492900,227305210361248067991782887,261149820359863701973779947,261156904197888751336834542,14929438187508089520926071361914353,2179035627817570763241108293108,2535596211121753634608466642423,1393962747637560196879402538445858148468218,733358141690244288478858407331243936213365148395095549,89521257530547398171416032308236982295380301039103]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 146369071901385407065224336530885043473459661707666847544457807607157527161457014135901830617635788605478588456131283284450115386985100697488359768943641196361155480942773896283610582422444455234069621773672550384796993604319094813942998635086058874917099010605380413383438220864399350601878936961229098309231778658448936120893073694120622758854821304543017969200666072462327182168872104673024949472105064622645733193379240836604154906676520539834645376180290472140575744904724432732779265122847364694604715399398416788719674414805218018812544120698121729229197687050881956906568531370904555627039931193328376781340602391166829757958195145217766948430849578102766617820837693132206746918003380333288351331065816334437945447961188544536310343370644081382699360794370787832452194640117077029805769369751333076753330959345213648737485885125748143868240810805114135280433802916620652160564400772051156724451659418689384248493660407097480546645687133798155733204051978782547558416132248445485357591064366728527935938405217075591443773661902357915777645414127800548254062695344903463791243521266062640150414980933604636408758537108991564342925237428361048376764473405443347420363682712692200485146162013771016117196481224730748990716736153404044784014266067851332340085267895837928575037635154007947315427586573022530638535853737034769811129544483568700304666659966971346124458438170495659680407601340030470570626889596706489395495431366514201118669654635831187724065425062547708076308944675745526856305447689986751379800284249886494785641780021240173310224044066371801019677090273421639396275125988256851729200438088284047294323916598960751435340336972225262827540956872213513861932623003517371864778189559029064694660718604554636819850152750292982144222165431804570257171866770058129312514700549448086776828655886564394191504815326782246067589919210714467810285606105183998451147678152839074702283635820490089197197464640621612994292565250527738403012106126533781419134824353549459289995486766568863070415456709446143043542850314360959142912737675983463196455826576137260111245459172505592210526269614404314666999015140701499721460928936028516030306724646852797961520862525339469102519622161058725983634800182526157051443979837683855809662750715324341766181727149346145247788783859683305978559036114157868747537374639672197202446911373886040907763986426993717072616531142051095466626876445287372837484525702320672729368492606196299346644082639950982971826443756461951389205748830845110203202828534244883284321351540314330742148824142984437451623894345643128183648171517196365557687436227485436442035916810132022867260430368068283494228124236064439625847966088205773857102293871961604650086020179303712880051371516138284328643371169835693723326002964102143562375037587023604363157568543101679933387761482582605779052500789949781885308000229328509746472416383500836627988486323692689415362593252927924801186251818573550508501249130640643176634785327220590301094032009623652627206552295650436079936175633551165806793351756399616685285855884262740683317373928230538990566867493114572409476164508747267267512455596129084170409232036203996645432934856042056395042928923335069974633743250157523439233313960122057438731872285442397860517830760251268298508816981127739487774905953169678125415857650609453463510084834080640433320645918077280636181849248715257737661978200172394926715524061098353598660238390627302861371830862683374854289234227878930369864705154463507283588205751627396307491039993757067737162183649795403191508423631561418952222904482032540915171619018054193968414198975615348873730698303713776573254849913449006001481666727357025735504185573177667767039935562215581280343238708960966472497533475947840208631798616350549361164843258235590654120803024628352509)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [19878029173412437942420289149650432,295009779653006064391702018,355454296696336113811363042333094430103564564005814419897333466629,3195117361474314501264376862235790260979338013191994140215743904892423,267204928253599367701546506,11017771450274985278380591025676108563549439501,9946829340583293374601628581288711298145207823,32470161141624292918801,295010370038774063212283412,19797810808792143845019493331158551,170159033932141251440337205470414128666,28041321078955369514526,287757109908769475543451169,20771623968550035493797628031813155,2535598631334360073257549317669,2535603468218824695829374125606,20771663611648611601989458031822376,4610297361127876875264125051757022321391157446140599322159,3114405127674107891740769392948395734864376407539535431220,261146573588835516111668793,193440528647535644902180414,170161468177813165923924059079623657026,1393954106114065040293544507804626042177094,2367204931050850553443844572743,35273904049691459274312,481942227472696063399655954559379803220774033384326730,3441027209423046220,295010370146974803480036944,1897363773435877300370821424390832311795065321892808084229829836986140165583291986,2535603468218752640433017275987,6277850110828690433699075037393116337434977442547296257624,34536322565486465271386,34536232504485276042844,297429992673586770173773407,709457110850014017378176800633736704932205871294465647,34977260795473318561393,1290433157317732867077861960576318361454195,2178967919116730649118830904951,4522067079435601528,34684058707055683257980,2179035627816958242905461048964,2535552680641041085551486453384,309520136169463166354867849,2139382852079341359376980788876,265991427100947724402312845,2535567196014765604528758212241,1393962748205616195613820747478534190679701,4449939106989622934,265990098719082874792461979,20771623995146403237001125813044894,20771663582629964478425108410549920,309521021757291681923483297,2535603467923100116571523139236,295005055701117575633979052,35124870803259837335216,2198842661361722366229431207604,20771604179638571621174652308571831,309517479477901026290976444,2535523666421370264075031692992,295012729672812405223933639,309517479982480116350469832,33617214063853849980330754336875693155364735928009,4269801719767418570,35273453658931121899212,2535588959633141468272687072977,309516888839801699788670676,3451228627691291659846394826905560980565033689902312489470344254867159,646556636445887299702286887084391877860352481544488666,340163116565237535309047793333510188144026879249987544345830292118563273164508,20365975776477002337445484609947359,2069015164136825735363048723402710308243168,34683860315545277482723,32617572777710674953958,355454296009766129016895767048254339479203817119211889082142967529,3441027209423046379,33945288105411483813613,3441027209423046383,355454296009766135959028544370043200946706772521556232447822546716,77098315163701041257590944295784158012022433892125,332092513109790,83085188219319142924822189584050439976,287123064924724094276169424281807767339,233958488471912458624851263858265835310,20771544757314549063708646326683439,281706577618392367849555760,2535598631332954802822607357746,3723878399419406515654096602931,2297877871589615669211180844852,3367337155829680722555200915254,2060125674460034647933258843961,2535530923371389792445954541370,170160575652757818778642468789777221436,5575845147446642798244845095272027204404791103,36454964027177931065168,766323777662349509022188151624091960906973532580759393,127328105911149186389818590449029995229265806239948560294719967669216286531391652607969173,613631927560096718760994275172959453993541433387763608,28558900489821163078004112812984217,1198452906013359217077702772642,28558900489821163078004112812984227,1203363411144443282389293368076417704150953,227302996751809671010338731,218871391636303471371995926176135130551756270541039839252694288346,1290497630311729273332489204810577959864288,199038416323719901323058653691517857018539297086331498868305184112199087212524,2979363742239835267339719851098269967717047509268685389180742480283647]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 20637535293181906707303260235203838305286800084975131076349295543462910636150838526987739816180373992783316753559782270384667986914494313950457926785082534432003739094971212842050177489119180122526444869439298122373782665000775604180612013664318621627932348554093787016527308562295960584561499857630362751507033875266378606205870005322866902949315320830914823496910887899117470080375349668352870141321788256099200634671176335872830755204128855675412896051806815187162434635327878845291180919756809918224346391863153900161965095618356635971395323446269071888068038924698526608580089377174476162285398325758449228341457244787409202364452747324441585461783519691680309271812719839422861222662060391110326999479943601713999945304729150868678198842908161817444032458606818494588799635264559418485153124414333510790319334573677657022432102579950705991501203986401686880853303197368420358116854349946020304567253034877786595420606558274566605893614367947383335169337281462251166425843367276913574009656779724970599530246279290890078247812224739447189635141819512196518684572409814520631255808020354626569800004625888805561740016575294294081423373042308398189334799958990444079286012476726498729596846254900281710278496765533120964073501400895855144312279766358472493368355684104368680338057516487909340620683160642758974541381370769082956427905539159683611204379117273821064604298255613592028223048185981409024220748506904716420628844205533612246821181777799866490750408424734667351064612740965917940611941029757619864806864409319748545188648596257538874065830428886807116833575555178822112388658599629146708536852416331895595768255044817623054650636920873018114077495507200977989993320696988542115394146340308041990843244399936641971040169812152487414631905439720521330836001535335240071217853341343579155254038664426217549531822571459169605209875287418523199051031387699872319313196331096478653242487791431743424069133431098673735898494427255825102151641315708755050079478782936835468151594095294240517513590976045198596127671606862238437216039397145205564677608706996180451887051571986001098882514846153197479860272421282926646893063729775427915869427005476180529144244220737553576935022048716399842253025723098576615467732434991513765535189057712117007610635875587418898915787950093865039833200554717625395977224669817026473688605479720457964029140873019104582029383380674582325693407328107810057590844572012765758368923613076658596488668579539845427404057203832207901975457768483201378872581931576827162008346396216578643302238044868375267152185617927611738196170199006283566724342682418682311828030076553015111911949775024678402993638961850685509358138052494862111707308952815124869595181326825783517661981134271706967936632367344271079144895412356262386302895468606296948375844289391300288991513478304281450604728557121297438660120619520875576871217695168683230123881088959734074665411304320236335086536601805411957874334924425486621852484504064483586869948397824840655507146296087222247955536662876630995873927799789558871438567774481581564200591803850503393559171428952778364641991880047500907710503231530109172105766838330644967714984045233438049590998581024920278829896702)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [8631781203356565153937626084782490309680453157890682308643,3723878398829110705291095984166,421287335915909808588854786220149999753107112686852586446720124975,2535530924107241687664913041488,1257898213499792208667982186716,275393679201941941765737256777671693925187706155550941,295012730825764712262682847,20771663611646397596335467165927648,253228318989209752806616308317693298918,229723652836768020453738727,227304325025605711818475752,1465880603761299216141966264554,2265004514635143648297930482963120938240239,696981374183962498649080618253984299862264,2436553755900015486608018262287,11419184925000570179506708031067646754269448531,1725642293248564975935051589934581582421510865756929099600561583835628,335712661284277749999290221437643690901360826048483287091359894002,295000774993570393043651062,2149291208982562845188321855992,766336931712368722747204716308551730102024363327244799]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 11588767309051529097745040187310374448373886972909888359080840342735834153482353197836888834767198830475467601557926212733190011023507146146336759521033525212926025416711377593550581248142259440782017483759317770384801611232845757470425679735983884004461998612394871784347408623718592293050155835969508556795507127184610813932039148053655206767292875576927779263088521209380997560508149507447154070756840277252480738672840562131892271745214917609302738906028127119422557847925503583973140808291362407674260064211532822299207522401820148513894783626102262933748158206269038122080719706862431797431189697742580644477088963471657754708054272423321318182807820733168678681905378499682684630769272837415027886295070792260909643444062712998262684790312320150708300640263149509801433236086233153309881883800066410672628021321785191140772570648154809227375604090676007030464133068637518168948254382149756769892521403153518546063054964195469932752545074030820666448889096023111309453155841478598827253041731696878125729836839417034401176708601310662466755017934264692213655887091399331436870083175980466756492782508825186551057048209415469273029075562051740166642914014781616548249994707722737582994627457845994338882323250376257525536208406670931568992440887915344668285994617502733881360777166851366273609903938173535280770212390948470678981023671671838242816175783232843274770990228742631902177396251652362140403101505785401819854088379597347602226993677597338567055013928998856630379014211276335474292029686975818701604955935258274770863723237246563870052587621412835355914830652097285986384698849194384254185216357937798186686047249365346437894987154493030453094078616364174710840998989052671186446233546009569982740829166069685141707941439754714017639568194150437102532796878295568868631900896125917031145349001225799604091052374637777791033297952787616923781119876777207886949786858954838815286166456801635139399551715713605064240486398279350565390230854451572815759049289423315552807401273856599893544460553938944981693315045368132167826448734380560984864136809607072493359777081495596330207159635196668091929800459084846591436732035439689107777906740651544483578331522372262870375087797161527605698334411621698339782052090850075659422504608308282171092598462143494551353597086935625229996327101938413218161121583537348634020863419698859458050236390536502488819341486774773636875181224304339201104102495474058681333594980410956595022765095771536304104584322433564871100930052151255830868792405270471275092492410300031746387018193093946478610549018579526996425406931095684842808730687610943058339284665385866470448892171963627828803013557878398268356141355017084879754302363232119563860872379642509081634230829369298261421832978751136132784890445668390140494378756842144069767652558159173657288573080708892430273033548908546890797421799520174808250)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2535586537500866839592181189140,696978714916476474264982386881187235285527,18481258878321093253217505550495610780731128263327011951757853,3496068412215102958068530694687,85080896402660028639841881043818793506,114633656867,113022585380,85080409446566175342656931329540639271,2476175091301586310109243394600,3733781915305984538622388881962,309521907561303985727097387,3397062224620361103849827093050,4149692291362706362119788448367,261155131941134673973365423,3496253383621626832231899876051,696982703249649489134168797501668012837591,250273620558495683493514039,309521906696472113339321272,29731394652151641283244664920474566389478157558843781142924219,204061046366707870320335575336587609691176571732755761969641180126,19482031767178800024548,227297536119247087384546278,282921259344760264836664295,28558900489821163078034912023923688,77377746213712751279852526,16771336503528364846031643914741271408909503475,4103794495912322346569370000228725171992251380,1631236405785932742884536564172095194901103880267065284212427648814075,287376532196864674686853163869724845645122547116264444,45718893443439969895253433061817061021331190983289665744088484470877211647]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 4449586500190244213761165358874992133449827777933127121452681999458935355227590672934233352856663369191560512252391929144488588660333612525104800242593980727795222826078650667028389528795813931814680934652996114125095509646915528508242110945095400142317715109394872529191303115982669337257535156203125447132045519445831050107802471375098685972862309242442773799537248783323524164045261373485047577262954035487398664029803925896045161187939528407986452938721219384970472566068299290471789885894136217966040718569663922249183233886455766299371377270365593801052902245105381249839552839836400176214177131948911055628994054118994332783896189735244330265409884271441676774468899044324617858570345156935116331169694309506429132000209104577975382581393575051898629318826376547468763365832520844790526499421213220913576922390345814501753407556405946230931387114009986827006869767167749858052536967892391273711007041502229132745309989357090747553897190597633178062372577836071212477173412555381864882657383822972137293555283956232554360028642781877719184961883130658960166251961582799221713636830362280277733691549773795404329566548768176205140349719878386387928744805843287858009165238785260047992242451323084672332010676866097851510888204079014648513367047150940853334640187743652906125547984931571258863354596389183024129538657616392421172505172645388319616431999660949300480899485571016380776965423857378702271891117739666855219264634046491652692218391008480308935118822731790427952523016962363507701930775505182914101180167246131434768696505646889739203705726046400924857050237499377033235039331085398250751197115454324797544270836317412440654497340769540922862405559655978255073840154060105922201740227295845365252430506866320725284409021979064540269382247125404840198717964050480658654993350932422142896164804649325985147549336634588502946356679727226615499987612838316969172913669197179391604119604522735029152960847100539133472638470799636528383007786701788277380486910173217769610735528736185167715441222164530613143924857815683625545161147092648154693786826415557538426252773753684357906093037106627295559073308892135086376731610821446740764310891890205610228286403529982511673809963264829669297780499696014776765209144029792169577710110778169305526522410166256255349645044684110008250004049273592501896656664451816229207662791356228245095199247535864713243250953304574085153293989412265886025654017415148164813973886250736461522666635443585268557804480656010942448871457697450287529025374343036918059022797694660456927502228624698732880578396174331457218323252910556860308854941295793215164790670507233369488492284880696392635132301908071246553886890304573356551436205879659023316266377805455536041610962348683561698248828961699623030235707121102581644504335834685058288291928185194218954872184452600320491224295825972924870552049908277102028181638981527746102496183467625249035313894421027577665345265681995038648577773043263441703472752061985434401166816262396875809822621)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1698674119862881410910141514928320824596936274411064232243069484158018,28558900489821163023960917284539459,1862077030608663110708699843655,295009779274655323624328264,261155132914114527249058891,297427630913871382464187469,1739122272207208109409323639030649334383404712290812240212420148481163,3783299521305122719465619836044,27155877354625513442448,18481258878321093119396699476147073317324394191858914413661332,33913100087572523981766689873874070,85080733846266708632088552369308716191,1862084287411306759111644630177,14136461674526195483693057264662790415881945330810651992540348635899382949,2060145019929407421476946594982,80427056746302973590760540080161868977,1228152585295323912352819629239,27748544975168081707646068865158346,8251972706159904779941908111781124901233642700,27747218061667197406510,20770772142470139824442782507388283,288959394504172196780887420,2367161405736433252528250473853,766334008129285576809480287614196562318130034286054791,287376532241487944484787674625025806895463170256194970,30506011840789780536712614140759452,25513108651355119226546374460548193935018487841861666446298596,18012364437589522808855196717829606,309521317247553995839917544,1393963412008169172878099115097922611334636,1247978973460108983199693950457,658863765047480833564429114803056401862139,2070073923553399467178153266684,1393960753227342081122264054382138370182655]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2337841036719980581748304130027461970110942498337172615182172219753792720891688645908910794910844447518236722589284463858239403830657781874359663014112269355628423595494955817534591593973154572981756800090362996576060603074649496531637637632220425105044778393284689459643386679314952768550468478397736519074945230889117977851712301138817184635930394920796454547240486330420498375302815680254418018031378325313779432664901237134583069552421614209591841195743546525939895568700127943006090368663346255327599671675250606325125277834255285126023274700800757252113284818401797907870116454572133497406259612188954057360959095997552529329806825288467571327440485670930764962091053981961798543579984450098688772993121336686599332059066462401636235578690412336131786703596688819613188035722608623250110806248078884181961598409832483647684380575811087477025551996447862000347795933738185117173580751283823116343421481795465196006799835188072173165860771165008985992640447105091492941994544046014922498832072180475454611548775691058125142092596566966298807559353369061833342655056867405424729150688769505323766593384762728095382559827755713367145670219527080597428061994733957463801338179460897536795130189591931585703252127879729924392526623939873311240635449847063428000234450142276803030613632800121445422338656188697938633919641447182308754391066435186981971377313164417539909077059377715682998365649276351382614816456793962682304164719598991044071262379399564365019872506815450645959407199508778524725500033761812384697392076284325759355537079883430634676580084330820623321884943622821969405243838447545060062492032305978988684700197484863639066578206332962909475844205096870794547823647894021694323386809906496810285267399891263356722351885010554649270309673314286952226071854566456549169474950347881366533140810061256622423699355522899250347902995977404712688885332919665488893733687457145196387816628496858257848395141914399336713751621687808804909607478850969423079399585790753297039765373077111638081241213224056351876555298661338184776631666469531739485501159312228752639116722382904163518727407558528153843046838600013622741664370315710243588377576170732949766104071895627344278492265053785680884032123047134906891153916415488019141154364717462689738559645039726909201281186306210669293483546824974492462018613968970353282257743176048350111528373693727765012591442034455064765983123736112407276298198199379927206958733861497837933077908379660956857575146980368989149036884971507105370990047967886125208286351140250161605174515823886081764906840151348467377363697764361394054330791630973462185131912145403369630971601554385319488638632233179429205055670028369861053543161837522558637143493086339931021683917626560101650180138718462368377992972560249141040393015609502341191915946045475469817185849446678074548908808155169908141532323310912253918781083600979849907632843514128942097807991129186916438775916)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309521907597321788165475852,1677034467512700373543152785162905922915901,27586226269962689858565979925827149,236611995357477056886263443175060721286,236621487644028318372981568469512670857,170160007675944926353579140730567708306,5689177227842784199685588382411881165428699847652677766829,10602322686097739254956267897478894348168250615530653814083568032436080358,10393154581407842615727195367982233233156132590,227305210901653616742780656,309521317193286483294441265,28558900489821163023976310447591218,8251972704830270848738650541472343243308715888,694479276606012826699889041963021801835941771682303860,28272842459327308223473506332187753587815512753598290650181463336718585745,231611788749442426261241849787145224865684349537573398012456053876837493133206,34643504541972847946087474830397390,13252593283265315749331214148593272121909476460844082251265977334375010288,275159607076763946997125635692680597493,83086567383558113670699728135531581432,30587141450186330066371035576193017,5594768202466082956733655081314037401741926924368494776436485469556735]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 6593360106102052285973998078055852994553426878656876286767117171122681970335918341783781275546365598500912679358671184305007622594262502171857485131514869136027144302338142929331841343018355041654601814603681832290140916092371492408455857602245319002033443345077401893560135408291599213800050154877390137534098089343501560488861275329815162953161898725332796725378834184811290353605049961604146937697174733943834896622129603243576592930240739896369622873592291936432597318113702097889178379197108806652986757501085403058542932338816030345505618084926816018719574491054568076936425133499185503764468536534935133040699013397645887224657687705418873930037579482174445652444336218536102306027339503498235323607060178135076104594340631136853483522722486795527283667215647203443305037942611946857491715469794857246490712134862103900059050032479087113020035927392633136175363575524904819194809675159119496224488374720787457710465621648297761250705935681777950296761814506981844610139895740909030338498284218666973376700193795895619854638215145900375601694437087977471157858452884301658381941546086435369546879910859532197496616095300403805503064315273222062331571404223336676594898380164916856272060633365277566860118710188937093824485576421598561773435050932951689816168008417996285202456816069803571249112949336596959323165421857625969850083531460494391583876561712781175785113976486234387165752581758444865899083175204749925249997019467462110094984654764964074485210385324006923323448810875340752796373070110041741577257749403615565362839891159022545643524696738053418809636836212954171887956685641981691060007884876168940474482823030222046587716281891486947094730718765955838541651202398367058979826816922984539755915842894401952294495088001956236678491586068125797455463014966142530359719878080821133046709014162615472423052765645141823982766805849204067013682244691789770910135840472171059407116733441111423495913826085715876630618697548210447754740916646013764948574789465875024085066883506592650820038703203550787463153114354641812986118043258194362366235140443704113872601184977494192979588333823643902993541187374191317174264802394285242091501808535003673871999118924419309724123146336089777642019961083841041927343201609385312138842526621364890158831915928866651155481451837739246903913280583681099347962758493496971898531473212985754684944207977324269845814588716728637081492936573150567489308765671668062052227481847809769061357104929315383176251280460185787242753899820834312215609828000005597944566452473471188709233730336152823932107033504434459822722301374787157004340936998713236935521196613328412621563909996975183167049550662866456057141186913150342957921909643272130189289865818472866616270134783264121740421911161656087985943414539853596950901021857197602020510368426727396294369029587400753057072857067105144290246996349704840129714013611343233820427831785)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771663541514236550072381660647469,20771663597138697861373962836725809,20771663597139435731136911218790461,411048357058066169668948031,3763492480676610742041685413952,20771663611641675229852597520715865,11151712076953426178616785884384918095436239097,11419310161540560920952526444180803385414963510,2535598632220308038011507200311,696978715322273232442685178436080498790713,3387157494051966757516339892538,1181544793663738137769156596524914416603457,144231542195280534396027303168565629251,680631866995914133150873128832839021384016,30830520495764186554722439661015378,36454765969963087647060,28964152526570973050110250131804501,2179035620733156281831045222743,29074789135630457393496,2178967913803419855137935216985,17850105160760309445463618707542363,1393962748367875472442148667154574142263648,288968249103578110230057313,309521317301526822622417250,79291638120817755065834043360287882895715547533675,298631539093010370434978156,284130922385447976535478639,34388009956583444468081,10142403245063541571758180453601654,28558900518836120690575755425927545,1197937505223938101509312914254782700900739,28558900489821162807697973338231172,261155132914114519732605318,19482031696802539786631,4511942273296065344455207515204930368294654676362727117192,2416724948111604731999782228362,5709671412660775642841675329738924394325791115,2535586541190810320817108832652,151399276249274370505412164628093813460512654258454859102049161614,1257898213499503969488221262224,2535569614457565370476894114193,5395006938627091488660001431078737479799219042203334594966,455783925712684010339979671,24307292107970811688450726930208786533114145694158359840182696,1584742191379025358923307438515,13805123921753766437851459584557402516458663367583425914261582393136009698,24307194019267595648152554369534309492923669237704767979409891,26063528739985067210754498674995940661912790855316369442170521119269343743]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 161151386116037145862787427358801142242737960251892462911884299458988206575999942506243755073358625700542355950782989974458654526022631640271731037910699568792714698564722968048405927650192788015750826217198297540177398737048275870678819989466726317518513190297395448430246427272996076755499395796657049886614120535748478645450170022404458187308002826468237404883308246421294953299236056478142165910283308323775692203727194248726994855207620303174101704127878838664776095176297825645812260334751302285590286124790846445774856850104334043427397295492368597061603624560869424716084316682450012964298772979381734458251692206593403178046330759729567782081416649968013578564614593007099556915523373592117231843642306093358275169772672830495949049044809993470826900731311948588918122988052446195184858270813511206905047211313093422002763941187911411947802399871210102508896305528679707111882233111429492750116514504186900801384241954792655128479550394256528294568460405662899838587628042218643207844924598642285033539980255137259153174110547448116844218431547905115401596080576418476208545962814686701004562033000597033118761118878359039477913485364007359110976055013166993661612379726134221917955190013516325556076649137410215701232591584306557686706161581557490787738952802339379282460291424858488297419688008552736751620037020997150013342245985215040285714002998460782464967536361978785509658910874642105826543059186835314653923633790317630096211694985399777554275674469938553536319307055154612750066568820035052442827574849881485137258055077673039974117741915302013026391472674994590255718785563381240962238619423841804164469757571122873544496720126446746323021876455983116012926364716522626470169910360544214975742554071464055658841553801422287066384798636292535790786973484929466094822254415298726046168033417399276505524819938036333216272090689948604634206223412663023494405698284020248951226529160375967889852410656829139652783910215645298457325617657640246252297668786801026398259207931586279697141361149678046515962736235119307302128847567364606354799129232530619602063108627788363540378245510191058728020037764546984683065683796407255699387664596835015253820455872269689661815097608434100728495009821480676112648983883210044719085662681636164331548254053845796076533138794884116436637540524127375761483865773338254564162097439462750240027970926115857403143453333469827991170278194389582102959754879311937522113370906433220418821501766922679065008441569824282519470977708829748881887895532505467259442177029775332502001111839195815573208743019619718455418041733780509954752806305067924691014616801826643568923507171073756344563455416674552311164489016412778014085853410237915051963134125420130036658762174735950440491081432150253509543705300779542243596463113041558125538574568833556567305902036736177451172830825823996915698026727009913787912957931789695868386775994190669699528025214532334067541502914177493483177160972637292933695350883462372653237616400454373920325192260796)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2060145019929353439854069305871,1393934830117289168279579051821067371827740,24307194019275268710165393563637405616284834939068834613056143,1938453072505124126963317885601132298523290,359213722533533138760096819493708905931838896135066282,460614315662265965831901895,19960030355466986186761991059460812,2535528504486714880661361873613,9342829212262023143661583951001969869589223077163918021362,34388009956585592345405,30830520495764186554687263879353150,205706551022114778019676984265546265980930424690313016958993716040,170159196122078928687156436324649292621,196318023174793179507387767979180458609292863933669854291006331583898809946962,1393960087964485400333164543738041089020757,297423793991242602763866966,4103816282623949280801146951076617601673483097,1043070350561458743550428586394744546160305183238679112074292857589254792063176102740734006154,2416681425307079708164027470769,37782931523471180518342,309513051142362448757871561,38482503615363467205475697267992773671516666755740935540284479069697792506707941619967127547343682544054938751999]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2378195075249227242379816351584949069091195918875426069026091804257309495258922421273829231594226841036039633747717534767468654075235992651174107512563131876070856788288656005592326919899819060443468877895983886014976682826653037888279753453425428761095275464561712414523169309902095919470593527633473239701485501803334141733886651981654183405101429979940753213315822655520377104267933816198942244993898457223462946788404321933531194940074827317724527305760255238221992832812202071879291688523293554856787910961739180116840076335042332485669816811625476740098210088891702531182141274019273840802157890261703571217977718648417811918480984958215283772914555834108657795360664809171920329006807294706796758341861676836985686637542733796760611122265617982239905361112583411263597476658734472222508062964227092208461085177028088700014606241031454443544016039654197203603063780041090978671426070456211218695476035768157259498211505661816561346173086353539741224294725857706728931680534128569364164795622557042908909987894081701791683923182237485745784857605241441221761961306635074648746870768953988024921270553560885323819068272656138467533814240140496623896764797122486347452165935266857537286284738259252791983100750127341858668125517325670805609544000963881268919689412661535044888770042486339316347931012794599130920725978808583554566235450039352282294543174427870489577116525312032896690702823759628464478498480290885486569917596938687829811122521316218779367476553972997438340721053030304870003537659195494080464980444090381156507884950386969657977007733072274625408829741874691013786016425619036373563399973797289331595601262470001012175128051855477641301694298510915983010148546322838318242337764900820036514383065035771826990812256683273318777003838944720473834391811337697300920698736756243562242941148555103063199067831903568098426621375003335844776617283958787677036467760069885030443308378615983007653308078435617651368705121390916033643594579436613605163560099033439867763485722385687867133680960434969328735374537049375604545581193957324285808580653233872274498030676086078696062627919600771144621457958975432930049561297655818156615961174450138985777884364252038999994299134726621177362468950480799062598722700084487211609144581286009463261378254827930470953934242956255948181601643973440268309338826850825787298370374101395274264221635885449192310213881777682333202848237029760203621475461467535492813228463901379988141369677704434302724753237458188553776338263861623434384903094942268113316143445736642671586990174250624765272086835323225656063532968469635734863888246959234990654623983911777036705908573536474805403745241550662235842394060484076545716453551847041499361486520047993804359123962364032159117579544504893326521046742643264482485418711994746218895411847454552310304352274929122552431081962907630668381510759356788366988923070057262001703581499087911932443538682024795972825204620)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1339510256959229231974047556741453926683756,1739122272408075361948542070219705419444953027476265608324729551607007,1072658424582349537143467203701044407620867,37783219707650662978832,696981374021416008849682349984063517512983,5580914666651204552274091799997329095708869825890588798575614643033369,28558900489821163078034899139024154,2816230077724829059723452495164862329231123971857063082265088323151769450030978361,76335589549566549297405889044357019713593262335067371366438256,46773628239739663419834078960440030344765999011216,926447995670162568931559367163799455394800065804758491578832385284185646277481874,1916577303737940581727798485243998382085558,2925359925762703512913890734048569169084987382068050797493288402572734,18824235340775347997534425465771461,162183341310009009383586569518409471435,265995558306801545015481823,13805123928341409048376891876149693563941074328009421401881337341346731495,2074446389159606294991357841660612915418600,113091575220972827745706127274475640250628536183514474429343297818994472801770,113091575220972827745436408059283243811557467106736020013026399733490158818813,1862084286231111481546499347967]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 2622585239986082857673417509038568992729568321949628668492139107666438634857060897512321084428545610254996607273705995122128141462408627342897188572259074071093294994790986200029470302749607332974757629930972596244792864214891185492111289192466405161230611239362498554688204463211620734184497837748580665822511681518635552825408320269737171528013565946315533920538945428454869852033552113692546994931360337169089413958313088991317342409012274893907025921978595533548963541081761785474697552443887572152590442339934541035209713774202391008273028618890225898557012349687099058212198981448178565439768429583363505519627683908699772780417186681782971340934024458481138896196664657518905687338426844706190617597227816079729560751347191100517489399256202264236968095350863038924597377999378191857992587286791533746444918278964941758053762818888863516141209449114372756407031656547158938273910986016089763144759937743702438813350160519775932280864628600055344184836672396277711053670680838582275472307146491224938911523691031981438836751429304996812519266490077588387072516749923465654098599103922515682467869768151181782874945923630193252934411310027077332884598528199558600704605398091172194927490459051484525967847710478222541353740468428812537920622388585091208034903833827740285784373827190581693738679736635995318064953536181918494271220849803434423113858439547513373128071911391246374298459751756797074804816059254550618051398358729934423629951330620926889701253738434971835160343191680059051257776702157943441720721172039820227611354623980579583926415392965422180853460019231495880550781230088539801028939310192249092454241818747954199021192400623995422100927637961622871005655955556433023304677869195640943282124914230308842123360666091697083207655371325809155250827923316241136178183332889498304716550606050020526610845214899973343269639928043281643814794056622604586001365102054377596305290387475133742215498792671302244969933361587264350630613693027276267517205132564777992000318165531900351692692836226174367807937443223557600897511897612702138038216648536011615984426826088358975502533609643903901754535092642459321029965484320521106629254341815616904201048914145392617039958565259195426160746250222905268193263244921144775532288163420814531889946799420966929973931359503735625621004216349457687195133388661316432102405833745114496573514750022284888966350798924118361091490646908295520632331658490537766363390047928480692963932045401830664148460114450608895461315042186616106193861242618794702238638264086515051021476433396527920168622565326868433016139431298321657455632046034682381482430828218201647630668163046557125377835464209947526643072998611867078730089593118534912315660024558478308512877400339774951177767544396347889030665371964876145672311498885618149240135534327170611340800161975729606529581935010239930186522202231298649803066623929560263394672994177411944439630416106874125381472640)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2139398573428091102713608951312,2139382853850444941256790136368,696981374021416008845697781199944704382565,11151712112845340789462122867077162191831750248,5296687758795051841809182444337147830413737544231387321976,295005647204031174551426836,295005056259517751550957333,261158970233154638063097627,205712376859095192519597106939240995357212222398683293546690533325,20771366353693719840076122569889753,1328617233046934563349871148308126406170591,138852290470237246793935557524841239830184676743138,1600876306770971452310765460380012733211584713819218144573991726756129058228426731,46381420598502780126274978095016451791711455413734340633239534487774582766,309521021757291680311760879,1363680731673104020002804505458624247277835451970049606481989510440888330241857529,1608233624142315824737386425796973108708543149980943724016395364410897583053363198,127329562972084908125991785769425206979993801037271138492706887757756095940108757892487167]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 51600937358875418939749088549823976709725688683017777581400982339274627870124106954873139185442112250157451972171101962143318870788299573328038621260896994400940364510751532612831086571489957616205471073967012689575529936561877660135204567636876015148432589297555238565034809927418250723848495567996927047483187071000040312566165660219887285184411577619787059196153610258630338900408521563143027062482258736131378531571405383234299193514604001639906555070030873168310515228310408525207415755770338771875212101455404982847172007659533360658391256682156814220761861860398404698969302992747271178195409027921335573360734286684514272125656858049600915388641506570549214807648860574735286476049217326586968153315999846921944477574039818939554666270859064857551209082278557065969752931826728525707890722770556507623670424202408942892602162184734114438826596065463834855221184756502151040817606612772779920657913773916398982162170005629806690919866826281135735323454116738287876700040686152682118301094041557165852504634879857520840644691192198611609929842371731324100874945222585216898042698918828699319020352710550550831772256460024334697689746859246630798618613343567848399788530815638389831831983593262534197846271267119113595866329822673486879970249418119335653634437385415655898754109315521651073439963728677245716808864496152093595163915338338350899254849422128367121769379245945377827749741222211817961421994901644137871707125920670550495096546390417758382694231385199321298283387452866654936349533714586342259008570296046586946501019304203828218106476303260451697624111886710461908687195243491260813899619286980423231217119171718587559391368367948630094528112558023749231928062430940331527506399982738034181450590904492837586214402785643380227275937511967396488155063951858786601865959535635273113610292390996626033152436737224450517205354782966677726230801424373328216023482474935234221420946755381464126633893268645750076627616402094852346282326529394713457949161019872276345001598923902997577906232930609345451325513853017708016488230002658730328141310647809251119274970763639598347088627919800706300957181386278182359163181370270003724122565565316252937001152061560044067843803888628620858137177333893092453428756395579051897959751905090348128065449406617852048326368115837650790957211415905956644693624528391448079675644557945639456184259102469840425729389721262588927252087717784282873627838168986119196438643277066536750828672644688033328226759190952253415554758028512302876700651206034613706533709871025966778014264214728651215496633647532498214090890222493841728441622218454675774322051088674154102288435143031515572730834832867461248591262931905145814034975087715248187243210575516236681921871439748417075021731386188345829814643584510943505873390110278530313949828391433920522755861384428459158307709481298881481776)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [42388365009856058952984241292279078079973869377538,5174360963117194696409209141979780315047680004,20771326816993160454655685795010627,277818063226809448945831058095985023146,83086648552810605845092713786143037710,205707355177706883174986038307702429224079340514327722319080216932,83085918346450797260202215567088703848,3828518133286412965620735819341053101922455438425451587303879976835433,70710570802779470904683159459286960208802003064413210331076975,1685148069990607457886326730414341525995853313335490809854570162182515,2925359919937356943045820151435086715928797708349561746423024873527696,2535598632220019807642335730104,295012141034357510748789178,1685148069990607457886326730398005978460475424027707173148854738901496,261145687928841642823145977,17525467763643281967907132167444988,30911660040113269377474396972636671]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2116505484986658641622355290696564524400244383480009281824500726053450752248717528114154268949246692428333945208819343001332879440606821144177186805636003089345155163732632333299987323941478431895346990182670683133611412374829685699661632531909875774039985728320635623374654967040370479755256365628844923230407924475676035249251902748990901874957639252489552138368321214086822267723389605572096494898413360491190104209454370381021751155045488603854139119915331378134783056380837473409560234031877191711907402851218062575081310401726094397369804939157161105430931711949877407360316487125671869066418040470418750092880977246004052609271157470540574229409115722697662457744793572948379893611178020256417645021529760192736584661816201600166722867815690698831367802976727146636704048700467794937971635284911677834307601847548713030069858944288685664642729370415520263334226290536588278715343568082776649394695865632741339259742131754373973931747365870975115995256646975539622622255989775821788731804765524062819698194795620565046485029331127721275309613776455843812748910471615573231135676936352705899925049349648268997084590181793469496218962718207957016700034751709993895189058175278836636891408040362621130073017435148213014130896037887154729325103929632056240144679527092930643385020607738071323298033500130817073220944888933004745197444886448119416670300628084997652471576294998086837620792197294411429403637248756287735162139215209279273826523681890196528119976701044740243485472343560657549423703725521559865605599007218513776485744377904430882609005244949188585329615443611216601979277837823102375860762781394576892937402456225840544532261945011055962417736582011676156533028812903299431653726449093724266715194896871123406878496242583276508513464575132830831870863586356822947369117062592325191649712265431615373177227685917461084473004992429985484370486488185196446967732235898042835502456189094636551455497730110905651433692313519982744002687219314292418253780929481142535073527924760624234391305918466824368271134688391685870446023769526328633956081295292963566242573261174068264530318298545430576351778786307159697508139294373556263853978050672289686232262874905183846803157782990937827927700283180566357814486009919951089954412418504232640901133501257287307821891962293077537515171920611681893398873947831046835575647745919963373679612761264694588219984328191222757564704333924845520646040204330837861530800059329374154878695666315741075411284229443965795150104380158330536892580331679343575516994543635939986994211481732289127821639940136290179410075749336393835502751373351035614468482926144492526408335934508421872326402109627147587694333125806056443138151275461063629981428790662359813760448246615061088032426903799194976671090916972049702205089763544972108521077408003687102264709664377843815758414025332)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3763491271455481050865130691130,691536854203569667852945535539870905555674,25110662966566745363730100618352815671500295982702024532056866,34977260815278487690020,265982276867214867974413094,2535567191292615268062612577067,189996175437893741688677398571699101627154919431707781209536389224377015853871573789727546,2965745536680262848133009947031438435458239784098384384020072781732670,295012729708867590521969471,309519841453951931620285323,18596551996449538071445,144231623334843022827551643220410391494,2535528505667036179848013306823,196324096657610740630339763072029403639515676552892127186689801185994020903891,1608287000371677827377698584927516352555589703620952802143007539098293062112533464,1822400080781674378109314161634,2535603466890064579184571407337,28272033558899582711629853439106655507365333453209937618560557575167171564,1608287000371677833963533512758786860020948713992161491408604136181986264900590575,3181635743037916383199101021661324916495740240565798297265036339862514,1897363773656733186759530805251553580612919856632576330807164709321879101785922559]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 15478356190187993192872500451497148612821298071621673058611350285213202474725089465313655588066897534599628777950781490488736861859873880113139825049093223076709075913979429185849106937984222596599942987734922016216350891104589910282113233209266533412206007716701347854676818858011251234859741023372889073704695704497044341269730582452504777659298954234701952778182987407656648704351172909873612498235288458771619872566188104768244484452921240737671524612989912172763458968364194197393072733140914268030527018829787089195748651771776847100739727781007191791143768097803975643592545770238900618243786359267190072314940554022722105361087858339998565243532758003252676587196207838698177400477730849109891859544325448095285256502120257123046014276484833244049352679156559038421854358882878186216675580839528419066530213495180062483660635498532261564781774529277764072903320300563189923741846361105353397982265813237965454815301134310890519194401857216112374625813061083808351872580581538732988907977717570115855557783901789932102507254712592666022602763059628644495193041182650689165619160124435787816123260851549155122437294172227833575407038424341365570374792381363928355931799277539700220440920185778396901119945652871529351517794005422340119400672243698591793201686104792884263427111622308482006925565044892679359821518372747613650670078844690836765000539371157742485647178403839181741553105727216904123009819220486799147842690142638491089241378119144002705798568374989751811926516769844519657476153260174167375824583616997177626451144622640760158345201204022584037824460311582983530675923994086294598786388700043935824629170854828427670417700571486595038260341989019550115124997573629649036659870938664593594707437160727961792010098217731357614346402428519282214939784800991169106662311889443065364049744153355299317533919485419095095692896465940038518213685438942056606597809990512522681611528804511427242461014965525963834624293727238564341470185386458788930881425181280507819832290505368560709185723449287402472757182648963138143853962873637943236283994455838145460333482523828062427257709076282424492022157252929010667549713542803181897355569949483354468192617296820905611696561361228037311267665472390353721172730454295753447602133331941213662266450823683606101684627271910231887106504464996359715380087850672067411898930549436974205147741187968201597568294188024677962961622761125287096309989998678542576429876171580156019875598823102856782061764312739678890693652691791977210334385748843049015281512475390515009909872164555198451654975604247420609926999659284588481105746838075291626797537544036896643900179680226887419214464698644114509471856890689174499945365497872594539403430790321391142765788730186775973480505902332173241493812518831738670260626358959837434420436012558776608282578425915939088097563298748161117751794250459306208393437843269199837585006395437)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [6277835138839203726278978996409780940882912530005119097931,288967807336604443114200140,85080409585220295445897991634620669012,2480466496671551331829003675481420630868149073800437698047126664535223,2965801485442149813397433491536498507381214673532388544486230045646023,93547256452272025230042140412008119280048630717641,6277850114117916709369285306512331933640334888129493654732,3089882205865034220775756640436838068508365324567961951445,23965343789137134188634384516396732483862861682982848222750433477925428458,28272842354008588116181281365249349511236247620954592176462094172812631275,24795396738501280455940,20284756968898734161355306425998597,35126762262324090002702,170156112542091316681658199807118728469,1862084285050087471287615642921,2925457010531585464070377877230340052764781363484123178705225970507083,10571228424747354662625285058721382733783391592,4103816282623949518489261861678327824063552874,196317139360293838384995143724412857266148492189151544891123983273138409856415,730409567712768916040561104438254665990005277121863108,85080409535697858171204295729114799558,1608230005197707532878960066394216038061113346729090093876272405428849482874117611,32468539656637070859758,20771663601974991489778396503760367,231611788614692074133795846450181986408028635549208656285484414183549015219702,691534195747578101651962115841722040507899,19797810784610379816961421401021951]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 68188297660131065588442806003394279362028738342610075338397120392619371655881024050177206324661477780519648282010297466047585245161466416124495716988983543144223910679381041845512336788489455883227783109427292571675814679156113397400151380919112613285786709513195696235822664436694756724238461080622206036161533711643138256323213240526816905471737558983768325623627552624801476064214327857032787206262906126561521919690148176492233154740415678825468824669499424509097325488084937615052178390059652669843386365938955698894178394932159433393667734710176073912598088274107652725484618423514804323668544446790678820033527514848000653467480192192778182462141195357577387697268199325839962376052794402790714218551498492325396993468648894742686201039414039051953847570586637516643402877979949726248282796546632708232591160065397970648921170917837214129047625989039162831830829442699377253125228845969594640277589583576641819581198507525688297729149562155427844889152133962342645670689050395784814434775634605528433498605475648673775555768119497585331582686079968440503772275296594629736802921767215145686887282258225352811569956870021207064043699849307757096851085589924846419183068680197087041767071913978333257681597746265248688313615755944433219121386073271758407723826589923664400144565189561366110216677481804601992498649394218959924786971158397403324605235668267824478609593250445529680462239742596622852731895417510854810381389266072213246889882661008113438372182546993058916648645706402962191374215136771697920531567532229528532491082269971321708341954861852744961984717611099445906193674808225993022321750869550377848166810729259054773279052665663361059262807021582632764017221395537524544522531306327765209311189082657094102221300368163423377704118100700918592254837021249004139177240082888841800845320462188713277974556067707696711378034985572965068268289160385781124755045053756850668086850795293199148377481393559595574158970589628390278438564649899890522258218356591715523319042519552994827793011529325947868194051540875634417164630522250454176556262587296740489876011355697677053604183529463236315017414692968417474474012363599433232381269939450153271236050270790340240479953534445270700095085731108637120278764475607066588480217954508553498866326863664578415935311837225154103518267195525553534010905372771554714579680978340885835324179805949002518996689214215078521801831636183111884422481218497294881720370254425046213921187531869898432589237941173772310486991328003198675470467727097862546059730990276708298747945609666253391929080961526346740742268252845537858438307377271222634612744439549799853466508443655421226501721907626189146572129956689475172686916667711794967677565901107197609910677819881643535339411515478002983253903553813542283062605999901190947133244848661064058456687506849967699492295144663523014363107859936561474772131622402770130055138436265093965167453604968)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [15254035992299359008612283017780885,1756486399037905759175782476893488939538490840423303345430864345580944098614206110,2925353337918637247675222194065500792488969058634663511584166178610868,58588696765509108260585,37045277922313553993581,2925353337918637247675222194049165244953591169326879910911645820805028,287123064924724095604334960205500669894,1941288267277288304173486989255,151403293692470719638287459279061358153897618921411098675654320101,28884498559839123862979032716599274,2925353337918857939006459135119285417449999322989782314018067165110263,23964561991822204908702595382142476185115716695622599227383996498162638847]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 61666216058333788092329990464989948348887143177985356202364014868552171229509048853454659017322011082225879310928070129620826494116284019009893890555674551998787583639016412915351257146633238124207422457408818137217199878077175887966657222455822911960265001848129360776683174720293719622994588509925319025541313893833471617821498898795924828042610008266086511567616552879100025307827486595465171366305536392867659969085389272411064516199679274938257747127837133326347479682128638176418134081355795968240824476285696335704581142556209340809954914716363095379659836583557349597188890193766819154984746743187650819547838878407943423493863501300971262084699931649578149204661256061521090893155154274376939975053014122283864775841139894558625609719037530116681448134697331325511635714594047241621730296373313837737708798256212015106876141578958314298539654641539623879615491782593892888213631172995123699363500029391983591809688973434789534514750977609677315703885157025727948282282447819025723620613080395532784806761072624466472814036141334262002593083541076722230210942631227670343627679335076667578328297310625871766072296419325684008579397894090167170484003427269278160236722767602225305579347305145674070371102843435146481571890662248308078754111475983743108433023647842245799470389225474594536049199279826451180693534082997612094554974784434065627462342182246822372542231491735767004989865945096773265645783524015633726930293033094792398673146477829560019550343954677947531280178077572332459292429834316159260687028303266704490388414440527007734952247444701136183195842961652119071487206548847168214853571600928451532081306010498396319112563403141376423303768010871202290674514025351246286972017583237710786328919602580642064667817208542554878425014373220004610231019163395697697158505262608996819666922338370174818683475981100098996578071797633564303025227125938709541054864619835792005159087806539275848616267797588448890580747794910553957473179183843349770078220868606321820560959319279165797970519124060212190880664644991423938450127684799851618915746225826909068752594517488732230903532136108410434471223460825190526483038231482915862553497490791634059406681877940038904033628576577570201251113956968050643975614461141327985918315450354131895809821445999370926104430067266087422873768506939258071970461931725589698052035085100214510897855189770077696314646079268588249626129521266319648231582570122440830245031127751003331198540223082673131379912209645563707303542991591629610143130333030296487271132217568944531657309250647493957918910895227326339945510694619155211862937087801878413697978652869420073281477181629438113737463206185780814223610492249562580697740424935877203825530197910755283682822318647558824688678928297458541878206653356833435455820402388110973400668165526353150929704620436469890731190158497567967083488913382072453656)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [357098796132646148397854271734517241815623922036972640974762565766,1198462580962195445604309557384,261155132878006552507342992,2416720112407803767952223396095,1698675764563283137017873007606107596838478987409067463693951912272238,20983007555198336720498225051980977163193197887069426715955720137300402552,13915551863302415458450415678175412627891004195645717405871580490001441164,93547256359714550323128355225456792172783081382303,658865095573719212306296994030896693797284,20771534832029731627527569276625320,113996200864212884365962778505428889199790429445652662207037082829073603256831]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1411352306979134813728427053367463899592760355723348350586908831398299601279435898407898773667475799958361524595940627319842273259639620782579241459435648741760972129445240502569068792032881673450841952300159397634498931561459518307856769604520123312417396236696454151419269598504589911962098429113639916980876840545344663742671141547996330283961000602798349655021417045083348833980012653563933925790735861351060149787997181727777764897612458658966775207945662430238664708943595189669880085304120988095045394419877818114122457512364659677753380195908735789316253853218005915744309338060492162132289564803077845732416157533911259247806204528164175578617359478491177859242026222528423796890103242551299439391042744434356565933980331006869058250738375246065688502838972633812348684145418733073398736500364372163945135495098341892545946733634219353261934956856517837737915047868307534572438771525168711402917996916576041634948855202278129371903689775770324560686175506540715131126679531224604142972523951920279967557059429079691122140526305975888192689313790059301433155975530023727647350834002634026596270945168663786915834137691191212918196115486435752074653212408141399268367179058897369381393091073846843738196377100143602913185055856094176283303805172955643489471564182212504665539320762614677295778209591593794552182444363852696797467232911787933088810466432520440498887017264310801458552044476132878041672622970445456381042785134633292212452741742283244471126177228849086840014200694051726996391236457266980943712263651573462537978351848679756538184825988851205063046905546313808510807842457084447183128755375820110090510848407062534565508755468857975196901406863838216564662818315589005608927716884028288387996023337209602172416447793118234949661115559404134762504924482315197235538108979273751740245366792514951492437661949358360226852675941866239422198273770377837706268575365749019897901801173634041886646080814517536000970259877908401474853897770929894943619528337040081206480966592571491604244752645837035487138239811491482725040371645263968367278657050279749055906905109166341909544890271906338600064016075658607692990185440871359771766813752604461044610737652656219276784653828763252759646251537579248632516314506662514823565031134977841954100495755876010711394918691967156378706908670284081520495825683573965015522354226650702656355575800837111893451609801974753494293053147235983276727950549717104116359387890974546245860866453396656254544864221220360614248921159031588731773555285123570032803225409315919268274256892828695396457080211098027315704820595648244710145501058885580961726983237856204758468816035465286319811288440838238592301448251538178266959945515681982096973049169544272587329967792721036690457187616845433029655901717482846014393108023946787040479030068899350311698206)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [170161468306633891232992272972762735104,2030448966096610019133438321208,2783042754880701183365567275621,20771534851374907582130056791614065,3733738388515125134889763365555,309521022099644417903321898,2060145019929677868381021692801,646566866957348616022714312878220891841490073072296901,24307193944437250225959119572182234370239194485810628114408404,20771604159091850724716283287856087,157986919350210349226520387162624674523039163806258407246051828700,151403293692470719638287475614608893531786926705029785594521609182,33503214829785167586271,20771663611645807696890254180508640,6277832132527481219432240165627521396617271647863896302591]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1752504629820913262758766704052460152617231023769859839593020044867565350554283083191701887129566260877658875018964593890177441398925329218472028846887259481042864651046949171300370797157050400572140783052636310533035373290865584506413672361495056037751069526459268215453884115811143025512349151096603069458152766400971413083163059828447051266506635801898508193808048988933858306963956894239681442257841368594404457402256044264901825856872592175627250942691168967315292715263644994659517324805372369237680633482564066660081742234188003341984726034267701767626869241590019157100407836885648780017424694293719148381180417488513594940069923937490840059717289272894829501147045449532381420837334714549617867458609263470567364260757059959771865019285173440711288803594605081213407630914767872923529299797175792889261986411200610391763486080164742469819333620921803832561414497389496686518336263585562851262294054073003904097132778954065830625392031083918967560342444536764949759198031007831319986785802849089400069398658537499295718268872443388225495110166711304558524603673421700717930878136501155808645997702708313343827955404626076743757849679637237671963682773046203938693582254216954929095021192340899255375139512123944549753407809754485871690550276293625931519677687173609414398464617822643458990854729869389109157983820771902082780806730824044313818852818835676030160885134757303340390358616789415230313154784351035182497146934967987916524111782698351490288097711844652327846467005452291215528913879413554047470643410893736448099351867483709036104893192582498054043423772492344061913476718839324463952832428752827969097894535345646302955124225162820697558820895323630859675162438584648569060688143809556584845219417506105304845489269670946971118933192249813674425595030981656708684305138544770611303903434867142829821066750567098895631081825875558387046285391034554821763682768309502270775138073366093764666662325196733039483160980429248523170326683116409370409602469594289625767364425600280903648735764187482920019026163935251279439040327737586518487223407411958183684934517077599124079263317508823867708826144702918287187848359444874796429630567359418830994354255260609576792107203133199196091098349069525012344560833017199534673633932772863127212881133720132909573881242494448419287045177975607166216724429914619376509735669446432471289381941776205032775092392287225445623635115125811930009128457467083081731429682908035178464751361758101858494819111517558712656603323516463174436316018572972663145846074375181842893096355155209270774218949075450862709110296236835339321703530398244223102092812291203637427643555316126665608372343283360177743411215087941700965652834577975175236693973940604671045984017183626247814317038219398450753140243223111999198165525794124421495625155147934431057173945739482563024264392784613571136753543885008295803336754916568827154992366)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2256025020022308386942925522150007090874204845886480475374,79292039670351588735838439290981634215997428524286,454574999820965605759804702,2771027330103138146648271595375558259103580340735915222303,309521022117447692461958609,421293562653592014404426274382961254020511731455806937932852389337,280501931785632422989293041,28041284905011002598903,196317139414213730915778355339171699260224574564809753579359554841717495981562,680645159194544252935937494902690819139068,309521022117658816411428349,2416744281479679293970041366015]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 49860262812932865921887684728676792637972727740329259870231746144707586870682589981941792525735568710730167634929514669394485609020419815378732674551365749339634713142855422400004406369321328085479363169724484250991605704209378902015210309271133421587033944694779445065688539248490111497488113612989248705594807543059981576795452477306472754324741798501023411933951968260201292539210988771615825730734508388874161896523606729715502796377315971454080723799871564221415788166397991307023866897176181917667505097115529435143216525283244062369977208911248145013843512675397860586360027530774984651126124219081548695534212571830341624633747783103715088151596480868955595604739601581291736976867399683351771311243464509296961966080765705779081519476129124028772873107217073763359162477099047424463406786810255832568937099075401993252206965221729558412175119401350671919756019667911805933997574649433158767586527164246725530089257656741781904643615409515965824583702063659516589387075636653176603296353586417515964172231816974840150422094799214593865138210858717977020534942703470335141302304164012897268153170593509849262796119376296474205096439967269837997447489105978186096296384817854011135305823586550139221055012125643738564452589251066450702316856695776353065562326160968145537649675576171470974399333105077277939302888218045794302832147945537320096011294911730556889243838597520936470913888595490455714275150429238719388408188503220487476289295497452943616801009164994172658835419799041957414136478459142352571560933697722379404263136973747625373808619687432612260634254462782966794732391655596223087297478774998621093899698741580766712074387765239640956893857831104084964578481368169456020197241227477717908479317443353593735091078146096694896412487890987088152310560685660080207035445029488896680904333542937367151051399274739386508457043340873927913150216188740169087932392159071686302006681836987115538063325909020388293181042981688339361472734184598503621322387969848080657331517977093225565128873945977760295143893138011951546512713534161613037356164558487183612982516458242859044365368233325509895688825791499237109083368264747116130727017640936551270971581346964037216685198053749545652214072938189367481118373527106281919451747143857877600066133918007259956320588549959826999926406518771058007178312132601250765812348165847364527602057972022008420100749057062097355394752861176451607621222226604683364303489951375091710482082286340743339440739738488443511330653459448062239394548768586035276134267724801561154060987115173403572502885125286157350179397431750660829189922042441583551047534643003292063501967996666196639793489546740876551644866681142901227902515413218405187118229415987267637638244818685234835648640207582203935609774582951400834545217018064102231388255645166363206257250922788277408132218193808907850060005894826340200874394323848)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [421293561427583607262889777706804529135225745019099406612913219097,309521021829217316310247210,51428148134854339147242769866568931951029703061974373897365411,164568936990998925308616314955875811569483369041575703568114411499,13805123928341408950291190218963253818204382541130762394001539330738644987,309503310721033179034707965,33994576389089731138170414234068991]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 4645187218486307240890763031734460460265586062304758447091135475073388861643441186028438386803000611832439424071337853493025856405414751399611734422137647845969949308878019251008738840642272045227074499013756579476992075015297966905490701024847830986691150852321500013807529979633070224092838622805320739943433213059142250986477001697707636583311543313604064454095793856669358838120897659927705203761002421265031121797501823195683771111463487738761348803289448405388846187437937601793212308764011575294378098282755911056529357969316629277976653006516037495560240617517024295179904637017751974165398660946368778595648270414104304333016940953165272057262242801612007870225413766889303984794948109099608323636499243687000969841204212743242784633618153403214983084471241886125513407368180827856960609893893900069753126130444859192006058440134792861825852318895834509266209799879698819864076706281223422960700498642361291183619114230259945175230219718484277136555564696514642863658575657999359828567186074502814009789862516112379766758448922826378554925264299072585611573189359093224560667238672441463027782030524731941598071498491997916659281587410738360364017397363113990443380482613809531445840249562573928834013949772319748603210588960843540771370736941305602473039382909610227328031286420737870493071824232695165459496178647124964000461935860326020872775226647695412260937522904445838827881925181083389917348849889733630417630594660868185435947171446037500178910300431470048900081831301076244186408715306710093972750845846991841066153304743894358846921786348690827278837025105622951477278580307648128141130942157085111555702845671827443204051265703323173907242538536286900184902698139577690496378644397807400228330712937376719181025699230954847051588301906551203708365750030171483689162529774177813177530410521844810217001035414793048758492800532424019400575432992951792146643785826186997048849065000220158054651767257989111552043654743466910824118518027012925645652080144982472553297519292183309084189209658687279454273800397951113283868446665045380844529750032131864047657417909263753041805550145451113554264850900401392918004175320825940625668708364396015772047781455533571713567784580534505037171375624981159229876939882120810852855918773815466877266624454653505262371274527943082276841274767625668216417436723246595665575946180904313462616545223975254762978704159246014579330411536026563582969039461199861872112978433808327273323164920502811249544205834017398890651252180373205089153302113473005225778545818891417551341459063149583176719921664286711596432991713375011764301517418054129521944437674070771176865125809557771826681896528442637475293117866090803191941844286232205249042865573129171469419756536865744330241291194478084608134497783275781304244927794215303668416780464358634971136246254071711751972212520020512992181422664)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [236630168396481928782963299904695986570,157986918761714101139996438225646409549552425579041384114719975820,2256013046670055312426354997651497950412864126669833005453,2771027330103138146648271595375558259103580340735915223438,35557795492138263537111256430218081593549101459499429258488207,4103663826154034421427094035263143936495577488,37966167320638667568065797357082066964404794332840552646994321,18481356964022750305852781424988186450476144134097144717404562,18481356964022750305836445877047130666996569883224108064729491,35556250736633070721142031216414714081892013770464268187494804,37966952042165402385115779157555670845038573059049916692064664,35555760254250182154752854218570323060621489824134371893209497,212295198557405139338708008339693049055454556784720614936203913627,31879288692395890239901,3289501857780220803201178378566306157271922895390463850552813836200350,34241048387993196063135,37783183533699854133664,3723869933544035845960016652705,454574852319145377717316002,273246162682239038474316195,302267466641313578116737444,411049685295701477432813989,265991426614281858456250790,2480604727492164257284023210917828861822771978774557062024084861643175,413471373767621662277953960,2256013046670055312426354997651497950412864126669833005481,2535598628087192530390775523754,3248549315490802066600730978732,3367459261470054914375728949677,3367459261469784698387616655790,227316080436573298571631907603017951663,20771386279225018552927245278472626,28884458940920835214720812751186355,38873021591048567799452243912483736931776157070143322155777232448256371124,85080409565396324542186070927821400501,691530872677321210459296418401600739633590,80427462394501091991190860925938231735,249922448552422044208484159472370608568,696981373615817339213923635121848692042169,9679046146374939158731400520604048405415127482,20320898246395360895186895775287646734357067285380533058912123693868411340,28271710039540381059610272008006246475835998224921374677820962578440284654,28272842505401837661153838404623079696436265560833270399000282943275297265,15543204031988474136696370041251231984347666078012424453990169401362716715325995117055]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 4425199404412316013877169732009888875295556157449598179866864403857977867133627659202462434698590143363397329969953859032549820637067944947652592749966182014210811424113432286303228630806618575964120350581793798567616385969932324213927099129318877359767996750289145420699982571049537502404409232250316057086249786865378754944792991081271538333712124726957689399669409048204355127291907421185235961515339995922972524380284499808453318281141200240851242164877576917028395688810956100635807923586223120365528203072367759371589470248239925671186388867983854453183172704874905097865005091648933266175928111175913980487282545387277023780215662800798490549179937835044316129145254554369878479558148476888248248389556928684449568274324939819738413749883662086478693485985125742547397004921671539398150355431954862349125131899409994661148320615507632297588221488778164084404795194189759773772982246539320635240495251673732966940073972811732866451841328149788609888931687792051410641452928860170386762361592428412342839444841452850542296895068332573303586884553840182708015285042582540302760078338258876599015187541113116092489247680571554242939286799061858225967484398829727334604188227864561346093736476881786342998025081787200076083707709741660635184675307376731933344757231253873527427587088135730330357237523196749721574470264023153076181951595194617821595692315184800207721172513589607286442202497392678743342193613479494109068916594810155292521954687874742436636987198359893986159869674806170945217588951757135142608801806627132631007965436407173941613126600830133789700912001340058294457648657183347507939318365831462740202310167662365337255723183256185879213753438363792083057357915907783859133916696758450636852699278168082704821951166241894308271796973532523084853112919289658334311832331915856393692071331953222273051183929499473409502170002193447424739364760865629918205650757256308891712181632571849051948789232736370577458530758419437124402555556813194895039745981215092148703924584574313247805786185663981951923583837020359074175174060884851934591579831145043212661503427813794551513268139417295545123477553662794397776321050672360215487754587649681920429966467350948702246883973045217850587663819437365407891854594593602450760028729696488068273397573011693540888370345232613328727957334780139622207347569582884304320980270047107772070455129225753731734554112615782436421298105161742864962724735871124375273517130125741552843754719574145094592918092786129820468758784386633104991932671245705339490477777655990651543972158573698233274874203300118301739591463357249387160356705062905127056629221117920691747573846730204636830295159763650270316042042608906093134496785926695762005297294757982052448054984751808457742540423488354838652176197057411805951868180799854959351651423708092363954520676235563060390113331972567029468358191701527866038604769371118052289453297650980400561650876391943551671479033278520493085872903292416981850793936645566462422422489877419983971231007766089085)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3289422874163997592122680106117910714147867406382104932664969586436626,34536322565486464952852,32468593693245193644566,2076159446526439766706349402975975926791928232440307734077865726470680,5002367789157082946726051651653892228232635482056300292634,297410510623926146120346140,286547592640418585009416734,2535582907033158461037272197664,17606389428134829904078548920494626,2535598632218290407786259180073,295005056259649692946295339,309521317301386068491069996,13694574667032758340309406210122878759605398394009352689476754909050595889,20771604154251276929176833787718197,3451080531076321536966454465161066260873112849725580548405913272609337,4129922732009881355041239886394,525619979151932,100367099473929917360499226163857222205,28640030157249989430477396732701249,295010369642523277441133123,309521022099574049157311045,3367343200458796810097167821383,143572526677257799496838896751829084749,20771623995146403237001118296861263,412262447948007033103247952,220742916984809592150994800369646150125369603693138409267594253377021757778514,124239058352607228393562359410718467345039623875159,124969809334626825328578202993147977076418531879512,231611125426812606404346427025292415745372699637963096200541446852083307670105,93547256457698592356981539955834224057236826647133,295012731402225464567687779,2198845085706867772596064840295,2198847497065253061516075756136,1214254436833060366877486708486755272649322,4463129911874487832894739084621588969969063030464640477808,696982703574168036743981461126198185716337,85080733846266708632088552369308887666,294995610878112840958044789,22700255888204907697358976456851901620611188187903714163845750,249912469606897050685832703600873990777,5040518369665793692715454110888896775879977599,112540800348301109459821223365155111784834193287814,17670169328485724406591565579982317682034942002247006008091986882613111431,85080896432358496339493670092348058306,295005056259504555800029891,27156273680174317988696,18481920922381788952936321748753121980776141579221071630330800,1725642293249177980138439581209930313574153255908066615842711387139071]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 262568765364850256075069328455668095823092371594574741399028552560975919185674636980936930397461671690868988664415328610878388216523046815414349455515356921698424415466037973400063644292816173417614394987658799985404867166975279354148809114572384942619343714223638072992182765242712754092914768260975820961905923018394069865708481279558263594907588086674345465931926520086011213931400454274193459093924736502544830161161720485809607441895030732818867852127106566567093597505030477603107861077694210129586628388164687804397912234271287597066375475788257014381610734281371819889337189253301344648378127433567289668187358930391025109984052548471364392682248269160215966069638802023635916362639783072767935401974826100486509458859614584196083826843164142845640505027131232624017849319578551172434207274931014402172668064689996484141979025250810417884432304973946836186854087286323174208318843349777487094390708642661886595490449188730348581979469488490305411533775823031213740946370333456468743537179027710767023575540912067321383727401374575467621349168198945123386646496434874655941480001041363810918713900626518136255343317966273302016004722597861098202858791405486043338968200805942602909783885735079087344512445014667468832820161936940308666848318508799578369209767075092445127873815719657996405381533609823010088367335359114956643137506142387609177269081711191679079671745584623516709437769493066625768448289197055480596624479689554776795486200050808376424483434710462389861540737948343257877225501170908490853881490333162586071012042642718229824037620557932584138441660227753478090643049752843802322064655411723418338880263310693992704093408810011392760410750639193295290272421064386754512266466306054841448612284013416531236075833688497026548038871704430959839025651256091734788696821132805315102457831634349706734606963849165328187467613994684513617807856456613379643961984036914454568832041901956286041098847282125646828416042882098508468270729391998499835886799895218931052811812383782556430088181206334833589677415226130974047551609990610489219109450572591220137699162094661958484042712789253742819828477107123471030812826093558030294382955308127537390727141356689665569056541864232081154976455918610996749313031223532350519776810739407695545379662172653888780931926131711210515507030603882874562167976158105393002893999279701198453563775924465099571361918514574944628090710928049132936945420749044860714291163834598196556273128837720608146476883657998392962702638955707180003092830864683379217605535461860568124591538274576707029641578924959072345246165547878142629582143003502394424031508802525624120209013609662266414929961035926813660083322655727571197320056579192617855028002959930755814725013061235302670495352823037954852641169169758991844555142059118111877978313256669686112015379048961465375910020843789467093566294173007478982988808049506221209575076417180916974702671180561772086310162427048187395895775815013980095731062153402137643306564175255346114638080493792699230397760768948401055280)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [696982703249649478249851419846925911845928,2159119771468162565584593775724,2256013046670055312426354591924076505496649848728712539286,17606716251562299090001936396479679,36011359208764097850560,1712108017260874782779846037491449863769234425731841794944368499911920,1725634065726391389074736412692223274232951282943938027072087692569911,199038747486211618409296525547391713310806693586400643022503046223828632366398,3451182563407751462597011220244593411966766109142414604259978635537761,59061844491225414500895187246776053820179649865145036809106452438545333660948719202895177447408823706,14136488672320271093457050588030893740789427860599632951994461224169795068,93504540009979795837225600565008125276173447402598608920887110295296995721747333491617279]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1582716560727634833122896660075709465795973482284891682300153955766863585445759921289976218190767150508243751248552299297165090136957416734734681566219865697217185464825985614506187393071265663081719489663534410801185577385210906020009881282267067743982223671236193716136683469262705753395227096102499837555413905458803639270529836307177839758238556058377034017445578451145996015565817183425188724807227748102838329922595057485130928096617489751127897549144129310056200448593673685603594049614228355259329695790376254354462784938064079881592119489475748207601436214917596475158393871966898204363409794824213785467661725056253735613749586813010014451741424872220442060533952978936759101002623976688058493158497048652972201182302785294578262280085545907968813085104933991159544283391349134970373769660554109304245168040530576533603843860307357796931758111761495480393151444553091912617357975726384273796558407630080826242350466111217966398402189599611451179778732242182914405256790994542636681058095499337397114379123361964259440324754915426771633326070095652237118674616493089423393355116515142699510938253885016861080085687274562736077441034751687950481942055332740749099281267142010167966711424202121376140789120390937688427671590246482525361947221682412951326063816878473471952583779660222377453625164261582462453606112169909824120715870607884950824422505276031373577312935745062151722032561563711782643674559972372843800618133798349997307950055739592782035763403752006705744070492929228082942115134903193987108226104640985976775665065327441967211386735763748172693845594459887122432378186388275859505704893946117720488405084109601901329849322401647306443709468067008427938545215881581848215193440603861309690959750368239153200854869786984370066755588481318477799062877740224607681941166439511840984302684067854224003937296480563471153748853766593396572307066136096806757211895381395120112899712107264393024305297530818529448481596604337579829859272215482227763217971065533866702032111435931432582696487011018164599395903737965955818825759716391800495563120937128956121122755528189844983082388635982408928154358403293090545399038975939003431752388160475561177339170371874832550959390747944065640619032910916156727312951383658167279619339190763825685711096125113317621337224513872662732293678202472107198666783435557759844554707365063777471208498565921941439745000799615923578620347708269864285088192567365531254429002826742328563854595660155487519183454759802666809715848690760574575430004564132498105165410995452376201765975021574439632137032567752636672904709500539606452249138267974586415138346399213852768801782871066480835937833487453545645559417392749798867394697948122254210558218433536929442289287518538265222240102372999812978916272609258853880189108643765657150436722029663846431540627563460844583427553622807622260698630480926370)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [231604940626324243564939387307782900123612591689981287702597510265043750907416,166171350073457306536847184107223805561,3138826259910951472654274881842105190046477606245412269858,3451078885571273796233786162130179411782294131181091095890491938861055]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1734990598900394628876521289281402230518718980953642654353386783521550164263990069371875566984471896057069096334967169027405157017329669944445931503227807551011821584302733165950731917376628508339049256732293658372358929852141052807465137875737658997429402245552077728314910872242646250283134466686962553560481052442315432773096509664449576291968113375661465536992467199320605141964801890802026104799626402325147315301685902995113777001476079606204934720676375530879891422985231493754965327529844162583835842097916252134767465870581707467381908084623548628443452854806941610932995735740487499779269426270269982457089839649097788039498662601042536755639194379681907962601438517141324887097592807373725064431942735219976642407935031478866467390690486959064361644561093468819771789168611916815536854300277732997167625838990227138546838111904957368870459884005966722481914941408415138519495563215231665095323944291004898928197008742133497573362121811072849344556114947202804546718856943940776632430928840116229464559678197698115977208429425400002558302596834460684061187271214360067297205845202893914871680444157361910180179943683839755801264364971697051672334760241771950239616677310580828378780792679081603005133874310295331905664523745274144347159346184354241879490344501944324888711863689747860098918513270415629605840108111154490887964969622994932784959162777961435196920661631430318229821444797732367652489314560854307233481258879940072407794873224266096661228299503030221959553450973803844371084598452774398031495554337688034326145641003058804453206004209675616526245507816912566660366887927348049925533300139745496339869446946024759826926391314322368181561625414753625480967583347904459198806990002030901218542929759983879820963144016389827511503890520393663141497593377063466869464419126649891475096306917325776477487808150696335051057551411493610978923234020671793128423738462928860796562155886091812662952014130411451785183605933366699630410943053729160929288830768503256824727830556310094374488160130672954626358834015163926765753135925642835843483994720783752591835969158708062729338395813829159654466678687686470685370282915322146201098761197585577209642326607475718597765401807166083518636662601172134911350351772000591259718691964308097591530625985231942521568319747711092185595041248536384492688261967261509166145645506509465480427009146189080512685966744579660232038395383152363183941442394763709335359372028053706641943774625192457862766509764885339597490550244449897870870198091800999290851168705107559375403616949701303852598569905513522140980265211155141542587287113001150129915643097330310125071134089942883909992274348201330488052490982655773912556378858083416527037621727725422003427013514119294335278424456013329164785546533688108071635094076175449357887141724742688754881807692969969)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [33617214063853849655782499789060302158429201789218]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 291 s48 28672 (Replay.Compact.unpack 291 28672 42342115509583856103898689157132394196724972746224043640459125453773121206306367525953558978048650662590503800691679026095419496306315554346130809161778362467292854978384496977130773475548953482713674695412434689322599418307273375811462337132259857995763230554539464731773108294983823604382168562395443016433725436788301225852096498406310477660965914845466917611090337457778178409787608388212290506369813480793794345151093473776020279692615368666307780594601756082152846785193012785996972964858042810094275514960655080069554127931911048267308353402270319052633252886630064634802943178459845379388101085362835490891533881895045200517889226531444702147509554861929526361546435550448226605410622271918746024477253666322715699216738177869937424821841158207670597314210750309239160785590284506470017419199262033536864487033121092300908391628877457929333160041586926370288721446191262954171643127544169421929212696465709158594072011720793998767274593597733912502754988010562266005843746659036125536919498645500953187168702043064199273809604238282874455536922438246993111363521389577452805419929482185603356352564213953901059824564883468999760589538013566814605261191115658973423423617533668026895503283092905821541182186643622829205798230423151280402202017163804304694590917818319572749921954449577800419382001083486511446173021480126901861851337139597606272636217477714663668487066217498310995364800655923502825803815280530921833815068653322222584751648296086926303652657785463163148173921709031943509334965321103261648241617122012462674566556314993910036076750580096428)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 4951760158655364999179407360 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28962
  rw [show get s49 28962 = 4951760158655364999179407360 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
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
  have bit10 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (4951760158655364999179407360 : Nat).testBit i → i=12 ∨ i=19 ∨ i=27 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=58 ∨ i=60 ∨ i=92 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (4951760158655364999179407360 : Nat) < 2^k := lt_of_lt_of_le (show (4951760158655364999179407360 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (4951760158655364999179407360 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=27 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=58 ∨ i.val=60 ∨ i.val=92 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
