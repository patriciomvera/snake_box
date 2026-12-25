import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,393666775060500,464035519238165,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,389272487235613,406864673280030,371679226531871,512417789546528,406866820894753,389272486318114,512419937161251,512422084644900,512417788629029,389274098044966,420060960624679,389274097127464,525614076891177,420060423622698,384874976874539,525613539889196,420060422705197,525617834987566,525613538971695,125359091191856,261699070038065,420063108370482,406868430917683,420062571368500,402469310664757,420062570450998,28725121079,3268289863133344099724308058168,55572860985,58794086458,63089053755,58794151996,63089119293,63089512510,282920816622902522117689407,178141555494976,204529834561601,459650896138306,486040249208899,521224621297732,459650894303301,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,178142092431436,244112790097997,459651433074766,490438295785551,525622667874384,459651431239761,490437758652498,525622130741331,455251237245012,525626425970773,490437756817494,490441517404247,486042933760088,552014168559705,486042931925082,552014705430619,490440978436188,244119232548957,512434434576478,525629111111775,543221297156192,512434433658977,525628573192290,244120305373283,525630184984676,521231601340517,521231599505510,525629647851623,525629646016616,516831405510761,31947657322,33021399147,31409672300,33021464685,31947067502,31946543215,31945494640,33020809329,33020285042,33019236467,26577834100,26576785525,22281818230,3664450022650534889795930886263,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67384742017,67384217730,67383169155,60941766788,60940718213,56645750918,302267762492004626020765831,274910391472264,266113224183945,266113223659658,266113222611083,274909317206156,274909316681869,274909315633294,257312835670159,257312834621584,257308539654289,556419732115602,547622564827283,547622564302996,547622563254421,556418657849494,556418657325207,556418656276632,538822176313497,538822175264922,538817880297627,279308438048924,266113760596125,266113759547550,279307900653727,279307900129440,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220759761064,543216463745193,279309511921834,274910928015531,274910927491244,274910926442669,279308974526638,279308974002351,279308972953776,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818314645686,560818313597111,3723878398533908750322635641017,295011697808224143180173506,398064284766408,398065358508238,19797929666750622442888318721102034,468440545136856,2416735833167861125340178551002,468433028944096,130083280804198016664320581103066182614669075943664,3763492480381300689685440237809,16950504684325989337030410764894259761806741748,27585315141255268490995351576252661,36011917996005155180793,28883389355891336869634975299932410,345287726633216,111413072129,102286266626,3773396000105323967916475683075,36750057930947762262279,113023029512,102285611273,112484978954,99063206156,468434102685970,111950074131,102285480212,109798592789,295011403236843491831714070,102286004503,111412810019,3773395998924552176819246731556,696981374102783361978077160749058582122789,101212262716,3733781917667420008022474756413,236619865813851644096680911161841193283,32470161148251430588741,1159807931250959254224709478323100382433706,17282603826867026243898903331508664,295005647095979992025797049,696981373615926283982748220930853237166523,637615539443009669993906192645698496444154220746117609,682929390850481963993982338864299078155401823794376744947095867903]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 52039874956486217808786529860056072709865988448182276018094281007437310816102141531379241690253282898612030914686390699724130567183271153347007635586878042986943602634496868335626952445044011628512435959568447986416061143882595504616032611861839329710736097842399486789858910181567187116161263133194513348560628259751491437847984231938669301835630728954173241425983107940888070117282363216507015800377025003272782916657627190393739728161840492586661002783931458891057297102259828112553718288540454420771927719620835352098835132604036858529541889114415968593145027470169412644500058609162716936730853824121046622125276448654254508682635833686408013426512703463449563039702429433426911388702430433545098198927594726813172204910114207007923524596767803186015341150155139717155562831644728171479587108470390458558336352146405943158873113698016052284554571775293027940614652028997719013159480938697671179748094516893296290981769257466279784262677161472047523114193800864016580694862350353042657764144240608350368869148809389755785677018982279813334425390415987407310734105756213858474149524404782767368508080724486446349945797790325030976740822294135722684282090933679034248275562256664587226202025413987864872463632991670032746276882616873423810964211184760122321911711659349217612395581300921421500769612929234307099603131210837895684014286863594096300343736428445593767264991895740227020982080439735046704422326909720193523608410352019540276626084999607255988639839743639914206350971949666767210397968641347300196999260767439808996936847503026507077779138697496435906485899733604694103756220216954529619157663931458820495186604494658808119896175779455891381659576916112049534604797515831227298105845140429674967863533475516890082243655289040593037305068027183142603887477139120499742836770473826878906637963173192593306306485210445171838323513463015238274200916533661408962991785616314347247733151294081506284833307312670040431444305778994628158657191644560680027258736661156628579293665783802151617906366783034432603052365696236516314992428999423460157916659211429382223369046687408500510248326665000983925455073014393994335373166675921011394262001848657990087344775778028395122181669017591844443795315926671272065271652300558253812653082842079591842463254560499788054103234673526190593230897735220245482470877187485976766229234923642399131454886761402293779937564001959927999691510684051909660907036469023858638683138026929723163164071072096428067374953861673251690109230327907451246592803691119586830366634160932808668426666274844538669905319154594975193611594921218347323140593662984922221311369961234843005369671008100574945240300660358774606708952068307216657279460547914962120820630358102155327158856660357163253029272039144538728728295227613628569521024306910884366625758826041556132589202298784478308798951487938500844652672185157099929019582603484322908092830237389123371610305753353266697813987454433630651251230097999353599264013472846694026216255616729092024896195921184029430677446698505239769906932633584076587859800192495085091124856256955114285779422224900173107416230474435150191885444914492399986685532175267452054198786541335690150007498162475407603077696228731140488921982594681205850321045185209999335207045359703271874503403492649860767216319692073321678724871055204538574453531798814304745096717685845885425703191370081428249023437530573589350568547118918629383604980796412003586382488686830316832990891408013796804719425297613941276906736212322300608989828441106179741888032792668188609020275710925150721019734819778900367197248154257174819518460269537021748522529539579150940003187949890372411444847605542348263077707778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297431763849446150641553945,2416739461273719718727813075483,101210690088,1239237936830496404687966318850476083281439999691231812,1125505342520745533426926613802541008070635031929590345,2828570663971066442,17526111580727840280683157539951181,112486027854,101211738703,3733781915305948501027127824976,28558900489821458297997672529564254,3763492480381300689685441286751,2069153403848387370242970064074012760347232,110875087457,94768960098,3496085338062165424393195033187,5709633288407771148861822819547954362205278820,16771341991252068620764123024893310239504110197,3763492480381300689674971222646,3763562598521722343127789736568,30831174205481346995383677681537658,77833928154670248612746537212404986072941634196317,32470107067667943396191,3723878398533872701730917684064,30506011840789485334709264214954849,30506972598331164416485742591906662,3909597323735077735,2047282957915789238776467919638220951425901,180787746176536820089465894664525353845,17850630138011716246702509595726717,3909592900726428543,111412286336,3773395996563080669823899800449,696981372966780231897218115868670190162819,696982703574168056091517517974264265315206,159525534553754731898718516881628861321,5395021917558844538289697241334852663936341540814390498247,408124504096882079150958496657418152625595165339947898989339907030,225278746288206688644942910528976159485257312518433322184144513374181729670120,3356870477337817923172761014148827204744334017674576405922264749446143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 503110051348186926983380831591286584396137892928163106729474212835728677272365707304290045850125911639697138745993198075159085198227800582599471070786472893360092602105796038753532044381984042767756752791346788214291053556489867167187516218518373116291740162607156570217746592189079156974833481400776986187591330780749426134408797742072149315561177585792617085283910538400162808646962101620000146272670813984287055231905515507336186062555207839661688298910596649898202323294228622036919986265233357768196372360307580970714671407430640279984050312262101324894251178113834724078785626694429445661793950019835541553158133831678567297662284728521690007512216707268763692579678042606390134309190759374116777015389772661946972038062832872163499495377303256800177125559483717585397724428523291076822192414348434881579389274502817953183145514377431526856936232069534573559257305540472349046683402908284042506552234354969999642498871246222403581781142307883686304754863936239908126350606652783966894661029066308789013658803812106816582756650269242085618020240844668521415256118789660153295862339412866088244195312243481604323949865912417641821320684951516773397896838323898351112795741074057716658379730288908633036555364013003003349268847738258732575096185056782351549095393964840564540335231646867216744034566114767362587018506224623284006815524600582927071331081791963356714935136484709352997164043212081530115182469092627904254132017113146935339897581707941573747861083059755630782844920045551521787565922403351744389456683269425685108699076751361795680506566526024847507322633782046178269305715802777556756699872652056514398939904337184285316158051028326608746068275297782844293323710070920574302047175011568010388735600774761877448148611860011353848144427646672418798330477146905506968738483692920768041630993261310742913457486092632671236724287567804233966495257355889505138603768149038039882322021299354049951745321744682856636859859974065313100166386078599281938269746779088104503554904818326122414087219943980858621292539387414605299168488484251158768380459073630169479055098003205378750999845318379072303848391620133132216309402789919643695066470092601161534836461662745494868117662796306353259267985412593572705557711476018929892573616243069193193808852079272797348344715289609816387971514212088377197217438312946695638445210326560653811680845361213547897464644484495201472162243162570189117005115582841309951319495701700179167259730694978809626632204953936192213810119688562771064744718244278033526106255262598328660411610976762274416057520131307540419147875770622358461094219303393682127285167700303287287431930376680826950141196657936342593314086084771488847369479688211693764611717123209925546625720370048304337163557982708630322962714264629968780466985190516788175517350697572559907602370009188468276277842466481382520021073478771478737488619122527302845211998058549231570521981)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1159807933198179540287940340107671271937088,5223331519821880265242261633141453605927195000323944092922,10705577402895226992347561985749063910454367484,4179440331810156906986159478019,77833883553200457425289201681381470127200341595464,2228558062140731386156382590282,272039746196360535196996945,309521907741522755330184530,658572011599364819281330178414218577865889398383121796,696980042846328713859728990309547556672902,2466237714718169757560147809688,2972668251002508698,5223343505963566131415118930689320945713636829695218226669,257530126738967899341624815,73925256228560122386017339412284554831994008127957081624745471]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 96308693439942302236773566456700725409196567049679738501233790349241772433853197676040756914040535141540892209495987252603698175775769427657895906383166858933803420636937478467506810804769807697298128422650132396536302085337740868790211576086951249085273148575607203048572936235662362892895048826202108550087782081586550371523984859031186575972502760366435137429299042343751926885032601071950668241218704864755754954343618482995771082460616129576273646184600337372281347913749328354554642856434364493227363898790686939884001103406326959308837199451214217501337923569574114830032673971944525289130648225485970344136865581655715576364598208080473374309151139684491182468337847298842618071176517304664312911280840632369357168687902325738711609049683715557591595205584959925491995717385942387267392371606215602394218963004397880155847158895897712799937181586573075195472549779239621775818077962042270822821284918043391182087883779633432636100183577818563032359277738312361152509853030080089238394627662389501946286249216409883016262868884896350727163602373771769801296007791551512884865359591934748403404733060112509210815878664365937210499250032777622087334494247604505441830996041631221394928351202641137765526472854283921019322437488026679054980170997873826599185904704080510941314325065560223578362469711713641138305836644963875896310882574606705799221358533977068435745559543575580407592714966510404096964086581001408665353927547046185864066591450212796138239276645158271582136731095369134013567945863907158351462746448941420735422616817061930488611263753825678847921408928203900497969272000306731646434819522857955311185796266780288106292258212160249061996057270007297415495066123049849782275094620206434553797866046151056793788137593248194850262629973792445109792944811508445259056556981844666839260378392870365395830812039455666729959856397800398532106158178792895171251302053698927107682648299780061210227406938337109351704293778984544873885283890382981621825283819944292404223712333705716145487289861046589375795591471886665478008011615147617462939707247708261880543407635619300563430275437479067082123863800231493891477791681845282053413834565986252322377958489579427684914282669031023544290808742433448905113124631570230062286201105819171921073472230317492270697271123567335101804115804618817020899823258190464768396707366633702323841088677291591343138310247670703196441953378098402605555788030589870616152530242822251047619904337171817972780410101123465005228271349648181971516526356948421489371403015660338596431211532372163507778608846261935245513197151479504218282344813545916209051406626453610984913878772686598006529443276987198941236997235420980917526514221251651573250850005616990387733873311800923627078025530686019827194327078034932976316053430113430175929774448033032719339290325156972)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2468265072335001166,301055737060873274921719432,114097165962,2828570663970150027,295012731510465797989471927,295011255230437562432755384,2179001770368223919152820295354,637613710826493975890227733662389749792972079733282623,295005647204097169408268096,305893801522573226440169305,33207976830610420045660,162183341597344095097311435444065572708,138853539469905245913234529062049234633521312438124,30506011840789780536686226666985325,30506893365324092436534248543590259,3783299521305122734864689207156,628658273287132962658164722570672095061970316180500407250855958408,567352831907724,39195907984,29517817253581004347281,29517817271173190391698,29517817271175069603731,324003335781555780356020116,324003336069786156507731861,30107896891158669957014,30108185121534821668759,30108185147923100735384,3134852824983639962,3711313577287063452,3711348765417248670,26861305980577678694303,31583672463447323908000,31584104822205959608225,31584104822205691008930,32173968282603196323747,32174472690159777060772,32174472690159508330405,353021097515452191935174566,26566410312165588342695,33649960036470056163240,33650104151658132019113,4143711926126647211,43978947499132458473389,43978947525521274410927,3351060798986622897,4215751927441758131,4215778315720824757,4215778316257695671,120960507811768,129756600833977,402469848455098,411265941477307,398071264024508,411266478348221,411265403557822,27452034198080779261887,391704363136410020340701120,391706724319651455163307969,31289353326164871092162,33650536567599693699011,33650680691583862577092,3855534333513406406,4143764709665118152,4143782301851162570,4143782303461775308,48701314078768254818254,4215848693592889296,191337842972625,200133935994834,472847183615955,481643276638164,468448598136789,481643813509078,472846644647895,481642737670104,32174977212080062011353,235322603575258,52243088967314674128860,508035851196381,516831944218590,516832481089503,4215875087778289633,3486349876588567129161917798371,4467713782164789220,1393958758249761290440636549219833219946475,3486301506421700763513728800748,5983512184085791235482283689141114991861198765655697790962,20771713134087215073809799312283637,2047375332365407694500056957029581749098487,730409202158910062925083458147108763654931484042467321,9991915392406317367135905013398582682388011007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 288201478810558467357577439446312556671395120093714088258393438870402246589621123077546830915566229343529643927608273047407515030282264079557864516364707647912680980584748652820216142565135361333293782537662202558420476191247011889623610258214216521395733710176232389029005789111305898469869869840676593423429980770400700645099889490870314851568934388203722651404337476898547822172142335641555453597585659535448476913836201843424700782212731483894846666019896035899573994365763736430952769663285780809268270728972403018075897979395343572082071257343258395869911913493719461584491623642761447932927848431477574557558466028194562521344158858212479177951009010089219341933991332894402912968383402721709285138082492550527062680773343848978770268718993611777724083701124977815515405053779545397630682834272822542332795193139964408502352958627692624317736172602409014537429585431856497833000886933514414156637716355974928115392602543259443357758745960111746582153744629604306506539299035391708906409665494489059995874048285767273969028852883265814798492882833234262317703781058400801022811517010791302014565603537389634387392978035477688073820794946731973368949924474362814490653257724056106844833753375104167177811026900753405340029019816535242126109783385340419409374696346955730007796329171665776534796470082488181988456864183070962354471641642618253068265993194768086303855081809689126196670762678770767330106989630967283210004104040199553195348960764359112253019072458945483684781865824947818139258422362468100588504000362157839150412716970527606147318509072627370060476803919264784420863509019778296291296486076742184146796438918657025945723920338089539435928740287511378494734590853745090580770244445044352200905344162480719113009212595086445808761385657952957196655509964310362479560223606933232281054298973384586071077320717252467608921738295546423382609292083526576854793207423384739632517155400859834981774068598136535584554930780165474905077000319135045832322679864086200969381164784867890064322522662318494812089322794003601355691812259059352179408259292916341390383177948727094505411831281602416074777863491650041098797093194405298593835725392912271734578186491023827264081804555687690968013409398147412161059339334685865359390330581666731233800729453044315480943627820601965549854436878104567466881215480366384169196406378485368282501033005215022121989213163817369866365851691854343285837412915582737250101214400969400876013136278787749220921904418760132392687792451006621529034742704946880400369583564098190052133232261327122831726300281493459809196954470061127981407102555079422209071949600351188858540035212063744845517192680798489074794771428753882056892768782496851671039521937954153304493658392516953491960337493802162798503731560280450324700500023091471516463351972060129363748108563274457680846201013140757704301685137476526989477286208590516586117506996029358339074972341702213972648100686050563692831501336229940983531425641788696541514595485515801399028187862097677034256856736621960632699605133267648952919838867505055657018110135972329154119340088298296524671208)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [249914660988658786462498758542601787413,4486062474086586390,49017520290318494168457322011097838443975129542693075852925240,49017520299304172279199401833862337962794564797743508289689999,93547479530522019664624067250888598668719336364435,38223563444901229500822,8600633093964356975628342196836760,3763488852275532137509664201113,409779651606661722790629903326234677796540044317397736684901243297,128627398491811972173559147576616383868773358836131,295012731618618168333965732,2416739460830457272853517998502,2535609513438380711120368277927,2535609505025602480425011157417,2386981745581888718978416482734,401549718412989304094441744470309413527722581684739163178905246205,15255038324387767663163769591778061320914147839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1450728954660702410932458500432445200832896256864133001035818715515907696706110446639280588608600109374725584292987768450373840255782879684258396935527918489146634370004863567896896075636195315747054053475632062556548287077038539923029518566583138568087155252407108920302364552018092614842466603448413107174346895364543164252973135542599405687169478627724472610705363321352984937233834790962363347644573243592471001243403377767194258613245198048474856111016966955086171239698877441130112858603195027246193116094193614709337895646540180649800211227540718223659457275215816216301384868634699643590149854439312434306648351862977343897412120402245600884622472217802282038904686161383399330741247961719388934158741731332832572218624887126273236508476702499129098927975388050352077596183179573228999137533916302031210080261248164650262579006201743483475179098384252865376633811926760764317636551241534023851629796909335752338128059866260976671675528936040207518913746102851314195228274269093296576984049493447846951946550874674446525514356188429797979453478145343062251387331432583172275319284268049602234858122116515038506949865569440175185996632977730757610953261245878116591424673288956735839041228059935949913446633034140631179489545716923979405835200242233943627808273104498942369670882401093778913515906129570462498663904725585363671214719188274807362135477356715342883091344198790308881796046030604453039701230035301843033086408535975916569457516984691525872159445370507332827489319633542832053214702047876343643725869326751019560044104100817981628475860261919761560522705310441537573185060069421631497059727913253719530138692694600344258943254919684877956198923787282765930246811649385709440059201410359805772166947552750457052804238119751648711198059698215328319825716131463218896919062850544237822215649617484936204408791142753012624960422794560315529161453857881360225170534075757570804038017673297647826723370369097685436169693940781881139047239496457095402351831569048827439869541638794255534695363537143603534290415923402692026825516917690817149488771029610664886060180351076515627263100903879828450649237953177184749119515544837074874061129717547157020754265327404102207117545672303509497440528690372542410572513553265279393051239716151327755289000520762919088000041980838265604367462070715559480937366344151019579294746749515270979494633140914172995099770208806119428964909482271802965538452767946586323924584143280954484561618018816068202348066321973291363672343825473575401898171288194151328955042858180730049022588230781432049983707938557314138821555519005112111670425034094920731937682224426820386804139684664690316103231551682573125265147038979300111607900541584522330964958499095685540643091229095483077242631187504916606400125041688919518116070068)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [899405343496742,27747505066844585657975389919943207,102284433961,104429885994,3268270518549306768395345435179,4060585995976298829747195681324,37635699906033354152544,92082575970,20203696715578226576055978371226213,32027385062549857802855,2416692306082340262381890443880,2466271564641497293737410828914,20771713129250330392972684065053302,2466271564641623431916009691767,2466271564641497324523736406648,301058541002038669656857211,3763492480381030438512956447357,459410703171527897864084095,11374692338253528000999674354067571808320526984,393640733710986,3224852227480263308,2416744296976998177242364418701,547623098325649,4060598090105047969224826231442,3773395996563116707417011788435,3981650504696470169,295005647258146966304594586,2416686258943944477469627554462,251482546378110312668207775,272039746142385536235870882,113023687331,468448596138660,2416716486811801317281138252455,2416686261453242209024809802408,36750256177291491482282,309522645467146318597036719,102821305008,9087618921352024811394728581339828,265987294976218825673775797,23762234893601007639225,27894593875670116113092,4610216566396860002018331722029716623252186838245378300668,308312834257907733994904320,102823271170,696982703574227489305465317472948042210052,2416681425749873643331191479045,4467905097188940551,2109658994280714175353414523660,1388496958548881500465190639003944322734864,5983500205251256596994246759570563454967895632509373914056,17282554262113215648920859410340812,2228549600840585645072318110670,1334067067910812081908337646999737256549357,46495757984106680524139901050063645110618329371626688482814673329516059647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7120257856989285114477252355337851982795796860451536836581988510834406891541847930135363238133183645802862615506362914495456591803927787960716590522312648817580275461344294576728659120272738391332047557292956706814743091636386602267046782626979281590390741391090696881967572179359431743882439168243006892912732441263780754307528383845768334749650652142943964815679583121060186759396580617955745014258076030227805581733939678807547763054252636306769824959210789879748120895403916974183092698971358663078840032062506948780258122530332919698576685081431525318322086650645707033150544666611441406046547798458997600678574477946854163051966622416319687967511195453774626203968641976248172699239202381515319769592249037548809587263329442895785367830534334291542683249122657299614535815195087135898130503707876986101578940121702943077680581684108855373041428716148045391668699840455670348480325226853702307663685488919628865249118474375904499472796303086458704224277300248752473484070349028643696669405094897393401133239877108082807133734464987999062401153929574929035331792502581953883029279441306269466554466572850870810086530520716363951622151538699833509165422667100167075141027408199418770219449804267891877482865376813431551219378342205873744448491250511723908304495394692627023173870378686271605767608408631850651753154771869091310423521776571998602667129754758559289103575916788136379389338799937013664277181881493591425530928772478685285331892289475911959487871282210480123613651051525016433014631614615952168174125151959828591018050922877464009245114829260826222523489018436729235040943695390704325277420225155993355361348292730104697835023733095089557984847886515808164358085231224510744329086024694164717610299587319661879858043395303549183619662473640470057115895192143729238426292504580679469076249343885559051494426202399047224586187548746553949120910897843066825684372155358583859681656749297806973796461513174761758450181079478021097079572561805243616645483814458677333976189079312742590349221872237638829586306283908569818999451883920945507455375631417403273236517023124760853483220793204589831209057203701354618943906897666667399582927128445993994728344104611618115656966470001150971731855360449316487304671799225083548181928291942418716643204363152034341498214038778640539677341386758311388780057921363887147704584959784568778879445687145112900176362448341593089800251119399561959705312002332676389874540392096745952556621941410402878917417529509308595549841437126792698667759097702139470255811921776637084192952694271284408524536760009544358333212548522302566592508769126630682480096327245858732832985377920709693815079088845989072413861068588898237916694408406809632331237233201810128286423884694391297552573585895875961323916533246367112553390679600829794307566493078408205726327635885556931394183871628221879214824715858506219225031491396419738752804839803973202937375629563665341843479014225708047966012651639437708906329772340176109348)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3405101791461776406,4630230433353636891,637613710826493963259965575756402120338099504591019066,297428516934245611226209339,295010370129103360006691901,20771713134087215127826616226356286,309521907705489559727774783,2535609509748563508814213520510,309522350427347328759078015,114632465536,309517775202462680950512769,2535609512109710710468713061507,37783526058004213341317,114095856774,112486947987,3733781919438559667069225147541,2525698738978848183778019122326,3525797111177821447951516572826,618753105612784674253660750348122485715621224846214418320229964961,48414231845978599564413782610707749486883969926866348332424505,169494257635361510844028435956245077306,170161711675713076072135289223885757785,2069153403604909313643881680776333404282202,33588908374265346747397268000873821,18644816948055354893141433898491290912512154977,413467241823056553006800227,2534754000470304788119242347942540315270222295070674797215154705834664705710038379,20771415992205140432098727211343218,14632303753282401499423077737236937551231340624657860408124052232842734866326226083327]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19177778681269719555822961086950275824938189720570313765943110096806673208196107590900545882358443717188662647527603611922278948195094011595048368834275720648515837828834110293003142913991181935907026057133467853537844616895791334098885612091699331486128962373334167236975572765834222403586986085809666589047998080660082493581432750975206895810231118429135935480784780377308785844998969369840010050822167761537186368927860075503166206207806574034367130575666668416662331512604459981804620044686293315747318598809061560262978455514529919779196043129190842180888619204883301805715069998943979755314153861078039674162352115041899935739733901237773384518994807018123085912286536064101229880691645649957522426497705102335142127142768510171131340773897829679290316204615038720346524709408246257214308660377799280618238381988659181826181776876012308844657524696500234309449402391491986200625166006109725213339719206650317795925689020949804680076556674523985219039076168700521520790327804747295909763809368730163084071222569825684833215367786559141067442684591628638067004179176813687295206294153891767936037691205911940471993056904959449321197399979200695083039249338132931677226644558394529964436975218882070161279590430051282707960868531150345057298376623877741035638222065259108753669226233988145562634908713795417169782331410614751390814837783361762579462835613765651833630359738004335767016527656241542028969798040147039871597208151205480681428106379925373775340684771430317087458058115898147148844154838618261770619258993874235632252982127559006335084665998612539928667988884735734750733069552550606118424794784222861533209983867994229143208086886220034006390473409345788008693472053610645992101141319486623092763691491629939783006531620487671317106445761935261971740391998341811186575103984701242203932464370714290643134303725739582237084781961043361953386535105984953078721661324236407089635253300105777608664702135714154162885753233706999838117359737871235407700027214725080125646949351538863512571427900411119905012213183955237129191078435911929243327589702980239777270128676017859853290644665648100374240108991352055435977655875630480322239452551848611030771089032995450471992105521151881003011247008139843781001832822116540959161451584774246597169612795078351814775469825832199415061109894147729343361975198029656159579050642850385517979552852748239138394278810258043685802263621617855453928480750990953211634775346227094382924906271053990663210229480205403895611629834301153367947470840057566053130041001791304265118917509685669350883340511978352186203631957626662952529700091216718137091972914188872704646652428993211786463717401691208162957595032463275309885795946035602995911325565052150064423212654550157812439364370171246757086433127783666916271259603650719620800947449658406224859196142098893576028464427061965659717501)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773381491076774974126438882823,421299991484900353821765172672316331034966250192962370689581588004,26612432974071876165585884099517995,101211872821,3535711512562530955135843835446,2416692303573204730794384956984,20771693319789193640304440762834629,2535592584787088904005767175900,261155133526665655663468254,95841591159,113021460344,309522350427347328489660281,3783299521305122734864689209210,30992779768962932714081447766335355,2416724951801295813707712208798,111949291423,2047375332365407694500056957029581750149037,5909940405039562068286177644250920534770904500446343340016,275167477691614204853775309866681638904,10176408005424633389045166633431369882880336413897267224575]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 74738937151837738109997245173939783177506171444795677442212096419049423896755470154594712570189454179669772570157259342893112942799600710225799447853031515265944885573969469081413201858125020379313438102096756058936911167018461771116752486777874617131168644397366594742474587723260206527351265507597670178603031448308989217496253702174660282114832417380877726744131766327353906536186380511312685695932270810036614691078506979529088445219020092749726868473950142389953750464720790322528437915920677729281283350877111584557151987347535753346364228373675632431633634982474042162797873661043625466010053882420514223637536990073270451599145209445982012459591917685099968671598224036549023663785230201637457455287443671649571473740702549626551508982040985026179485041223476481190428249125336226698178184539982181456721954765237425269954862217548919552644926228264571072824778969160777685052751155241428171129327306748846579038386802695236444432407434412699635135941678609711601198719712415446660946737591244778521347636622142587056851977002144857129345936312921540581094649406294976226146866495122938458192103642029415098504225070238987279943393842037149248641558438303215686414307270405149351255854494230126213542335024092299449339986877755795397130272662157652824056856757422163323305290668848051305385959794200253340519417490366384513631639294324851688424892612720682166643898161409073038558044204222071887103320659152489457039628480949882751178673285918291026877200383358398860974606081818980101859571673287800538017276072069428666098995648198494835077193046676402386638136210964449161892257258725275927037356370921799312737598977469161260644094373519337329493861019316245802744861378909213774443494842904415750499146076739740337193464928844012322010129418346457949761508982321771449004240241823403204426566477196131941604147441356691317973433560652125172224322274044861761882222286283223793965008589013984928467912752845844412108485380812488617193113979509863248233148406310237244165027025415586373085879877366324189902635974593034012463883046776624088321449074553604105177952224863063525853422566770668904717286849425932564334272871976626944133045502845583515990646805549891208124702506922444940475266824130156734488092831048504346437856302778310248755694428835679390046710641184494692557410280009966931621149576704617800573529525398856643410887911014329874360822084666682818489365675321503764414096353099001359966249495748175416009471575201309886735846025884602889908485144308712724257660847006279687918613947976176548933718956613802791417771083597899354008481942988686205674935053583506347882006039600645448574353665458711980395467957706685057779789285129161676305672637090892480458196192857482701011145849974511818850371097513843131602305085342398618654998150355281934888022239241152981518617446027892077760216)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8609116764865172951459556796577227566078402781,167502200840368185860295686196086317309,2900663432448319743,167502200840368185860079440819627008259,44196019431904243971509733399751404431382958942895175398203894,162183666115859063912719282817791042047]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 40519942528689212514180142586534642425819105935341615586989207108570337651960588895241532975405338673635795746036859322452858266625943085008015663200499992126365095374170216044019939445425086854545069888808871753393393897502046319667270085899576643534862965915835170045012367093394568696582250209265026792006796953972087107164400847431360645243932600925452098717982358991183911052412636771145583686660402762057484127231809775007370350611980476917564058600798083400101281677107356707608028882806822491255122830746006609237987848569763468447175056483382233144784097630081694486611671251981779066395571775510469233856327464568844441029019726057600711795505113787569012312017780205376356730705924239034926417609690209746348027521434155366546109876524560761522050352052905837922673542239160218352875054093458385199546801827122066945178185010973332746919633129572147455089347027595369935185875962247750025097214742958531838218671906158531710493395571867059986017613859161566850021418754473895236770340682301261290189495014481801767459725373663274809220636003391674446180589893611692639161414663260854899172638832268466145425973247938846601701801635503382210207918929657882143702533426091955685333177115670954352437299012306857251483472582057435340147784957559695473192633471747409454556105893228530920608190523332602406997104192714331005543027330317693086610746070006295436996368718991288910882357570590074667124810957610931692041493360964279690433866117373400890405716227483556311907226931491029753771441895193723250262012039755338574531650966825176827719802501663645304317817651259444312268919831237154083882025167858053878324935272177483685165622145817696689974865421451546924417475293370845757246630681483487216358672708630675539467371514873854568048026084717844201691165191720139012430798230517527090807938388277472149088340156445212005571012424016825338296603134199183492690156291543861364373953900932614972008442842639555774931427051473157592090549738738782245831672207600282340540682605800822559478817176739340021181369996823298440730108225058545198194431780746241022869909689757362389208725090012864218355940145917747087767564579633866223152702521436846666842224376600636059658874834276274553740715157359010140555426534290324157157991673745913434984034695341676680460307157335942239617908660208256019546075000240331837043544861945264937065202153892395212999646992100974989701243795912406126342970696353772788797050243181169353303330477882544017568084126574571343929146525214646963364503036974556713562679801912074849059213708297497598043556484342986684153788680054673736837008066631383161380335074509206983349211613267957999709858434833405104090217853486776802602471518015030421927445279024694359351958899957509927273690739993885863206910264901601)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [637599460694630456391507559328322737046445306373349952,2466273990020326953752115192386,302259202013680962824381000,308312096280054001072415311,1911588588438081488895001272913,220753850550859029701467563077493468631606096596577257588595982043813509210711,2139403405146746744934171714223,376352120841972533445351104253024680273919699945008428533160919821308573917994,301051014243997462827770667,27585552831790244359244673040818994,3621230590160053043,8656304126262166553413382093269658752972187888434712126283,36750112053307322606413,295011697808224134318662478,2179001774795568617424694125391,309392422876734054304264939982211097184409051785582371057931789142,308312834257920928134243160,3763488853161065929439659828059,301051014243997454774674268,231611678348548056914145419072022524978248376397623237529386098841223998612324,110876402533,92084544359,113022509928,91545838441,110338548586,3909566521305736044,3909566521306522477,94768898926,309522350517476503427228527,3333000191993848689,4558164037853520754,2535607095586705378292838966131,115169993588,111948768117,101211349878,309521021829358088429118327,111946933113,20528264756611389824956225522443135,279293744178296237845062529,2505885650621626557101383459715,116243080068,680641835962463888170527536750125757375366,543216461882247,268413411711560621195207561,305890702523649436389352330,413470488450011326327759757,3783299521305050677269577540494,538817878434703,2139414284149948771611616125843,309522645665377284733543316,538809288500117,114634433430,3367343204000553657863777166232,2179007815440115920856705541018,4053725690921362331,2139419128709628192471013139358,658863766751302283940482779332308317643681,2828601454055203747,393664624468900,411048357058066173695501222,3477168178373075879,3477168178370847656,4630195248981484457,1916638458125018507984374061391177277514669,94767063982,27585225974511820179247453560251311,115170386864,3981650504697390001,116241900466,4053699299419366323,305885389230775280165594037,3733781915305984538622387299254,309521760131528172884665271,2466271568035752169513573983161,3367337155239348846021986362299,547622561391548,305894982708713084797330368,85078462236202976420017857306657694657,4053730104537195464,2525703575124884535462131934153,261159709220025824889742282,295009779743183624014013387,102285091788,3377255188124370147898277372877,85080734143383198393100473984323560401,309521021829358072054555604,37340551996459176797142,4269795122701575128,308309292032646041167406042,393664624665563,327668424647646,309522350427347328490185695,305885979526554850129716192,3763492480381246631094869959649,3763488851832684163550658044898,3783299521305176830838654837731,2535602259293131199588933608420,2228519375481486008107172144107,301054408372735064688075757,309522350427347330101257198,2466271568036058535243105215474,116242686963,301054408678979835053253621,1393958760277804162265187752561598607008767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3456662037911784596273139680614742715169336663992539520789610293024578581273933759902767913839639645371170615346093169861355200720334207873593641282124942821195024467180203618123403681701129898752723239857942725943575562526114245294066905296824660238595932508776499868446934157677267057681409413412933372913712324598501191857950136509541645320727168650730175750575344547293436765840141953287300331107305389510146189166445423555439971303084890071540756560900168390290942417659085936755569129750670143521416128274748713960510101547908920047542469523629856609484860727894462742524573850045706527630183320355839507798493140826132959442323808001469618431485124891885889900060197371044801116970230523080405497110972511890617109647154054097142033449040853600558806500560192385623322205610169579311845167093141281482457166195111290227322889966090355709797589777915859864612021778620459559820304206872521442090231407757010914853460488564895284756533162814023912335158759524797675450676942792697178865867564938156173279237962923737216193696798422737538121264979923510141221835601426056620119405225028971159424566190524993601994913843455332111202529733342902625318747494991028618416925056767069864240582378856600909423230796039371444392006022930500200642198615582048117666986842853972916915488681063706046282976897763059468972845369048388856481827611421375753804676971121927828337171957471826734413311486242640979423480248705156577454650165516553981890849036231503260756466534411647445957029607067791079855054831062268895046150520829657664018991355486288415132132743282796916042097919942267127815009208277119462211470424829094153577279212884618809641764242343045571321016201861056534450588421089641811808883441951638265853440024035297633829451228378604234776609558505523017336879429711752259488327597710746222828633843710870039936897949140396062015747798477671352290787765595771165560262037737968534319071767919304585819959198652801418556666739472659749530120429916583485142978411829561740554601409475782940932795202026542821540790482651594852182041620978801162127107744356878416750780895491684493952502656304663564646382414714579299982877548747294832789798268853271730743593926920666269700307898138010283544868735777123614758923240943010825785122941300735638653457957746261902747034647946546125355919488452946299219201802334293567325558505717898025557075945803365971410997927888902906922268137050177278580785926862378830886678070165363368376452004037042064857220897469870003955497394178972116297676853510574721313817759399097891572030747392078215301920182025395698865217091631323068359728698281521248684157859595333010157661874827322059023379117304298715615290561366064525764192071506426283557372522628618728290324067455888909352756638533411177636108464189051265330284109959892531165750994465436464278502593125180947141713995526022157383754634339995344138589918417465329009999846851811037877036364687118790145176308630647258134003114293980720211662943688861741478181440077233808478894198192859599000911952714989900029158571226030639821120279099607313560491541479647104148531586155258083345804141126714394641353485596386458164862447890231808241975872)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [19797543371422103634332423969350662,20528274693979708235415436524561419,15659604967093457588579049094685709,301058836167914263832044558,301051014117890070554485775,301051013685478532941751313,2505891698054791874441326797842,115168158739,3763492480381408725489834435606,2466273990020489103136084239384,17282524576943847496705151156921373,295010370147111160102134814,2188929472002876404135522214945,114094941218,28558890615315806443604149726618659,15254194488525728526929091183092773,37783417958417406108711,301054408534926234663265321,4125695326173930540,3367302095947641991225313731629,3260977809439728689,455778612383807453159629874,309521760131561166825890868,2505891698054629703074910250041,2060181287704392399250813887548,2535573240645719407059767665726,305894982168248144163710015,229723652836803212342010944,111947457601,3724005336778040008708385940546,8631592633838380870664563633047163689021517159170554307653,2060143812922481758209747199046,76513322055,2505848169197843091267099698249,538817876075594,25070296340731645169339422460748881,4630261234711536722,3405119383649789011,3050432971794649077610860651604,4486062470865822805,551988664083543,305886717450398385488667737,3405132584231773274,34399838300349620723728113476445278,1377628528437742151896590535685921410196584,4630248025539617897,301054408372735060392060010,2466237714718043650172706366572,111411504238,3773395996563116707419159274607,696981374102783342633197795423546388784240,272040188053505202720515190,261158970233148043407828087,464033369695352,3405119387944756345,32470161110855148250234,3367343204000643734258934490236,2466237714718043645774659855485,33945288105427861021823,461828554846755164491031680,305894982708768070848750721,464033369760901,227301668694507496554767494,301058098532389076026008712,252578308395567444243251493329087112330,459410703171492704633398411,305890112173789270858409100,253902021276796855387792525,1851340786573205404646491160347910930572431,2228553227175755047148752348305,261159413819881673613485203,631625224633317973171051116414000811091093,4630248007016653974,3377240671420984715371491239064,4485992089236022425,2466271568036058467073384293531,301058098586432271553438877,165507141783267514213567019254441714850,29517763210385475904675,36749247195020614608038,301050276302176912354682024,15745023091536398202709564798879574753651926215,2525669720921750189614031709384,3981527350535791817,94768243914,80757600544266084901756893431337685036722810922194,90989360890887612697430911022711485025384006821084,85080734143377154207030551772196119775,305894244658814945802495201,276875892503018377040209123,2900654636356609253,23762162853617411597543,308313424697861878548538600,309522645521213707139392746,2535607095586705494855033201900,309521317409670403855230189,2069142770024421090913625362110526580729070,275160580959274943605189786606227825904,85080734133502650473727616095751120115,27666474501114692461457323891500283,3369037809536083196,295011108088938316237153534,20528235079903912113953252200719618,309518217924320462598317316,170161711527160271948743985524848076039,3909592909584803080,4125765703511385353,32470161148255189771531,37783490024808610931981,2535607091159018465829089355025,4486128434318419219,3763492480381300687475947513109,30830500685096632955806379701871895,295011108088938300935808285,308304569215398539915273503,16771407327461332594139393022149968706108171557,16771407327461332594139391546356399613815596332,33798488866542830003506,10214966459026624975600966478395274782433781066,2387020436816935488611519833420,257530865419563517665387865,1393964077190173596047091837218573157541212,291385068013400438760285533,199393368086580535796344335724540634464,10304702164991478401066422056658275,20689949514393168736985282377524581,8519565310998460759190785195652387189803558249,2535609509748473419240485954923,3367337155829698741366789121388,2535609509748473419229479871854,37635573774458804381040,162184477164676966329528653120705013129,763347065763900121180263931021168461154624757142758838,308304569215398539915273656,251480184870609704674928062,37635663831053085713855,20771713134087215055784415351219650,302259497341747723753039299,1388520223608848586316026378875502429316560,37340551996411657496020,37635807592157880821206,1053683866360211352771967644257314650049991423959246302,1393966072005891313579614427823081800902116,25962603507745050052967617268819431,301058541002001273374516712,51428270743479997838819843187676236007865879743506146632541684,3179184777706134175467579647477,35274444571820121531894,37340191303813672117754,1393966071681343049367623747492276603758078,3367453216250228667713392879103]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44600425497170128069978801167654960872242773666374890255723050503476976154553437523095741747767959674449149596544032466323647707773594467456437656760969836086904871044787247160730687393178162405484189481106403602892666658171163444228827494547433548451724292996309415178673442116884805170143699110349331385396441914240536845304718149250235221695937175643545158147092364801355963609666696758500611941848291510639987696750675633856513875181316343060518426218358162634249931000755867481677613441897705687336404469756170480304998840537058978724852040331879298266812927099638488198123192086759571692495201811053130360458565663108294462772809171406825889677131264089260619755397841077957867070155569983095233833859433647531547936327446046449116320743373682937261745329549738175864808371654788046047778320625653318407823270034609062204811170353281472599510789141576307111250097370373584615944375299380791389789448416853265221884702041448215468757570989879206877100198539913233445307999163006549287796685934303645164928470645178929344093334506087666660785396680920480519737203252396493575950106825327284541699805152007407599195388963000972999175392550685996229944136101146913868269638927528612601884847536209454943265093806203541153621025312646558196826856616324042160924139955503924678295605366512256527677225136968362900559818494553930473177315720542060725627988499655934718817775830735692446360170114649017539531411542033072088357972087239615793169130863227995204753905800186598609803875672944039374091281563816616681885389613614419016947568487883017118363349193388873394001166434695737317533639989703731659858234326285029230408101642174657294834099136677979966530131120341011297288682983634735538611705597839095279005993879881223931905994594759931186868016432193078918749310767361427739940721156867275674292454081007949169751624940636150564250167630149421724330435810853563823836808306026761884866990993793427390823936368277802673852231644161351634342728369644550620162008563907161670396637391193022803658800452711593774219210002643883053065132035184605545190430416404497503698429923758705926800410464777827944274140175331965933238723427728051814746157461277543310528690251598139482701388978358984309380527441027782468171011330109445264343236207966512555324275009281092026454936176072860543574965486272363711491871285147984537350432650590495147175082172383152773780071656155659801431914640421087458342823814994576816510063921763750681044490713461649795833460515163425485643862991195925608114130519375985241083774546163545243844699118734487809659288109159686463254477754698697546112748582274999773114355289184708900138790081862659693380484595994286239052519847260955397972504698112795401563420203434130302428007095079357728333626396010052000151344850449778918072138564548302397633785039800994534920585646904581798976079579825112279265406576011687135644911068556115050133417455342140402859531472115273140269674453312876287945295770290584317956126657027597477749175301152134744675133761955206241649162608338481879678020668431034067637857106853965296441009406797932992869032994671915123165716089958354000684735980937757949684197495456148191645719475194276864599312884206281553215530956418535505678723144266395265527949282843741410727838157233565459082201456663074954949378614118823951869967241091376805840108099160077400316622479710389297555259842071593766880811005)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [170161873984538946456008863840242542233,763347065630008483194171037349913350964716678043870933,102822356702,696982703330798934589699265315005591987936,128159419940173977735014136,15165884363526664913933218418854405305583412997,3367308141019678125708655863558,114096776993,5174360963117194696409208404110017364249683747,2436534410725430145578361464612,28558890615315806443604134694004650,416360263961302281967763666570534646199447043519521485919990458351,2738454670557751280,3459098780657952755,170161711725259698357772349279891400694,472846642587639,4269801720039974906,2535602258996902140193845061629,4558164054496520190,2535602258997767022660145129471]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 882660411568996386585564959439636554047904602170759924411819234099638215843654119966859998903444575745222178135413164674740972837291267898416198310568956814168059370245721569025720072454920851411577350205134909290354432256050068663985994126053925752362475541496891367992328309883729892744778803914735890527209210921385092240472259854232620035784898309110611927197898797747996322212456051514462044159765516622474752952540212156784904386775065122771668320961272387905137366058051589266825811651226013561760725210076603475386807754296620586279917842434060730117963143680884554442684434656342403547711484580910333656481275719916075068533276907273226881803542494834038622391105556321493031255993631712174049733296869101715506023373465797271378947421689657750636115890953079378698096339666881017837571764294825653201268442615344064937713499847245741070177653868413133727859798625958049724841313823288287440668184241053191998895313078733734455103423461341318907422968793808586352191665063474764520486865651134640013209036159615629460613495994247509771605217499917426290174592754616030126083876510794686595651439022046822556365102000302565484924937040497109376909030220349972938525628808651475709979640393452252319556642973532193187070048063384584503109792162719670673711106283446321883728059468987337554575647397693265234465277204387558817023257432317969658642113245307600560934921908897476235127632927412540113747707349976973498435272080372871620326838206659980181348365806881233443563660438657628464132585007914773407299325842040964154106796485489004161242864864973953554777810605012366331327984140864805659562032364311669339693998439984119065307747095592721249185038438810776003604421368665392131003729193704129054862329435481117560117465185658355794467927474453784148378568400788041596377316259346777803576802653001067828519483360788103752362642469174806492705938198609562762413267772765502943186029880011261285133099111315226721259232318030256993587996481877444395868881139777616437283075819998406494910117832719605020409391842110345141311847358194056134001354369200975111067499865405689917947260500172132154363934611064650466480196349040809796164900725014468213746210202895762741048858439811727876288228267422398178410325072040977144975759897561327792150099031090084541918345114666473838210022931987140708356998331221308398613601976322934122840907972788126904885406331513201245819215338865331505233075568082179473656371246003960080294954350025844213629308809841136217687722454422134593563859467180766536986140389108212667934719453773138524020859791514512502212942729960863246743362468338094245511008798393570193283568967157837709844031516241189562634070089714017536645397110642092206244987850173598450639704484463416464294191629882697406985456732922473991219717833415071649622607521296839192439522241161061176885531238787049320635147309685013719689899510079230)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20771653705711036570010122649643010,23041728506159402222755218484406275,4486062439458416645,302259497341730127272028166,23041728497696921485452814261463047,305894982114204948635265098,4209277832177764939280869238860,20771653708129330787032541903136877,1020759521600683444546581951855624732242258569739249787,309521760131528181208066225,27666325922917665504982516741220534,3050424506805154581182138689735,3387157494937428491864644462792,3152895787706755274,302259497341747719458072867,6204251407998584623868044879697526280219918550736553781542,58441194949686898075943,512428528085290,5040556489931438519799631004124939291076372783,2535609513438380744113234323772,35274372424054317787453,35274372443847674571070,27941626115197236519928529719377109647359053383957537991268400224136210829,70000467982472730759909449288954213340716891259581543132674234202783562758944300484670926842734193151]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 60152275060772910610551109996392522095175273447611942440207986682684456787529243527776242364187905973801616615205094991647637709835083381259876960751680480933422855285135240595763713961812731324470906616196293086773921226722705381154282038396894751399483949096742740598488933344749907165375940292709073528873733130268771995226895853185735489138730137790111787411766928622191016621205757496030573508819486929673192008046187329277560256201142992418763326915764850433154958428963062770591172374531153072930396718137562675148189391954638512055278619581071059669547955762218838925343845718256414755957409449846491726949105189250505203839559501700882589976986303228710167452530510727800884580511532124287559263476906682623258995319740172140048802379519530250150268112252283694621051641967329321752587229262048811309903043759871171193523059632782993395051187102112029449113375039079800820320480689324337995696021264133114503783418952423933656203055673990396134309491470748894229395748643222704675697413955548461870880219774454381611982826428285384449396956866816798679065046170652987523287672310378589189939788500968502156423647675077025586688362589786101195869138228638986930304274973626075386493525769179168765224327442378042265168510624492714468714910245423117477791642365161932438428840210454017580370533440563925104928392655172855856787250906974901203570480229063808951971214108611952887424432270646136393335981155970482060901507650304604804760953306766913642041856562851772916162256205565526384872990353288865191581720393397105385087584914702288666518672666405303664117245022331707343839183368725101574676892609615890890692562076580202427818496294031572560541899910888745037171388901889891636829172380003111158048298216698616860755919068924183671785371417149897541726679183440528753552375916187433767054567263323425630513176274500992039630676781517069092818436946628746493960130473562034216854372560579698869902331087423516284944788127158979792302223745189235640719784894812100341174657272491920483465210431660153451177362869802165531013180548353135246375645288236718633284717727351185840741606657255450683652919435744228891556094522200790216032622438750245625147114456437735152324655476145943438424646028652907040964884558812770657894027081271745696653631431287902721693015418264693828139668576459524584696946880418671317976913894773283705500373865449101140233884969631607833306398552354801434482519110575613007567143092173778789247534485717755905669803337068261335750114707160396866207660737900546934181473887730691633215901622096313896980323696500973007058252373462776385678083979610956756027921733410289503281054677515537520826380275071804397165571200176558363346799939588996877913773576370496444218783782283415758009331981449204545143627019353045461462825764461313255269175134028492814492842531110499602058564593571044009973070269722163043726401839755240221984191262230088)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3410823282368609672227322909884655098311538900658297115464373417159176,1377623212498373719080254356883194757392911,18466410986466946747482953167751814855688595989,4594223630059448855,4269832506096921112,3451289536271081566087060105089272791698909330518749626118348516502041,27747218134252147845659,3387150244924393752633693907485,265991427100954327112657439,308311653612226236653709856,19797890041791246993900453969013283,261155133526670056931207716,2139353838155034741221621410342,4107742508908587561,2535609513438380717723344644650,3477168185889270315,4413996042079152687,2179007819424666690570567658032,2525689064472805861821340199474,313126546044700558807411254,120903798879048162997316151,2535609513438380735317409573485,3837508939080608366,265995560126508718927522416,272036794086725628999674582,308313424697795897379826480,295012731618618159744035633,19797969284462345950088678071249714,24340010744287881665600222415858537,309513495017317664118582160,6253339157256301259078650520876736025912888298172695325592,2535607095586705459666366147482,5709649635920062280537047598425715604206922652,20771713134086034446171294494174110,3377255186353266526451082472352,19473341764272217500552294321597345,2535609513881156660471224085415,305891440393341992135469999,170159439827955186681187678479588305842,2582563900855975152227270717717385290520328346726796099783205298594350030780787762012863751749012239078331653986743102444,230707494201366646568828474228254901048983825158076165358820605274951220603900,11017226991840879203522388854367131214529178623]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6492438658782728636599605027128932909876290259738966755490944890035155075342632066762341199457142948760583229690784198460373778363238283662568890925560828688577948296933482163194165684918551563993751417995211155174414789356840482190792414568578218031254676161975725774902699186472534743655896695752501086222313531534373553726766234598358606233377721798861322586045045057314521686334533113229981151968168295489070846513202455857279371450613981727281334769099832532876454551079110411436958305859684628120145741267120748991833450072063592599898761295902281103010092133226546425919844720929952550967578789964974146934283678813146284344366591122986886350754949017944639932807193027351031832081158775748576393397245376595499234579759973332748679199275782093687536088145460315931850209933565277850150782049710364616944732077329010466793184452510731655531094302825886112744676628876083446896845582047910230133341501852515273718804407074676977770820825630628791111283802185997913882505547638467136225128611986832055252169941133517001323920108131151289186722778769781468788955024446012251884995993465555503502511704129804900326016114192110051988598387749173619861079300889015162108800647051331395467081642682299807472330545012294976152089877667964977402714785940882865189978900442928005528067648175064414271412923641403357585972431265248874069519335843469989808153980246530693882274140375245595299456386479287306471332186080622618679608964373931617650615760987760487659304379968281540215456721103498664169250518998354821197674587790457293194812367187697624958457991968412782949731336640408683650070882575098294252724967603951699188251564493468855122200431239455432991724921722011250829635719157451571944301500015151828045938621059961973450099423094476494182587490745491035793591538992853648093665049483485636236573631119808725771100490751391281184307071249350247003011385214760826522611859091828840515661066390799798769999124155289316054755341315784017786251783828807081570717045699837774858079784033015702893788837021886743129829930140823238919803536118875135821211991421934816614728488135820489382734278308515508786538163602402213487611093116581888774004742783134895760496868217953013911518709900328741419843854254124676486757358645345097134759471955549741298936500967923274575280442161384744549288397985463617736034659120179111702737817928447357051603349655380637239133368647201366689792880768328708111148686501142729766354252970391913456465199964571327272124920803269096207935210068810452434347032733600184903933303024988723666026692968041686870799736511148686424430340202505904973088198204765830002064926789275542952196995797158978331562080221700410450330401695026459076721929664039619755901304561556045700549770865279394832658485079905553532122288497667580750980121235625277322488788065625400017065219337903197958583037568140554976041534340236168625174141820684201242676427141989232272056385111668128368633498917812089807130766864457136715803924164)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2476109802223597047312802491549,2416730996873926539914798476466,309520579431803472500272319,37635916048028336598242,143573987109859426783292477270082628837,3260969004756774126,295005056854177621121871094,37635663806857926159635,1393966071762452872272037522319671197085019,20771713134083672740419935598292317,1393966071762383533127007692584784856624481,763347065094763337289874331136323350805265979761896840,2228553225847157128276899802505,261158970827684766871891340,315254381914888053724991221439608163988723085861823331863758393995753953085507204549004991262930212531731605168991648,261154690570570116933528997,16772022499487229543104469770582475816322149800,25962752021863695313028309848731049,2535592584787088904004961873322,401548312415811247080607826151473574297346492370293072724479847857,20771713129248412454085742837116339,2525686645587860679074663116215,3693384937730354616,3377386961038708142478320348604,308311358410295443220344253,27585225991437814779633172836822462,27585225991437814761618774327340479,170161873994446093104884662605880503748,35569538438201992588742,37635880019229707382216,5709671415985387214280922161650049456648629705,3333000207026236875,295011697790203145453448654,3763492480381300689676313406927,4100212171066924124448875195856,4594197233455869393,218001829662727834747721229707197787602,295011108016880720856886743,295010370147117771401080280,2535609512847940792173610347995,2535609512552396497619817049564,3405132584229154274,37635699906023689301476,1393966071762264641311226637231107669405178,1938372659728917572804487136335666273660414,2254154696231548466898498772032347173891583]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 150656074407481594201469023198928982563661274296665490838436904302987171259012348629051406802811739438545169404067946988955689767809175945426955097363765582167963287333499994341338575746088597476604591439610581950634134316044554478064095515153507305024939592861581746848183077729107629358728079078823651701672550804330500630586875857203565921204242709760989072791279411613806659166093338557255397404407076283546902305777718254069564295186348895691149481044256024884662103123269835274630960208793902448360096503637218280513555624020258552438966696646341560354611781221092347833450543689583767683244462341227245655647130955300985495222004031589258647057787434003848424817901754278414144236482459784235266046416586450454241073766269242004680842485373403159692232850526359444012462140480409852188455117373472602180764862635667994084937486439469813586703873153384116106882034357822926054336818210735687238547456357911833290708363133980243204236352292419881168378456111469171918151257803896606491160288985857058503517090880564531911075315507754109107490003148036229526383233109211694110686807754443194881626785684052345190103446043531192252436722837239588860441900686989411994944109287204207800289341017961081780990815682576324834190217924921774448121307884194867406090686697171774099155171515219628258108231609511607321100961251000192027894391812976050797274425595117130449119898708910105945192930527844881054413331764081068836505286405954320677981986729896100575110482710771014293519555198346202849186681008559238408096256721457093193880676273866221031010363760007123144834050556119495320285735325054330509394078197433596076710357157158823106682940045063419523165118468321318382219665127857810593030696654370575239154972988789778613716399995647383563381706029133495432324066825899349231594055696999610444579894470549971902344960347505616309283634421442021725177825073173942132202016140096109022328951475945556770610341675022961150199094104624991835053121715037187997824352781837055255514744306479111369723503941997866395815421295455782954114249171056090456633835073276708259001868708506056670708411278023690808948695216769340262832187056001322578777201341172401799135524161810873669032762415894210781672362162226505038101563894185855886827095321112517379391412136174859415415179002093491944453905810292788889253222223288451029701142530577670648530381130237818612506203232703100091328416644963817739265711949961562675192112983518714237307538221098728956312027071835895570235053635921376508227724217974333736700846177293668712835409126044095067968975474141836739528404478912635413562067223532878933963216351294080839036762203352644101989223658385080148753715589172394317353236573772167781128187701912621629870248239240117628444024952341406246300276904983673256148386904958758679107292482369169347196262467346198938649687972216879484160782973177261721139858699200594648875750384018416546074319721300919341160445)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4090296556919147956344774667831,421300393342020040940359671199643030475739155976565130050582753231,120899075936034172304502738,3242857830970863571,28883300214535773545686455465160660,3367337157157936372267916505045,3525801946881099906468215402454,3644784443315543669867396902876,25962752079892577412450061631664098,7633336838395783534965627395295732627087151135068408340788817170072372748475062367640091930696973378373431290,68301144719142736672395454925827794485186444090099286686347263]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 298438609636437593020071079616554732777313019775246797554452124298312407740577117997526437784600115702065780389510209847464603684722565783923049706076397390649338215624387155685204796231485427008896302761538938362806408359138244206932669668674608314948228192410119757287453818179275988652021530455862814621407021415635893088545501615753774842993927367757334146334889155148885285889416547686478605372614150006241537018282153999887691626404292915917245753232891903746470123621019703308964681583222760750640397774974122922649658621704463573035691354797590347195159434200333741444092808906216729936031318595736718234379544668080920757957550770301330231763545819395253152936768714125814315930318522498845936576843549105453636530883908551899816681372463438677416120339870554010178643977106389015969615961238002908086850960496947156499670964076980109522467761403248704071577019576446669169044385615893435460982670367543358760647356261365763288512626034757789508026337022317198309948436628521809823373449673865442238130453650411378719198773719946425314016561982609036503232353792338056870010935442736626182091641966355677344548630186280139280631687181314993219166516076016492303281991728437582050264360321105380671619760351806539149254943967922957893270695252684963189055718520179453238547676424305998632087336348386522284224894229681793872420402021579738331256761287201211010899643584337969905225882811478805335299404483207720501508104990399311339052699499151565802610271775844159050618894248156078821916042981316625862295560861891456986510264248926356271197473002624564903566735577422048019163405891835823351586684547543899058239589940524634991787019477767576466694924323691297755010457024009595173880806924313419542265660801837373797306711886557299559668489274048167200307988116088488819964021695805899920615418390220640317697753838998935076101104449081274519296286268065420162480289291872091424545546605166390561272238069169597788280586479344331402956630295613879348058221235089725589836573994627768104400154185585311062354834062581263730062523326789094054952926827709971156093458443696742979964976441569500268007106101438064684519227307739184427311785356477386314935717651540669301259904704291274703235376857663903490649652543989173414602573957521790242271991456882143375166071949765523530180626260888089084496278371287614357118974285017663113041474622816220829331787224456362304670457934034581702309252531556105476196127337359330685120842689383337547093594117734112474097991160936665485302925819350198775173318043390854151652090409024606939862233390551207025995041504973569923655286019332824293223073057538265278385719340794287548531657570558969100732333729620926322148249502734242508775415039506312082347080360398712175128501630135600332249762563843242480083124354315714842599165)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3763488852275532122107911188651,309521760077484973330575533,1290433822012900027748731151259301368967354,51428270671633305778378804602930127691906415052366567931261290,1225162753521036317641282079793841608307058,5517630546505467820640978777300755036437340590353072402804,696981374021653712680776631060793294467445,295012141214655439283827062,26713858069393739002233,130939343416618824950044408346765570431,308309292032646025866490241,3621195402294604163,327668424520070,261151591571659518334742919,6253255345616961036017648012924411195919251317197201617291,29856974738309073029393002677154191,538787542872465,116242428306,20690543876752105810274801710051732,36602664210315654476182,281711595204945775912858009,265987294813891301225673115,2069037098021378679838680594260784024793506,85080734133488141592878647091749597604,15254164748946138554231537517638062,34831632655246777528752,332092512809393,433248119992754,20690286353790977679462890070585783,37192869922289237242297,37192617700917553017275,272040188702045547884982716,19797969280835569518417393873236415,1239255477883443223502585326254441831625841250851828206,3723878398533872701730648797680,308309292032646041974288882,340167424293060701383685201145193896183431441564165991483015414166533217333759]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 40952335333796627161948197955226111234107722961843723102686232003626280007512845809628292704749067736228885740184674422826609921458171000137961095708628038575081106726739938851586655321854738842130432049232480444906341892308620784632401558808874279038221193083471178643749182876634149713182432763201991959131657760207683113372894638230741709857945261516503290041358869411065694405406188342005137374105352491750139904978161375952077667537856376200775324692060733906197967884567581638264586596052524007327507064456218150330914443769343720826747461356863289707699030757231529423990234675854985027104356368860954724335713147469174247960670149925028665913154594954250446437200248221679956483706239843786563843293791321433556042337872691277092920990718032333813966131805537876637973596603146435893264508322672498143494056646290749271753182195485764193489466929983576324001451211938265491500316772558110976941382262072574017905565505650489231638301548284622248720793284265983857126796004264602759561311911374634961507005501904545572713061018451332735155917082934014341797132140973150971821091247419012037560732964131179311717231778265807367223872675684045145840370955501875301982976911029727828856513139979876632876463338613052857115422508936856977164259433425137195620569673323388354394622462042407662543631038620297168643893104113315274949744522816902191497619193192522516383125672897404450385854720017342093012338537614091490189133890487576902992087359344138708456948462391214046074784379998238234442666129595451268203148536776751486696038252267967331943662974579445411742537875955236751057002346189328266198496402459565414266254904572030930193839472449533849275518647308399565981636240234218424827584678199721192777395934475806824280372792429713233570167811034039934240954679971972261081781581514360264450450422891891285402348165511047195994569252228143969703555194630143772003788050699114587399228126149908183045959914003952740581202476130507045971890297985465111321067399723837330670472299226000913468265706435891820928223285747134380575297436074426900359862293802462102986517313043595365079036539403402658070568709971540027119143156355202052927123728803527411048274072922121300535395644014534698984611870131986964471940847434139382284656309992638795864659783662789203971923344526422625281458852532275258128044378756094502797313167219052243544731117909966465957118629539649667938517140772059799486628253868216137737446184642221083249946327371360361978874467718874300545250922801512161018142556748920768019678921723599945403983081381858800186979705673948845733461719030565359507987901210341636604899440670210030857979867075448993962367920490288158988035691633464976067067129971046795472854822544405161366202841569162768908427618880102116341385335623804820604953717761694021405818066890486450663341379478141833825341923132574702491080097208411612942841538099778521746428609417976480500)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [308304569215398539915276801,28162374138762015129743868285522360455431102883355218272537089893969572465,35569466310229545759379,51226667791301818895067028377946992519859942136734846267044772,236971303337042981392004005,464029343232934,464016995136423,36011575443127452578730,295006827147071980487455660,3909313615108518831,3909335605877945266,3909313611885720501,295010368921859365391840184,3909388382436471739,3909388382434505662,3909388385120891841,481642735678402,3909335605878338501,4017487970317317063,2720464469087761354,543190959207372,3909313615106945998,3909335605876372433,3549128999011890131,3693384937729831892,30108635455094245340118,3549129003307250648,376348697252125282969011221502797303349496490890505666719696908831524235916251,3693384928871461853,327677014586335,398124011018080728039160861734953839366703637174825954,538792912630756,538787543921638,464029343167463,309521022117658833593447400,538793987552233,4197618765568029676,4197618765567112175,3332927621004276720,3333035391398327282,3909388381899207667,3909388382436078581,3909388378676409335,295010370038993982719669240,295010370147111172987040761,261158675986180504375538682,309521317409705596817257467,538793986896893,4125730488803668991]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 45036272222292191201213282198908508614651463843721971941225040684445776528592438033132877431119823703673950329637406546779679385846288229730542602725842603509223764021122266882182189267591776421978287140757332654523031741901236364841774164257142981564198940361997475247411660867104796153495875915421549527367317102298189875003849592303246834231323285859444281806630498270531849715039448736273170824221632091031415714601363003188223459794135196919302022833739479395525790550737133003434172588472251227278462945491660036662980542864171372293212553625980104944891191790449362148477592154464574940206387734303124530460751737782141474873686114260469817933715478283997814339209205347061819397742930508113158481404718110396894200429093937963985640841139917661089700154301739693961143550924591463129446527823349606296121659599651520471578239902457188852276137094693260939188935157996796652440579433471709979017435245091714441076113566913658549263615675358615325444290628695998008197016277972915921944297211259556974225563671527133569346319607120383645370580218825738125270069381318959918101717354131062156633438225692172473319522454082261912213232942326216409286524914498914055909638590983920196666163996985327278908420419859258085683378957794400091960663157402052275284562860802148848750418623819425921849773076973700427343099017190796268805663079741846209402013058770604546739483338636785460665373770400302368883280885237483828617084375660032622306522502075144273514315868452018626037264074120625273530698445860706204245396203218289038526172594223440096452761850339322701938365441583545599936827858459438814341574238073962132165152343778712394670839707948135183799887169265409676969023626080376554203523824176058585462094521212758308302673112024289371506548878356449483893279206762541913102939716011164219300375046989550196109874002703384121736252670744017188675000413913538350324246481209337656443070979615921750715895943824267369156343930558293386703937875700766274734153265031990859842222077288550029770459646844916924616658833087454660487932600971972671931148727820931146034852544521551031246228864790642827938740779536972194575418784620389351571339671563951496783664256116199173129547257502084100344757161129176401740281540393341762076993930300544925127272666661365511889219329892759753453164466968223861951240838314293222963175320681645761000399194953939463957484551946675428275941850596099573276974322291312867733668262431046769990455117565347878534311174607140601595916488172991480287261106416505473147884664169280465084292368189534650145198622786441697437860961326043956816207537870926747078887777315258344423492835228274321288012530937314607926351908342783985362557166487392513039213051893047201667492251717213827930293099528026852795996249629879907597681607575297357535755926468828465515991891771063528490320535647636394917570872340411115925862476365353729260884796521971503945300807689632232945720691796351250657990908545802708190718)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3549056431244456960,4269685152475919363,538792913155077,4269863279803905031,4269929250501571593,4269685155698979852,2416724942208124122881864774672,4197601170159842323,4197618762345886742,253900693057180352771142679,3404994012745970714,3404994012746495005,551988125053983,309521021829217316309447714,309521021829358071515526179,393660598137892,2792522055609627686,3404862071351161897,3404848875600491564,3404994012746757166,26861179837974454252593,26861179837989486834740,340889142703157,464034445014070,297428516934245598341313591,3188794843964257337,1822441184408178196353467167804,3404994014356583487,4629973125887439938,3404994014357369925,4629964329794417736,4629973128034923594,227298716170479831587107918,2900529283439932497,2900529283439539284,4630107279459365973,1584749446703605406305039692889,2900458905031947356,3332927624225502302,3332804475701965919,3404862067592541281,3188689285478364259,2436561009454662877050690352229,3404862069740024936,3333066162691519594,2416674169685748197033971168365,3333066177724298351,3333066162690602097,3332927624226419828,220749432961246611762333063088724966712902475958565897046471926508229775996026,26612115992504192394536138495112316,4629977526081434751,3404862071350637698,3404994014357566597,3404862071351424136,4629977527156749451,4629977527157011597,4629977526083007632,4629977527155176595,4629977527156225174,4629977523933951128,543192569820313,543192570934426,551988661925020,543220756853917,3441027209423041696,222465965343991384744146081,261155133346521670568653986,261155133526670053709984931,295005647204031185825707172,295005647204097173703242917,27747218096864454390950,295005056800169633320154279,130083280787847178787715108692435880935307416843434,37783111678449780798635,309521317409705588227323052,229723652944902799149249709,309517479982482315373720750,309521907705524752689804463,309521907705524744099869872,309517775202462693835420849,309517775202445088764474546,309517775130387494726546611,37783219778036588033204,309521317301597208548684981,309521907741557939702281398,309521907741557948292215991,18644816946061349412150711904674956044150125752,309513052187373504032683193,309513052259448690256655546,309513052259448694551622843,309513052259431098070611132,309512757039468324679857341,3404994008987874496,4269898481625085121,3981597729209857218,4630186451814724803,3404994011135358149,3404994011135882439,4630116075552388296,3405128180814591177,3404835679313474764,3404848875601016014,3405075402644665551,265987294922175630145369296,265991427100947726281356497,212794558642941571084334290,265991427100947728428840147,251482546378114711788467412,262354761052225871796810969,34831632582670418064602,267204780931709796950389981,267204780931648221076174048,30108635455098540307682,552017923552483,552013628585188,552013628650725,552017923618022,4522104459341280487,4522139643713369320,285334240503034159461446889,4269929250501965034,4269929250499736812,4269929247280346350,516831403193583,4305958048057799921,295012584026615990945002738,4269658764196852981,4630221644776748278,4269685155697145080,4269924872050849017,4269863276582679803,4269863279802070269,4269863276580844799,286545526587043738820195587,4269924866682533124,286549955228785302863787271,286549955228785299640726794,4269788517574784267,4269775323435250956,286549955228758911361660175,4269801711714317584,4305962459794519313,3188794838594630932,2540322667446678805,3188794843963340055,2179001769039697793960267756826,2468265085219910940,3765255598414247199,3765220414042158369,3765255604856698148,2139341748600321390945778545960,3693261764239570218,2900458905031685421,24794892297952102757679,24794892297952102495537,24795396701117885363507,24795396701117885101365,24795396701105000199479,281713661005989281802794298,280502669871779273676961083,309520136601859309996356924,251482546053851139497538877,251482546378114710714725694,2540322671742039359,3693261792425686336,3693261792426210625,3693261768534930755,20810305314711457543495,30107626648762680128841,30107626648766975489355,3981522957050459468,2540126954376934735,30107626648766975096145,26861179736819384497492,280502669871783687829599573,280502669691635288582141270,280501489100014571170837847,297427631382417280946877784,297428516826132819005355353,481642737186138,3981663682461054300,3981663689977640286,3981663682459219296,3981663689977247074,3981663679237993828,3981663689975412070,3945494157615576424,481642735613289,4017692487533475179,4017692487533147501,302259497161586142177211758,227304030166014491901703535,281713661005971689616749938,4143749286165001588,4143764709392561525,4215875087505732982,34386910944130993796474,214005550966207418919859581,214005550966101865803593088,33945342142012089972098,3134881389465744772,230931693140550125918074247,3711348761387054472,4215751927169660297,269622632606906276981486988,269622632606972250363508111,269622632606972247679153554,309520136673969689182352787,309520136673916904034284948,3134819809297479062,2416686261009979831313793168792,2416695927988831702742238639513,23761586234516103378330,32173914026069122266525,267204780931709796948555168,228505427822304281140049317,228505427714204695943624106,22286062947366245021102,19797870205722967851824703669188016,30506893262559937046592414670402994,262354761052225875018036663,262351219097215336421569980,538793986373053,3981454772028716479,3981632903649834433,4629973128036496836,4630239236962792901,3981454775249941958,3981454775251776969,538793985324490,262354761052225875019609551,262354761052221473750300116,262354760872077488655480281,538792911582683,538783247906268,4413934498418931165,2047282951019700642847627651852289485485534,327677015373280,327677014455778,327661982070244,340888605832677,3981659298641622502,464033908143591,3981632903651669481,3981393199377561067,3981632892912416237,3981646117386991086,3981659301863241199,3981632903652062705,3981632896133641715,4017696910007612916,3981632896135476726,3981659311526524407,4630186444297614840,3909584125302158841,3909309213839209980,3909584115639268861,3909592894283199999]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 7742465809709762434720306503054731051433983528114487454100250375481613695082654294460484634821882789976289705664035149249519258730363262500341122691091192412485685759598865025109557306372444943249906898238468698797781887217929296939249239136439299970594501913341493312003326433590221326195893672983310836826594511636439344526152951226021625192392218529099970887909805683307803432095820150709502362657400852635405795545444083405608773249054842014295204520203334341538109854971343848870984955124491830355403422220137637854021314048583825405782289572774899912711048508781686757317755946489628260549259889157147436307121021275006681300936359898045539190111649426284875326329437925276989467683355664975493186229345476656943658629327907017595989809954378440025051894577404366328589978955897408488176042993416864913576184472043007552628814751383615448255994650157991718846718738140455549639282244477807519815785613868084129442370370411846719568669727139427141968399541758774391618028460856157577297021286356740019700929875002750054332042538990059649099693142682203745327149861301155225738016839570743941724653010383179158392746469342095070414927115305108460578964909057448124010906471097707505309311956342488129962921320927511126320842357439132225324785905159291402055653583733726161844417492323132240422701380172264387547828568013255179848388319074051652860723420202791700018241497789195667276526902024985057070449474814976075394292262245407599181267575156455247433073161378556823732082351176770654782300664935840515714648624224040170200656700814789909459794239162972718566468830435612514675257730606121370463236784376910835336778364621419890424505954155936075411951677634543652064286201944145128631965987785093127234749753717981713591160344752038495490887004112023347446312876730246804060447298735905662836007848847524177562189860105118613195357741698901582906159896283748208071635617316643372226129823596646060654759776046351249344958441082807055737585455201079689293115884564796595785735870571458336510620550366655362490057251476327852622593119539831396961859949682237077451947475045715262197847857041475230612800501434608834260532780202238744001814084908385423889381374016125575311153417978796855721386174322113271590059433386341544862487294393599491178385150917225831341467212353329880378939108570673368801508044441711750936390118276616157044452438700031479191017329296624140612287277436756601330599812704893688478491920926309015105608691103896590628363931061644062576056225214183375675217985390630074741123049393553917749159986149937471299841121732387156743159958293524189078915600968753891014988822433808178201350666028526022149461541991428170248006242455736847446062578055983832283890353691300028667490904685349971698097957830180297136571341170131997191991316300144898049233436417130814437916562724777050780093091104698160820218355952204118159138392489587295016421809431795455563644523458094497674482632976585083144072788069367837818208983665076794546008304949108384561147434448048258776173790744127063416381479650064965566983122647049628902639478026342650251747022279162942207538226722860258516954389771253729324514984541453169655349039520912659225854478345267963924942916390005815517741612891035844322800928405024961817510618757957997917846650221421238647589640609974210919374765911806970377947661017822118636558700747241567319557152662797196224069717083126060375488076178436897145306433998708472095342872712540598682372940449891056222931799755414317941598581494053344596857516905962979409271813816678275114373204377426919667738710817580629693328076523659246440531279992443368693409709364973645789064843733958432979619637740921348876930972803220654278181143907133685395059653590129115357777525159949607140802935794358916981773358698493492679473726718569061510513434809663349327869)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3909335605341074944,3909388385120826883,3909388385120433670,3909388381897635337,464035518756362,3981659314748143115,4629946733313406478,4629973121592473104,4629977519638984211,4629964329795466774,4629964325499450905,4629973125888488988,4629973128035972637,3909335605339502111,3909335602118276641,3909388385118860836,3765255604858533415,3765464512067810857,3765460114021299755,4017688098882205228,3765460118317053486,3765460114019464752,32173914188804359435827,4197792511221315124,4197726519855429174,4197862859297273400,4269924863460914745,4630212847609853498,4197862857149396540,4197862859296880190,4197862853927253568,4197726517707552322,4197726519855035972,4197832090420262469,4197832094176785990,4197814485347743303,4197862857148479049,4197862859295962699,4197726519854118477,4269924875272468046,4197788097068676687,4197788104585786960,4197814501453870673,4305953663701497426,543207871755859,543207871952468,543220755543637,543220756657750,194651372189866627919558235,194651372802360576362198624,393666774578785,310712679785004512639497830,310712679712929322119509611,310712679784986916157437552,269622631183768794732410484,28188912916191249413754,3909531332636325499,3909531339078776444,3332995813542213245,3441165780369028734,3333066177723905664,3333035376365024898,3333035391398721156,3333035376365942406,3405128181887940231,4630107283754333832,265991427100934532141823625,265991426992848141084931722,285334240503047353600980619,285334240394947768404555404,3405110588628547213,2900529273776125582,2900529283439801999,3333052994590619280,2900379739120744083,2900529272702121622,2900458903957943961,3441156977833555610,3441139385647511195,3909478559836288668,3296967015181072030,2468265085220173471,2468130931916420770,3333066177722988196,3693384924576102054,393660597941927,402469307430568,402469307627177,309520136673969680592418474,287759176700890805498820267,309519841453954130643531436,508035310171821,302267467199971058545211054,37783183744840985622191,3188911412866332336,2972668238117615281,3080825021809440434,3044796222642992819,3044796200899720884,2972668251002779318,3044796222643254967,3044796213784884921,2972595670350182075,4215745300034664125,4215751927169201854,288967807336567059718387391,3333066159469377217,252695900208876776013215428,252695900208841591641126599,3044734633616619209,3188920201175381707,3044734620731455181,3188920201174726351,3188920188288906961,3188920188289824467,3765464516362778325,3765464505623525079,3765464516363564761,3765464512065976027,3765319387536963292,3765398552374163165,4197814496086472414,4305900887143364319,4269872090124400352,4017688111767107297,4305962468384454370,3765398553447904995,4017666091201017573,4017688109082425062,4017648513778923239,4017666099254081257,4017666099254408939,4522139652303304428,4450082058265376493,3585298547746289390,3188858635233539823,144901349133823219849134191889670354675,3188933395314915061,3188933395314259703,3441156982128523000,3188933382428440314,3188924613448316667,3188933382429357821,3441152570391803647,3441152553748608769,4161763684406015747,4161781306925725444,35274102256442300446469,3441134978205759239,4305931677227497224,4450082049675441929,3441134961562564363,4305949251964778253,4305958076243982094,4305826106662467343,3729365358919300880,4305896475406645010,12982267467400806311717228552009492,2436561007091750084027724609304,34979170574622059411226,297427630913880183925651228,14442541505098924770530442886297375,288960574339203587943446307,261158970269240612908381990,1862017788374426322114429466409,1916636463795692325614072309806430837290794,309521021829217317921044269,2139411874859382312565744088879,227302258882196275537262386,261155132968157723046754099,279293744088092273029691189,34388009956585591945015,19797097653767791632988659221411641,20284826289905448847676945359845179,222468621639056402794035006,8656304124435110795894499338325936750642453065284766644031,227299897410698060177749827,227304324917506126621849414,253896560878381844193490761,295012731402221048802195276,261153657138559822728279888,2416720103701300881718806067027,309521022027578026697701205,297429992673582371053254488,178940503226575527728789340,215210638998255837792581472,222468621639056406016046947,2139341748600753815682359768935,261155132806010540784629611,2139339328978659500904604514159,261148049256180663871879027,1584749446704686358186202904439,27303343091059478247289,280502668286327467560155005,89161457982718273548535276255307956977545301997440,23761730499256014092161,143567333845580147722294597092966446984,24352170440183073257354,17931472532025100451799034669971344,2060181287704068120257170519954,261158971134057100184598419,261158970233207414619781014,227305210361248067991779225,261149820359863701973776285,33945288105393228625823,2179035627817570763241108289442,2535596211121753634608466638757,1393962747637560196879402538445858148464552,4413712368079189929,4413712368079189930,295009779653006064391698348,646567599135480330991782572744104881152195240657041327,19960307770096206695849335431411633,5811884623607263251156163765442188967889162167428927600563,267204928253599367701542838,15497008927037912710711838503712695,32470161141624292915129,295010370038774063212279740,19797810808792143845019493331154879,261158969818808070590871488,170159033932141251440337205470414124995,28041321078955369510855,287757109908769475543447498,20771623968550035493797628031809484,2535598631334360073257549313998,2535603468218824695829374121935,20771663611648611601989458031818705,37767555988345878157868626388593411228857068321050318409447384,261146573588835516111665117,20771623995127216659456479262947299,193440528647535644902176744,295010368723722972020094955,32468071220708540954607,288967954964510066754926576,170161143768267149908631502665356949492,2367204931050850553443844569077,35273904049691459270646,295005056259511152869816311,230923427017410153710204921,210371393944979154694846462,295010370147091368892839935]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 26738575130435613409459272087383415706259694849140656513871959666030231448696640519536008977768334169420104964042277979403109319782072680878241072342865761098437741079216752117343128958553388505878453115054780947026756494905658202714166285493086800070857929956432839019073518279439341308173635433550860674789083196234456421976776793086501586778547507320117757670866327765272681417984344622181329317099587797566196653156151216078786060699401319812551603198626353028103595775994671789687282312459241348116918879441956783061088350013552464476328680358054822036145473408692326781446453790598523256295173106939763295142605710681039046147125070540583298528393144361411031539978943998277051006731193902870991102747981657626223500369312379576600553080328319808534999153241257662956620225830777133415286455014912155856747669805371005287288752759467532769840387120633691772950995603418520466884754319882784155092547197532266546866053385542890474762556305619517067947932747783227073751052371236160506272757538636615141868150705844653941878398779161715020236048208548160601672462915328872775633609336366800828411865256143448958856849192229071968869425001694025332053237349342910308644311651843256588189360904700949325449972056243445875374091378878206204204869336039688132466269894428245122896695412378438125740985108958818389097404012565081457389019482519222717423606232311270809912343285672537446811762205143636993400952109722314496103063385638707299128060863143529637981753100609395889075791730384725358624988359713654081647976525433938120703193527099043667277787594589746340951501714345486662045095506746786582258850422621286287992071319226407233889723538384409024965878257158632108776457919606782774671576049037432772403861779360495057657992983601611425418200960606925930598617904352562322333529965514581884644996990052054583228987809202396441391252525300656446292459777164705893011817552617757437535884939575915460644106676835847629502884287988824850768664974963805137223068808136793047989415416171501914010610654866362613173937893355920471780714533963359468997644259421547556449617557725963584706047793929628258441794485298545561769031489857064127157090923937099195719474251266935248375233099110123168324848789647066054824894672047027752139555105106527476020464735938678296595625698920998455894797303363562176241379638763078138982408121947850571574075250985822411000682280815042913381847033815323066209240925444585733161397749104840126029652712024960853495849250295274952983272331088373645904180959074900293701946134884001024871158476608538558434942503237272647601315121917279373210806362784991617608206568154018666892803704482140626889022834901347077762000018428146878602140277403003934764767966900343180933208430877882852270467491569945380792663534937030939591499335323130775717059973175704164144555818169016990739682628897469033461329736831768214695504241590582632912480695959644803697910582882424197689867300521605241133243660690506098004951762674380199485635736289547092221805806958419361943863783108475280811837028516165887015721134282142016250146038053126771109033507215222942295274890348650948072963825346052918998195751572363685452883394183289741276542070462912381615890123884193933693656467495025293293875829188084756438066325299654742738545690469682829618624012268242776088326760322560099224427570870917167452297317711080494354032157713558643264896854339113320357061912678876058505579017238528535764024876097923951070269100252494251184585155456759756203401914189518966694160925711471645735038852731502886101773152182275241863311336086093207694023880341815973514214486972925297067704672165373106510808833676163601721131677836462537090239814207359422415179510155583019209602110304697235565728168154109)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [295010370146974803480033280,18466410983133816078737676939191716969706043394,3451284598551642012118139015795669483305915522498404147447885681801220,2535603468218752640433017272325,34536322565486465267719,34536232504485276039177,11419342826653051267887532238575831983011674130,34977260795473318557716,3195117361474363627933055218735286765677765465922411098721367829395477,1290433157317732867077861960576318361450519,2178967919116730649118830901275,261147459050506075830663197,4522067079435597854,34684058707055683254306,2535552680641041085551484876838,2179035627816958242905461045290,2535552680641041085551486449710,1393950783449644545547652123200559959685170,2139382852079341359376980785205,265991427100947724402309174,2535567196014765604528758208570,2157001440928145272649184610297263847467639329737626181666018993256510,1393962748205616195613820747478534190676034,4449939106989619267,170160981439526634759410255400004008007,20771623995146403237001125813041226,20771663582629964478425108410546252,309521021757291681923479629,2535603467923100116571523135568,295005055701117575633975384,2198842661361722366229431203932,20771604179638571621174652308568159,2535523666421370264075031689315,295012729672812405223929962,37044827386399963756653,309517479982480116350466158,3765442532842059887,4269801719767414896,35273453658931121895538,2535588959633141468272687069303,309516888839801699788667002,51427314098049576071392083504952116963054746410357816811468925,5296591966495459588714956684271319583363631661959327398016,24351954225629182441601,20365975776477002337445484609943684,2069015164136825738992925721650736446191749,15253837913429559394656975781247111,34683860315545277479050,32617572777710674950285,261155133094205713235589264,19797969277208054009418049148827795,5296681761887254049296550034913682344250609308446081824918,230923427017410153710205080,33945288105411483809946,5296681761887254152742389578878975237116489967703618107556,631590128571868483804690291652383754058620925319985317,332092513106086,340888605997223,233958488471912458624851263858265831595,29856974723800044570442618959870124,20771544757314549063708646326679725,281706577618392367849552046,2337443590943013993482053630127,2535598631332954807236491753654,28558900509164714169729300489091255,35274372424055123097785,2297877871589615669211180841146,1862244444553102831667122125231752873294014,28558900509164714133691718383450303,3367337155829680722555200911553,17850550866327872476104103329413318,1393940811561922637386066330777558029449418,2060125674460034647933258840269,93546721076488264604156801840809511795058824624350,2535530923371389792445954537695,11419282929642635685352563542529270357089433826,5027115208580518779483796258162300678976478549413834111219,658569085428997733981235945794502839771187220136540483,231608806709769553538503693489129477730019181447668032129456079454425760676164,2060145021258005555851467176261,696981374021505145368362236227499430132047,231608475425944907591441896620848088476358257192162559933012499396986986510759,649579388813152065047308618140487900052759272602941871,1897336630689340709323994445477289488308442344356315367964150523176446612988443109,2793965427857607525700514606699960726232115139930173715223486133738521184250378751]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 757457247065844402550199077703405320448708130534653013865590863440873959402113812031231179343515393276720288889587373523445515372782494610312930444131506915284560438640671312319443324628443129003634433505244529574760655738473889036978228796956742942394581594767995379136143852284185589474284520100758139016224853140333885505546887435483144226390834327110367242974045155558655845459039644638532605345189105912413301823599898666466820012467630333030374063761801033597900622407601428753341909382005348862544864589900687627034468081360221071016466250033169746051344457815687650384687872582759521645270186847430163798542815795600138078862533993052840655910825436305785046163438482203607783141030325883617799238968935348398121595042355235281843155518516473801014373421951966924978882983491191428033244430811101797560610705953507396722005230088552350697524658025769951248979945229706406493441175337823293004812683510924418922491621664013824234842943907486875845387629532294098425364625783717665750636345717344017702312117752820253729600181892961658629838015293168098133163434424488671945434164387363310688261176578925267117306030078209063643752697990589213586643504764436123415562339818769050262494864643075221014452635535883821854992668784165752750446574574286781196043392207207295551730179080970773489661826236178521228859225998767251835705348575369656465964190716505881459830710591593533567748285587854867429222706180767464868998377121098253633549991539488162813200398470545396967017195300278627535564884988573103912777026942490708959786772421670038272828150492906150770336429967424342512429708036590292175599575985426418169237954703246906933499292498666855654364801284259668127197310043016112450453587439847502253555436476271410052946201617637487696236520624852212493058502704281834365387412374395596323298856599884508847877342452089943934295867988758802584758842277597010676233791204203852330151125773802203106261005247021628113619258291376558112847718703697685524136245426990117972107712397128789400678429137359699240508426217167445444804284801048703430367564307849919988425603219963824229403729287392187560164063845143307365313585423881737246052411676068779916460099841261042004413550811600997027593313838022855261689936793904548803105533528649721320124730255156212207887545827071537276459569697977633118480729651302192641829580786802708546365413235925068696994726991223571062864361280448735080087039595037561788985466464895954552658165831446045774440245891579001053272821431639556156359625934302445152250249986130182893286618468282109665518440933101961361879670701205854091261800153239217915804239329690118326491516985563504618543960918768733626508479639710605069967285683700881787645086607142023212600940437083752425675936325001260887192760640328863387249894888344773070122820692177722116963873781731813983391216821247828699996509044548128193770082408340144493047191435091944239853389864444850181374699477900490989327668029720493584723596160156101028435327592147268816998064585104423378854129251173952169518300522436358492408222111640466764192783674964531764340334124485904864904189)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1897336630689340627041736102834790874052835220883304743238603231080038084244552312,247843961633782423637211771,3783433712218764044866278079100,28558900489821163078004112812980866,38368784734734338002386208560659830769809351678955265144634119,227302996751809671010335497,4215789310565006090,19628362629503024773903,24203155159782993574674,1393880988675272584596098899883222211902253,1393962748367885433997987246779476648934231,28272869498274265933829886854173981019454828033510459762171345881785056093,3733781919438559667073521171295,3451228621665224870208427434027633144862326992112451231577064654126025,3451175965519390591615078475013791309646167544564750957021437498637278,3451164446987489343172783390229513408192632665413691521962394058374129,4697636209473099780182730233185219696323535887124877097003590912582825316911263474383625484177836649531358207]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 897012530471525839154450522632967673587302339248906214507216915337065860318341425490987007237638566768191734925979955235231761513879875054893726586709871521960641733181340925458898705340248611585207411711130989995088536926573454403750191089825594127976077349543878967531067657402859708846508178408846278629612573487110335727068710819076305792195575291376929371531408092597695466973207717959871328786692983321485910461248455887246424211992006119918525208117933981120622009047999050075746461753625212899437397736388770828393999726386764917903581809034037809954859931303441915531423895398526961574475472183638654576598886345939335364657280461109170012440058047001973297870558073835060734841364874477825232460311298009987860304191388306978851773286009721311563218573234496090708986008228888616749022067497892741164115243405850107050298802580270780270193569140907145244405287878164845502622675580123265172612811306668360919739376673083689659701620663602372596452981890682136470146105628067000365943243189468674629875124909611396549199109638862703319708232155655884251418127297112273755219859174664290530273042935494022023349001720035211369824361842855492767510594451463357603134645884004034037227645389603629600761576027426061159139828546387785387153157197173699727972135548078340138880297329478731600797452603952645854551205832978919027987869389706148732970719926275046430329577188340114941324417550353103087477213031655310518876273054032999456577818629300475946081324638032282776907663749572383530075719991797865896228224602517622312519726760030638911817259326189451670117000940415231917436120832884536103997263889955872431589459090233223944434212935270123267919246083747105694727351354204972260718009355150792558906807714248629322374808391830444448379385664094561391324186839429933342723315372785876809263818306972435589915710566229498505950018763100345663654475172369353205317505606020044507293112812560338469244286640103404811809832076028686988215993051480831827873015719599910871133247765236428792790694056543959057386432492839413095238284373762637391766609832301150832499783770246058903498001370109577897315111869611495884687338862389374983804300168394051287195904864629515022945085462792311007326483014485217854252090582907170435344877940778445904364254942224314027611316408644905755579288099941822395615861394814512181179531228374094922910975727159055623174688839969697770227872672741736511957573637917131196260610640558624360511313835343726847000543568304506807256174076265288081354091816416302231103136183704371871260587279970984100006789083957100805017090426294610030795116327594161912044209120579671869663655409148998159968808869718107947116991688624629157024343800935382574341308696160493921555556223705411335547712592875152098508582930848350727998976860442068483076295541305029907018527819680254851039776)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [10304702164991035805320445764058302,3783299521305050677263940304065,562761441630642946116176207602053158120941233126554828,20762933619158691363577851056733995290080721717720756642617431549393648847,295012730825764712262679761,20771663611646397596335467165924567,231605272476368654396798377931121565604680375039113514052578998824243146243300,253228318989209752806616308317693295850,1862077027363117149589393521903,227304325025605711818472689,562767287681946225236836034878582276557763715895278847,11414543470510061488713050463543727162482803480369813247806899810870667321438972558614,114634505495,2305064878060723042142922833745004813845175351805219061065,267203747914057069894876491,2436553755900015486608018259292,122302606976210525231227183333777128842,215211524946524076824608177,3763492480381300654491941322163,309521022045592425207643572,2416686253778423729694073830863,15254972987513483053308414391003070317294009809,281379259023809847263339307061890111319372536521833948,4209121874843481996410426244573,3496068412215102958068530691550,696982703330590957036026642619962600996320,3525789856442185996880531570146,114633653731,113022582244,102822034917,297427631382437072156179943,2079918205322091903617055210985,2476175091301586310109243391466,3733781915305984538622388878828,309521907561303985727094253,85080409585234804917150802399112740335,1290435816017202520108163290028941621214705,2337511293888632119179957648882,2060145019929479540642561932787,46773226782778588182942700253644522363145855221236,20365975771641299059039754670259703,2535598632218290407782499499513,3397062224620361103849827089914,17039163290437268186521798748088686069283765756,309521020027693902208974335]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 66422614970452828135107784132612439987405514927885195327944474381280629386603254729946949304606424683121965662112554914545107509517183130138094207364372864067986273143842697641515534781121738093138291404958641576358380196258248698852190819525505062084437751199672493176759476293479108765871038549990951636572911907110103336605284214987809557816111815125497080278300388740122659427789906224540042007881794931191662305762056882999003220394992090148564712124132949159603575354190303235640541301713952524083385004469341796347201402290744926307452099011609736347935217187137196822332533404962783685712024006774712077884439443999524204117768320606060558690378938426341311278957806149357713751044299083930126003817289954718226022007559670889977454929184396950569230187674153266782358586025366702738974031694303154664598061043213427673292056936905628054489321612534514635315455875754951229643910761048933309346699787002862619202976213382156369583987684559244741318261331388747504330709815348980994009698425933527316892080660017911369023059926438275282768382754324003906633168106736226921207120703528780180915437452648192000910509587378705095776246262395921568470155596253825055197394529268943385962842235417583987258589494559673446109451960337813745132084529988292139024746201412589031960888534621342788742454758806856390828825024876648011317002940883581190543369248292829247732130200850232749672190909364527783269881288442536690904912257269961997658817617253896279818120843428110961606618642594407934167914514947648396829654115580632389096358567937610369174879316558614145467883814496755858015559516452867425637690324305909373640946736393524464833163417856420476552793972993352029350166138611682113656536956007129486512402683768715690237834765480630738083865221062825705693474918260437152884725579819968057709142842366426341055826618294581858603419385666903908428287704572258598327576238567962925514677061169815168079182015245282145444708937062187148849288316565099603736668989101920960684930500608541900196631036068559716824166833404955039140674458349754653439348382205525033429930705019316915629523893728359510598958084945707172469826678208611877686715814517183762351302720192740015560702811203902652542245075152345660744245455768903183236274581455762292574474108686142330406030076519033755208880293175918119366691060215872371104557567322724416563243017721120480247713432454228642539528570005023112822718368971339701204966004281327948410442127408627436704881107390436898689910239549512625003822363298259330134650922065956730558396425171967928787283583775644056608101470850874193116488058200003427794266138324093000645415212372532794473005967577862977422787705440987924472383377940787731349253489037907395423800571235134315099558051172098634675882730477169009807001792904893411615920731214849294647329178518541285220926592548378965747995104368112012037250317359031402845562420984804324253888779352242912430854458138613704580058895744)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2281419161134938358446809888973286359973397,20771049441046023515519247469788696,99064266354,3496097430124626995241842916979,37782823236946188090997,261155131941134673973362296,128988983101138002765302466413278485234365415276211,2535528504485741876639500746454,309521906696472113339317990,26122913731888301883112,302263924560206647998693191,243559584990426246123091124582350153138586386653672388269701218121,24909844744904272321136526599667061250393590777176622803074997,265973125840879272042708921,109472189022257566967891118479392943293438696590131072383241459676025865781191,288967364488604090190806984,170157735154665437418877463789403127765,19482031767178800021467,227297536119247087384543197,14328635748031789864078094606207206835035901981469027827307616186766981821273276694527]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1633499108755536558482634329275024642731086452579538311151435369069245512154706204526025207607652946277394094451286992893044888578699190553848491908289421777021473109572916796125366180451720215968838047426108379373325875390527695660547871103647841408243179134419922865531798955975681454461020160678171854422519030855036745726327233269072111719989530644256476833756625523929274828612326180274139809076466916903830723039287698194896601872403542866836424243616820168070284261431980716652443849161552713500389832508658550231028498399135300120150693911253686814737201548760300589322606479901443262446243597702605412181515060909625174992662900009680694636959999978727626517501966403463535882472497856286358559183911317905212695628010296373692443235077123046291593167475356991142003324187413054117537940807043073356331431008935866331575986885283597999926273498748431064501525004507855821358771495844474059906881571351866653714829454711164834048271603700437772808904167324420202218594391482007186097594285006406663774196199715206426943161271463121556851791442821503367290594766575185968586612024554661217671103229204128553549480341064053814317796467516298929465612826956479815317923453189323918216087366272282723455637719190491934264447469135224985282229199694518020296587023567278392556430368713022678662841097845755589325969841169978115975603527664390211450820515335825853129813839158051373955432076913968176119045074890622830020760949053929715853313952943237506418336991969294727637912549654713311679399732410407734920662575786846403953298481574956893677342368762989034815929081121317288160954482093388199735645055663131145156697889718462464078171967196168224882467134014953237524509934408953759279236581493134613557626463095328450274401464190169472779554039635394641473692712049866798753725264872241682104695684739159635664848992462102234062602584087223031803830250582716822179967053789596418128200572039680107873388797355154170980300387482722668054400965000616592431494333169511757505712069458101388127173792072730156728553502454483268320294288463574193969438199645661775771721791641242661875537727618666438933026036852998908561786176725282966251399056019624470626241945678906919340180895414990421905409274042540786798308392690209530122169444678840762573533193048710653677771534725775388316891207155168964315155776807116442991381149290900839671467672078083530787076025154094930035311311662298875536533659455367586964218312023169520812929365934217495866954415488745508182223477052419587145042240448450729643234530769803484496969092466301254028789611132946002868464016812017917305516959879275941032920979241617265475964201919323275735547508096653272495647345134687012633932221996222636998107803518120152874964430949711305830882477666339870651481530524591718968878074020069926449255888591369910764687470168232090315443622829350491286689008183348403513447243155515641652770802)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [253228318989209753544558128860113289282,18883091481073443161202156746814669342527192555712501541650657,2297853678904484611162687848675,2354194538067511119948664339259758815389778673000243151076,25312216875894821446659861945860200056044580411815750038339813,28558900489821163023960917284536550,295009779274655323624325351,7871627506722694863770722524038246201274212065740665176305,309516889110017677432471794,261155132914114527249055987,297427630913871382464184565,2069039090078490595482028491952406785704185,2305058889923050236114168379040911299444373543333855903995,1862074615857860480610784919804,25914941313970940549185306633797824954395839015742468392108288,170158709047117440191325819968521388291,3783299521305122734864689217796,28558900489821458297997686756884741,27155877354625513439497,1862084287411306759111644627211,17850540996659252407963183596749069,146231631844632595875175642670782005519,19229903306032594525466783772098833,135591316833763334302910348138618863900,80427056746302973590760540080161866019,1228152585295323912352819626281,1023675710514405512932405553099498145333552,27748544975168081707665874569871665,27747218061667197403461,1399324177317992033442748783523064127045974,20770772142470139824442782507385191,170156112898653103745347337465875022195,288959394504172196780884340,2367161405736433252528250470773,170161143778169461150926210684360343937,170151406745724802009860505818658390403,287377263304631380249741455799676401539586609199497618,30506011840789780536712614140756372,1125484878598530002393701526003538914682619600655237533,2967198744379665461162009586018801882664877371044177428894,2070073923553399467178153263519,4197832094177280417,1290506929471498934744806764433229389152675,309521907597321788165472677,20771505051339579931934955896979883,29856974733472189069180194777514412,134469569977220532463045815274796621343597138559410,469077976774987722344513971,1279545450722970522794575584202046189519301,386718882893120170882818122427405146353470225593222980504067293694,27585225980556892089276745263137279]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 288370045619191517772680425336430114330439365860754858422584613013449400483001393550883971327964610560381707856705476286998171606264641884133567830128796049093601143873497050699005043467685387439551120831690963773670560340083685115428176459195815487990279651053404755988639141718360595121171124607392853903217174416827115781535551621672821984361012826569972601205274832798157556671737870517029081977377179742610282291298617742825957469266765672427094534372679637618251078821749815526696899869968157056970054562794919510504721202485670795549735975290347403571631579805602086405169964385464261433439468578707164148705595765071948351585532933990665054375723110122849444344765307815443158497943959322362440822594126241644307532083255131674576593149161315710084837241686074895131004449542324204328587465923257633595718522667146433872927561947983253319628069375076280953388454559907536109168649018977932869060996595556440865435505046876245033435359872452530512449472494868445074563994233663970496102347925528921049014206634193509681671787311713837909640386403303779107987577989536162068191897235832999278372990404335531386372259783320930214751925836515338463630918956584682909394037900285694889657453837085076109624401282927824939410008036656536673360377869909409524529993820287970449769839067312125304366402141860800842082019241107173783987315227281233345607607563808847910262784766867945368108509691748573054914048827749594024510189862720332382095608585824994741269337350031409127384333982264692719640474399230555455450709094256824187295516241073907766720027373934213589444967177431987828603095983551532699077855105540277728302562160872086103929340121219322000398483048096554982887619814182011514397813647052029110459493671875589011817336390316490992649948066255769840185808775952481017529278093140413488391025953616478423334984627959550172760121240748702444463561014779391688823588465054072653070540791925198446611260593958136521142694952131688750609575997978710799151383066439581846866407442947143355471695803270057644594400336858634023347949250476302874625134421310550413653517606236602129546545706313476559601216569809186779956364688182612659186891007736409911889231843444282151943922601445906117713211866701344107813468855030757616549800477649758627769737556205679851600310176315108281534896442888575727818151641866917786284153694451129203356654881054868191959001369781668115344053896963824841082964790554936368745665925894326304547535558318540458248865984294331143244596730898029127219588095106798522506656368431485569120235937188974382250909247728259670006666840307990382297568193897096525491728925770891241017500601703933379970753694653469415857200709901981053189037224049820694297850028940358620419995430819658346678260774161017565388774025425793919356917897514442283244594811679521815889635832147490555880783443434811758852290944192224010856242841038244499400717187631363754500801980193837120844323028714474733744198114922524669044924020864580967109018254356529444)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [27586226269962689858565979925824002,236621487644028318372981568469512667718,29075095441968912056903,162184964378315542895138662998074638920,2354194540991540267005882005940659642355142629161068708500,227305210901653616742777494,309521317193286483294438126,28558900489821163023976310447588079,5688997635963381184741064972187719611745162354770095915829,84775302320069925134352934378095560781051101758274,5689174233956457076325491031780890106848463475391836504902,421298182894696418531527369479049830328419597808477728711404307298,421299389471537190295368228599542145254198499628612679861853635427,11195975963372460315880752048850093076843643772,34643504541972847946087474830394263,95842255768,1617751495939298475546547676103436960879351516492467661200055425188861,35273255408184780571647]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 765982190362855653792864207574168436991513040633443437020118139384175274714398237494167056184941582647153481466540260442881089826863444279192523510288273538988980851815472757156875613525529450556260756892970550788745666007944937089759218356078026357670558495015976859945380520029252075415313073085781629993501880572961879831207213402274193364597613385400836336183522163252295174616606821187946686831877836595934788300973799177267879791646763349484226471266038400214423106318872552390472745523116257341773302160912912572565376962318421657375127367086469048820532902592925378588260584048991054884011218551262752917693320535334761899755107839962776384252616260844797081441001954816440599882960489978600974638119743346858265783977810679559765963960308784191929534064105606059768457241667809704243803863161481962578602991292483960328253576377213272055259621854779652893617300158627527930592290548181581105881809551046421704144212889315590372619892888968601570807853457974657592574874970483308327873064105025513968032538470325330217656072716191602815479560547939583669550842887668580790089859894095210426646797699131680379268092931644513339108675827103953770108334759349856742161837509886499840041654525440234218219982184456140226028909339067271404307110246182429602714654926897895301335795038515428021410205285063436713317578112745803516757787255890408005166489991613399759970287135628660122851527562854848029028847655829069647046442698007800058435122340508364989978297098732126443536711247210339140521487821209310037362419326751784315355641166903509851812482230456048919634642237462837459595731002061859836138021292456861316227002667705801163308590299615929116679116134168358068097679845793148001705701730987143961042883103893226873101946739533986383600430181186122175578827073613822471340403958927423017130960075074825153015380911076898368360347275947142547121525058528743212516959036756242993184245980370680750970218191362095171907717623608479642151512254297646024418696695241327342598577874905872870697399415808187751645766666376163535071398724962900172458322796708544041109425935122415802675712540363480775710545222249388280039739660764792977698072458563056370443496776208365779443184965417508956633168333680966660621597925884074304429268335165910674371268845231945503740931610681544221256219909582408847351194686614011548705530263544009266705106628593003159393793600252278638652323757782573775931674350028053140130315884293370732740647794631792128850610941074289841756806986834853702165339375043199158783072220580046298356216429955089014943445452875745801769006848189088375462709312596072246955910734110988837945644029166436430065830159506254213074973000641263486033604261865713014594860800960288035066793389759356449816854175279553698268790954508959676475539970269498307899178160921901032724625)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771663597138697861373962836722692,20771663597139435731136911218787333,3644784427818549212905823814662,30830530401702795198805484865242121,15254711613433409667950555734681334850286994443,11151712076953426178616785884384918095436235950,27746569437756197061857,154695910260087866526770882259120461122851140033312333838810236192,11419310161540560920952526444180803385414960431,1712116246189732189510756262701043863373887120809507314069206315713881,10061125052635147214813601842742621,696978715322273232442685178436080498787702,3387157494937428491865449776531,14025979808146291904149651673692662331665589464998197982990254476940690924,421293362816436912029868492717416059031586406676651075184802448889,9679214949693342913800686883293011028170294783]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 326616225996262530888052703445864445155849147792721044856278026524671056704403968957653328172310458429223116926632456176854440557663565188125660270039497106662418312557378513068092174530325030258912443467598570689224015149101794031295063108351130783223423346995236954584395763022696186325730830558926887357268022602758143011814449103279773796952569023479521637576139869059699731767759519601915489305080563568742299504709571461917505182825156506924555338802939654633493748936460556339393450030489483593711884297435371491235075274066101878331176487549159118971030107645699589506894296972344339362023656198702809598047786812456475305642027917180982942092826754987067283403745047528952434287927503232443370998542401301642391317023429212260517016584316194653080909358470911736860950517263194334682538424493545760892064854248702241218136779442977724347364249447986466244815794600646184676000074294407524035783374346892181422976638847171806770771101575695014368945214867687220829638687546145790015831832721850142163684711296673887630990779953743194377810293895443114994102207468322411158978341592585025005718750643436756917837512920243454340765608425369652749425745297892654344932773697727912351682971729833375940737093430605552974311771675669792267243638694855356414709857452476910812093665505128001630324248339004192817089689356985452606874933367415924161799730093803171600366377343678013799174625551296008790307889209387018353454419528485617639822398619420353099975622454013715680738950010078590960964970165318747038613815136849174291129596496548926683350196033637379205294008643067701239625668376000498277742072020174518801894646083491434556025854960012426882906905069288021028636746040193952594912748449144221613007460870459537465580544013778570993337876477831737961645084478089672813043756690077266794567299358616917441794764638011649917523049284427590481817482554075089710064597820523984411697317474943783267602000334502403656612562366871232835667395754194867352397359353172918650649208576286968756791188510911943936208518832990734800417327897268130161983230984010983739045092271111377821298106758292194316761758397925195156439346493532604024407817995142512710613830438714640172592503192515914731581839238468795239346873572602678490689336821956286944884099068887951020238370672009660852787054742226872183343706099252326914824646425341415938096333323202783936521591124823533510345228861652402382421601961510040587048873743994794843934885834622700205462036246531777561508777740146364638538101797996602742827206275474572366348889029328997152934231242914583093553724621839578649606004070033923659940173094252210997745597277298839723568717472379325035214349833086056254967664007341191202241473059403280295450968000252860203846245225752659394390601300683008975340190796564884497318677675708695764452201769796301534162509889273336999003765180503821)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [680631866995914133150873128832839021381160,355470970689502723289734115204068647963029114651162502398546069037,265987294922151439010514541,691536856232048346562072438830242864875120,30830520495764186554722439661012598,170160332115212391907878313500628928138,28964152526570973050110250131801739,10304662541237633958188501883733649,2179035620733156281831045219988,4060590835221856577763650651797,3763491271455481086040643913367,29074789135630457390757,29074608980639240210117,2178967913803419855137935214278,208997962386198730665453750774036113077932054149968915027523159774,1393962748367875472442148667154574142260963,866419994674916,204061448714235112538988843226364061562983846553068175437477332780,288968249103578110230054707,309521317301526822622414644,309373740382792299236906870910034493881878941953617286691788310496,309521317193427235816753121,766332547207119130048918626672008609357304151286401000,649560389024257834220826121529673230242051499827447791,680631866995914133150873128832839021545456,85142149584033595474822487689098565983549626173429,231608475385374985700210979455010816132411175250084056616606844450611222693879,3451235227789143403621088718312176577044709009320879201580040548403199]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 47502179571747896705029266817524964321150400606599817524406023680771106973164551787130818986239460357960773432847984011700985786687677086964009577463718274828726929502360965709780767599217290691638365525681585439230779324457783760068822215501261585133748616005658000780690718204486176954431438432329365231885302134252112666640079160115997195100884990876459181457862261742736977047410793710663101103846285391055434246460287725790054569797114194878805939589141452343191718932304364441888399876677245306182839185284892082407979129562506075718249642847198184290082199825402579799163784829125156895324945597597855776184444385578956288366493443102393269995438504265109760985661865078784489206471777637514481351143211436922581274780960189559687861303034154629948850523046865858560016975776181181317633942856288653472439482039409937300769593028387618060241379586922038461718381115366349137825836352606888376430529010399893693939629662830672057874170050737229205499430652136849409601052570779681528062001680406922935527588546713252851117729693550817401152490648919634561032176899360151055007157865372749523748071781994569821019293067693491618241107862809287404161490529920683026506025424865864486447699683672067021333465896343140611599520870329467842253802367548861721690338244334379716214380038846406990090992312384599498001014782610518475627777851572404555930200875757849038253923059411745776796861079629754043987095928568458679352203542721019723902079748663559631855915935972104685820874453550534363663570322771795811392007563966970607850031628625545151343588817814975385886486721285138737168499731665824082731819337746506728697875536039672799181580893241010579208072894288679349745295379479641314974226985901885591419859262541529350475989194178844605096077333159445230398349665872910375087500712568978510444528670900291114270460697999350588840682302802327723495418637134239056139233039306587972750074368848191247423044881390405836927654645056193028561378885773038070058836288110997343684200742103804138207618260434164556853835925917356430093290745982833676764720093520370549561862929874736907402865668746799763403540001144526109890093183391810236596957376018757957572932072430994158130454127413348663082165616637490180792844526350181582871520379040234942373563053861800001500245923755407323521129537969313608739824477554930286716512293621239259373640891454523000890704199689781048255410461108802144355372081960024735551741253663583443167752889758724534821283419145951174076171354034782862520632722327732250716727419220292157515824125998917033415680029823839730415765585429271660157524597077989945723098679163925527027457152758154731244880218617285113346261596735100161918257650373241000687162378158400915100481521718011719188946324252181468230083600363906573510893725878277137189276891951441045538842009609428345590969540066955927262851575161550763829671228725838571037255135530932371616)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [298631539093010370434975790,34388009956583444465712,20771623995141681014752196869376050,17850679612090334842163211281516639,18883606405563311772664589252598945124599214504272382249814205,5709671416650001142851156340091677618335434943,28272869465364173046263319623348424436914357354452263460792042548225001671,1823230599086309361424943079071697507303934198072256023173328213492759892630587607,1307417024586530142936145742041,28558900518836120690575755425925338,20771544740387521481586836091717852,261155132914114519732603104,19482031696802539784417,36961880142698675099418063043301249684178498182171199461804258,2139382847946568092348486043913,355447867472861578548634545589799137743505932105824828921600952673,263305639016143859154789011759876931011766318418202169585598351743,46773628212517074228457896424602584938599219415463,1307712109266551193418008391140279366962246466019165544973419958913508,5709671416650001251793506869829949262826326502,17670088404216697485858714560527619201589684847981906110993753412657629682,2178953410826159537655194175988,1897315820763573707638309787528973613303752061764401274387200525868776900107225595,85139651846114881358104599259548675692083844893183]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 157775379570242700583058254991947804466413057515963485912828485901454854684891536129113974522673031836906051029606016183305827649973216991190846442556095831809181496002535694084846966003488772887718968517076869028343507024607523949390148732586357374389876832962211573211613280911091118430479629459655545829154039495410571821413353594552888373337816297825957365185807489051334225702593338396299257035517800935494220158403388228051650968327328092144233543111729761772730368364289908711649584172923945468244920770656407702135135999645789104433951702829979025885582150258589200829829784391271288637874575265791123090713925262794450949084291120683400295095570279542230628777945595624578365125141692348293976455441374166585901340147778705643262051707427821851947152590617717832897071994548211811590011573555156294949645658073707164097408036535678892757200739939806458465184027898251703789050835317690039011553284541756263453067113744065987842232450611550746379494599436029792838770664879497317673690843444488020080098526293625437210956654744229369682327902116278673371670170400721245949337541085757518710617695948811761874518667244492564040394085786315201834791288905956017760584898674133626377290316655218265372973473342372315969495380523363060550971864139282959853624978045543879326117676553405459089499300464069017461830088428779919731179139426425488434529221923939765814273297484157007956555053945885585123629116068977326414681763198072230510617234344728027156170104879360441677234587012408887401793863974334819022079992145408089426576679258391991968754971701833698424738208937881975390646367044252594966188994770904880369877510411624253031617131106615060215841946233177588525779951710898567675545865958386806165184880453317693513469690636992728998992895097682493992195092657856295283850375705468458259907940949909310441730270439577700303537929242009915669702513451918712024981637674935803930757271065601313828955648358868638599453743074111730972826079613289173446152295447252608015999579119162854163186289324478280366314378340347059216388061910466794394017990563021441339904821173222959181498083439550028025645223722569583442738787433664829148750527088023481996023066294332525898011061086318005862984171684758824177651954484633204416922247285697254945945022363644569760643001923676966528699421611852977942018667067935471098353785493483516085693993594065449010972397403059285028300336743403580197637196758565465771951622193958843531583839840228625908938040121673017333115202209326916368237462748320612441150831884813406534371213687525297532437778451280815089884329139156486151620430011852874798821497835047307939123302903487034974958046216741617422787702310999636798802048836517640076022607718432665925195937084112912476862733983256579481187088299914947716860499696219345405681497460561989608751052837600850732400607132762362802412326066460689378991328233690748067434269)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [18883091481073443161202157411428667234985128971578438301403782,1285044473919315515213890987942162798758539,1197932184255255158832721918733616949152397,199124935140351209027940822604986156653703288763393651579979713184,2060145019929353439854069303974,1393934830117289168279579051821067371825866,222456519205638648858430175,205706952756631828712532382644853134893268455879851243059135269687,1938453072505124126963317885601132298521400,1938453072505124126963317885601134714440505,83968790560857883665128205353010952274606923972343530946841411,124961793134527297363079825343017143114,2942678815725454302276535650568444677325248370285314460491,15700405264262248925558997399857179481373952881,30993968195031113955200339623758742,28272869465352924479953506691419630702267969216234608039835562998377892763,2823644389938805964012797600884646083536141637015395474962540315529503347589663649,83968790560857883665128208676405539518717547222981931212229540,1101566312147279249863993509174112529458829710159432637,23131294827904687302528313920970762502742952152298003543859343522025592863957820001267,1499433557004537667945191091609735498393771469267313648493595424189027047662836585461904460799]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 890938736147179695832685726557539301130061834886855371298140413269996045958486377432356053532603642618682697786127681331560215726878745445647298840291452861619448048640951602135504936586970615425904575603028684228431569439969882103159547176257026544289825126209480844635597912724788969130212124545758782745555822571472678312644854720806612154353763963004217282669658147272942596318959226779616501343897996238700875236265316476783609490413588635094246916099027378518268639768853195466771421312906535936418381879756540590704517034866153691943009677975397407435460869678398252732674749461370400996936836684348172193267456847748603498455009758618544142692569369313970944237585510187787718083519973898729078408193309738718627678117671422395775859030510496648042832136632934500258853447025624945661090525148707496328607905689920137006744995922512962409257149396267568651808978478611219860030287800152121909949677623651931699155932252327141202763621052929688262778379004455759547674538021312822348269172199801571558619923509843708588808529739633827682969541133140238622546175034281911750217271410125132903190268919663200254249395048097430539459189425928149772972691721002280963778175700795850876122905165869814649243410824236805281652090927610010711474240171475370192165796605270681107095324885732787167551601640976527524624605942161170536167647971273721091842877751122949439102866959209091017112959362805153109745378599407384507159942433904441782062907577299087728111636741270426375404732914203009834800037273735095276566702581038774127059582775783865217270141541248906087557921071518912191587237726416426989130188796216874823094874265146899344912796363100240789145700200501502958189835017841850020909180455196224821874148819966566580553938850247461841261721661091435441098979007067986552345567695349514350123570264879270227669940417705557260247838354560135689346780982505468703362339263276204829581720125067481284486681739852739225830283286728543319553566262170033491240070851458116235025994271352322494491128566292341210095487867873447833751220819272649360936757870754711250988191399227099447202930213665741824206607576329833547087544858771250250568073570904272315561832600113637931533959928725300745556210448632861122326791346628511773851377799840654852005328182530906360644063453824461260639020218894093068096711774606758953380518092311537127917326667673865779396604257427271921379845436856512324120883319509925320390803620066937464930869737616905004932497845162985378961752537649751247328165679490901407526175141302501211124826088151783521216299747585832773426157643971400656468562543770855845683979749324353121838317948002934698953572057086925172585049940993547012302061121454955907785990692577428962118918720548093983061260686044819296783601588849627352324003295572488438121602945578857752255061740062443168930182680206065209255181720982811089003843521532593)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3367337155829680722554127010856,9342829212264654658836209840592815138541645832548680092733,2535598632220019807639113583678,344683152758657576315629516877302535362629145879364776419727022952029196799131,1140482081574953997029164206420623920737874516642679983,376348697252125282969011179594967622444508108118559457286025775820088480517296,1871978128940227150820040264965,23130827945154072995213176201173710462153332247175796833212814867475224931217996664128,374188269201742514880807405771922152402733224564641188,2823705901946303186674862328053705838877505186819526198002950228346405895866043853,926445281461854654428383871667895383739237047841154789483134869079691868724415980,651913685117432622882197973388411825348582148338732478082657852776497384565662482517396180479]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 20718261153968944165275801473085065603910986208499885929073290912209521386375523634946559628057808287057590741583037481671095649394186608194330781558516338310997369430080105884341755432096386835801805288012401984771398980597217502442249459632168185866093590668949191052788943866129781252334379382469925122324780015195392163651700493223452910278335807629249438037218500323124835313504384539442648805891092076637153891528979512177523429471411139392611865971248321209918121963472674243812944524612667840365200633209084993127819501102753781297987508594745049210696683344944428147085839758585941110103135767064715680032349465651102405773279972159214278065657544483450086437207818340362712040936851636944057199123450928216466800244730020765083064042852535819460318754168910012024341130059948511460916914434196785189885233021774937319325074284396182699591711867302285567035581180806619531844050846007849083688420925507736383684068075235305667102689967562301291424481384065074901304878288531164588455113850338653959632335807545122368747892795367359326436886252558099043754960477391809016607123660573290897359471195911905838632920394868898870113316113601026100235699171961838380302805953775705825226419155450613757695177379018911526570437884022959855427448516943203861041222525350741325609780743366002387978182756566395466558089750758125647506232604218465901202005055117078520831654898874092293485909080945309210169783835864940931261773741016889725520940098770777044514531673731570821247208648711250179569719902907712202364892624579496758109401659964068243924654551141966491700616763527049493143895029880173337149559754617010011047296295877601322868420029172363552340568117940476532877546064281460807095939944655711838121662796232839605834102249283521851641568604999345943808914680091835872223342739811674413690375418329900796567156861421533121927704164051258354356682042316275006824035270438579825536087137757385156142491914428519600090979764819839953594773626036610971465195543782912253986535515464677436257093634725453295268730132939619058272913406507683727059086757099608080463006734767117926001302319268329374471473672521889204382284223266443769027239647863099418959680913662525878413518698887666038473310494842175391995165915306378105684445648871914055144599897037404980974617216993481687874804316329037368653387497320410996973717198537289609149387179334861937826349889101036529785100843826557947646177407432971026151278500879029342416421461783641435857903862997856790837518504509989486176981495532137166125090519805721951706478995030188490283417262092570938947025377079515301165815798708796138861765566045100514048845585896424451183114386440675446521914649385811310789374540000955557171941624040554803720490872514347874735951568378415145285870442746207531439048836267758847684)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2307751163739633055309863341682,2535598623364970281461831847539,30830520495764186554687263879352132,205706952756631828712532349977080890837091432426028547134221078405,16770982599232943103752733316568403291256147853,15542714864680484073512902760460489816629920173487145952368771537488622621036407574417,680645826161727565198400144518654738714519,64162286944001717069914693200669714101855828697163859517381895370717877278101636353511349,170159196122078928687156436324649291710,13175027824209414450205626942995644125966384567063119927265447636259917251485070675960,2574882265397820578776795245312673583557607299333832232300719886192634,69999733655432274809074706017251242839123635530764166409784202270383519566189905772597201828615606271]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 33321805538485634582765034586971319821334817743135229751137998414402120896590257055420265993201232875455943400568081894358758062463141093779122924019103187085161196253357242247199511443035336294144887363227486958437310654621164530815703988788519632602043605454900047839347786558883120327872923023344854546852339263600023752799150256231829878050437774346934734710840428079741171428643451607151440986187648116058493126637654929281860895603235368878855495805390048808520083087096621857291177519056036125362854289472372624113408253624480239034086486960782042388238840767393436549911396436992094668754319479112339586763551512492184005242169289381942141624592361793660378608269293918669806858139695567974740242755508160613265689902808937965950148868403910279464906070259469394058600353451729472653828762089514571467193886823258149364039448516036607169295333347634628982189017233626087876543931298196077704564775299279549339708639719195768487903651598587110413105269564127179785668028330015479736973515599933660664662945140349147593298566541227620414935754619511338359991738599677937846657008807862528363008475267572805822885590334564616279649594046983590588434676525029360389954457809765869629333995463915821864037777178177776140553199106503595076059793685742846534580813274306726815563055516966959380255648992208224216465782264139199780521252557973520578202624067045794534452922201861565984861340219469063876386233153607601274866953686939249959820575785282021871857927659222933753247328393714308133198402121681543694072444161677526379760631593181878731692312626570453657544288045533330545670288237794871018790616329602512273311598085893515773303377769230095564599713343499376949814467800922629592818965191230248642704568795776588166089263550548545307695450104655390401339447977841048687199180121357505424380526755252580046552482352598359911089835372024406306428279766646197684377353011878627947751131217897700500745889788655789628724654090777772886705096559158501286135075308355773913000919903971894761661122193842409819920311125511270459681992626117587423097540571649059556688516103864232286841121838669922327743864131245064507970183932220811488637423152442917286232093404130819926984982487903368331770134347168752382233472196448181128445197737086128364935916631244973884702229932562136036591793810164783062368915811455207844457299411732378778405813072424090528766635902427352368682520603631936494682116714748858585053141957632947954960796524520219870116587000376375656232594214578743468897368200090137782319333424524369446467161295976934322920406216623357893781099561635558246093564659867493527670590646081677908708817936051388978552769762756333116385158640187941518641156772488607265261268543904261351903329520466247349832706510640991067324162673781917599521007151244873333921700414710662434352084848973812676528)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [4103816282623949409550538404564868031792599086,230923427017410153710211314,20771326824241697713866615808119040,80076630472063231087376126181592976740194762462399224458601190401054431160889387799171335,1739122272408124401806580484874901429153769538238107354915248202207663,2535523666421370264075032482225,230923427017410153710211506,3171889999963759237922731017418769001353135077590532005099865660411099707697418685,253228318989209752806562236530836001214,651913685178015031305518528598841820751705414440685571580358190713725640714168421065504739795,196317581409065954365369543812286543747672219872524952563094548813049095148014,9679220397535906300379796911529086679696298480,19797929626853561205993386574238194,19797929612341138149772696921723380,3068140288007164370030203861287617429745585601064884422990843854574354416883880446,5321207687448683056092260405353383833442574752087875998207]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1416496542938024416515657198098815209512077203876237244680513915345450536976242288982049904633228029659334582589326401248877824300795609474128267119879121394811053049647055572057022549174465094117127570118842834928171732451062493042967752253256248448754564350029554086479167799797152827866279937112857141392410965402614952454415001494841255244507061920738831836916321760599743138305093037463559637637509561469653242707216493056485756680931751637245899674022488568072618981374427723249072684429570019334722817850995895318589928909514334296622188216822233286665924356788699883198556857241090976327313201280496520080975355850580385244494469867594497574415323121298170365967726536477152143355115525353333516083689674625864458702981300717136494806621362866037058631414196677001987087166274837287317196651258006694293515778311112076873510488877060948595221777288320651898619627975423257549576889357689200047339309403160471850711296182835826845959112044949110276110364459569764395725480677286660406988861509212692110589540843780886151764977124200777021125756048017737570421152425535501664543161598806042948927218608152466456824740817622448484170256454569534136982594218423765667280821695782231723183183450447794110526008092489558604117866618851424107116925363287137174112277394632853165832778861710191709595441634344061537876677955302507100562818768662619341565804382564929687089095622905314588609545411876212578249130094020986132475804620430646621060884529458176080260988547532477240265925448427846298332830632262309407431544679704610204935096583993785378705440860518998419337425165422988899333737467975112597116056604618992733379879843061447529079672669246961661538231226413278018931628790759805107598708204434027398035075587536990430762011516453649856612396912006465200163660329049894782371843374863714363822741281280395680116486922438302299140841143373784921506037156073558858246257749282718679797556819146658590353301607035517058340427411197005054460312149641431474235380996241324187097269200934220004350807087463947820078950441683549086654648353036840139162079335118207633279906038924271998144928344655408809396040213841051630166904845168756760367433671104859658779112281683521067479373339535227769442737583230017176223633284752513500359618839121887460170611185578037919447859068265609870709879840501116788391850451952467554777696155119766318135456542804074090856167294796009085163048966554798988992386812057123146900724036487213229798611094760666629617662053513736082038809570856684304817694886540617674189928501815703429089862447666012209010260735654649682466079501985284771594152528707232050712874832794716961673447707296788324257877848818693537204286482446873463085665989166936209482578902120327071995015489852556031988510369800902338023420556667324241838206572328236682671995900045455750745928137648763438001246502088019855204969)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [24339961233939865276163394434912842,23070556796721799657262756389292915890088014837552804461618862749121474053069187732051,138857374735248181462089006387063578047472749957730,8544697835095803964964981474406975887896675402035612548291201703077592265851717260580144795505311,2535530924109403565029295936215,6141472048444501191628070398826807132474162759375132521670328842953497332237547392758867424334561,1916577303737940581727798485243998382084935,2925359925762752552771929148703765178793803892829892544083807053173576,265995558306801545015481178,2060125672098058715791563445083,2074446389159606294991357841660612915417948,13805123928341811493977861668450295577850308662613521579012380363493364591,19797771156016109621097509833823091,113091575220976118754820769687290656400722193488472140769040511917329945351091,137396409470041825716845828321281601306563267220405,696981374021534855929305049270319038747576,113091575220976118754551050472098259961651124411693686352723613831825631368174,113091575220976115540454276608095348108767008412713543549970853797205012272123,18824215524060362260119541313459199]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 25901605654950369496043209235030138972468721181407858392700352791257530819518311410011808521776992564920841850478755938173439243571237606616976633744390317155537177410944839124028636166118040634505396915987231739486525776917141620863230076762893922673032002886505502146638275208558615615599855010704484114347631020947337970040842916398136628451357718377152140648689423622056974769112526333556961737025649833681798767135943951961370015551934267357362420427128476031973549315321609471415438625960525489177828652186644726464541324662029678720563581717532019981548637495210184904197504349801130913656206189238068741381254891439238848482089959430722846933018573409082326584176590438315903354150673648885779027266946602821863912682428536943935334417342514531393901536365304764603180560265949979482478429260245659431617375853621484390717390544713426745010018675983767770903279083516561605530363115693903855332781128839119375075099843862190262550022599678765566679347866660730651070204527714549059983555400277919789169436538663602280735663821675537843322604148290597282376951183588052330989856617387275438143454881295874637797936635566962928690304457253781097463000447178417229155929213309652140055178580665477458618675792629200822788994048052677885775596515013477663536427198694171338088845769649856546618887373734118749537878751372963337572068760783712423669602292714614824452190531856467619612779492663789225002561294758267257553416546725841719391431591028430499421636410101366161981571568993977855924089331755096390657763077337323624419362442788663973081930257859834251202046553813080844870061358679271773066025672026700713866886656696577416446965214318651351538331874287270219204849868468948633660038727130180003418343211308388596843597775734787133166432351270347413778589489495321658280858858248329700352515709884175986838556330826643409642111129849605075776313457790651380949022698047130339988014530550632399418844941437602008848431699797170713113432264283858367072585163272444173467181501801554951332936510738957926509763640706662748230412254242853814169859727113385296656541604032109902268372825762154439778667911123471792067193635626533507318183629503628128191888557887798755319895321911731965471029680262602930024039460822236640193226049136980809015022074924469478944458105816889546060998229922324120679721912545158081742092527847882432891427689836673440056527582708969704747162347506586448721762118011552542227637352508170908515678938717995203163612527360939576363389793300836022105398093275036540776918994980816908831199770388575388386521154224093717194635770291373401607918490882319854729177801747685768141940462555784147622333118361145585130063967950686255709157320986034900172944829094826059785814086461274276521899916997243081427947301200582383381552371223622122638600847050771049708417107906)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2139398573428091102713608950839,2139382853850444941256790135876,143571552982918521759669971539892655182,19797771156017880778713777266512989,1053669613641259913170790741251963410240296709643850944,261155132445660990427256029,295005056259517751550956779,355465947880030080264396071695662737101796177575378599886281463029,261158970233154638063097079,205712376908135050558011762135250704173722984240429884065341134163,205706953467715747811977586279455500315534524867426041184584357338,1328617233046934563349871148308126406170080,15497632914109742028543227503498721,138852290470237246793935557524841239830184676742628,12716677914276969687414068635509688561299277981837766672091106816956464862146400391983742182381055]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1149725872292185016968029657937502588041979887542900905571988229322847673425203041507287435340552608175230824179762553429870548924098308269170418490494905034399398148801296814479477303411335399960431586568646788133418581617444728950381780048183697766249371283470336154859104865879436657773525612179420738268051924712096998950731062647239622907817750384597194775860974439682712419711314260791932186329614096628212851520126046964785587469304772946251658915848821660918092677899104522480307571327929215402757320893133876466339208226211309200793757114789218450540384657941904961013096488491617355860407325866497880210658281992270653726155433508059087098377470796273590082586148854370739916774373103857209184966175584356133508311851114132116990323198256510324854897696842151741100185597320293738051862668609307127628024097383335631460030327757845035799937711016649713912836367328134007490928893544851551210297425305309273938525892229506702214011970024673638134432850457348938868547806275112741997743311898577723020396274265543964421319639545782489891207947406184350721253788106482747088007246847378626079737669053742308158866806155725913523147034030053559894846902774468584877710881815941082343994976331762610061887333419243001708019801838947231177461850283054665322667812031907183219445821952296107284470536188994204760242023754897696901954173802763185745221751988093437289776371179576752893796541464583260760224894683467290444112162672302133502293142451875797073703295339736506477769049602377174961145640121014837446139864930839298284198213440980854235412780522562110062537054923012010777222909949587221752513331854060443220152078287078365554936315729172877844434152642865173821028862149021554384803968704677790730657779214620899245863281533577374029472773947207484276282741406226613305792364431541999929636435245034704556312220624615197751331129851108865363785661590154819721909054096042425185825846761829625982871203767263632268877900778654846293711052293628291292973263443279727072480170135087291676039449626494198722680125289791771860392492864322840805362886213678874395493145863341608728054208973655459038978722990689782268653661503528669519493055354825950126578281546189843623655545617105621992176204636140274602574113340790846955218200045602605410370912414314770967675575576887511919498794555577685013885466834520954861483055253336586352425113000087681701555054683990694614309450717920937545551754062000852123666661107569877849384316618463601611802549522639176027441119357414488466363286875458385082482119428595640400395783366117941547626817084775848071900760922820041305013725569016058220775662747718053468721545519564644505215942127943420977601757746213030458921080289413559225622049117363855860418427407273950991420825171030311527982923030928376290422600382432483978864459099985028)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [309521021180690184077530651,42388365009856058952984241292279078079973869377082,5174360963117194696409209141979780315047679548,20771326816993160454655685795010198,2535523660517745601351355520789,277818063226809448945831058095985022747,205707355226746741213400693503712138040590102356074312837730817901,4512041061309486259224762421571043917481087362160628094836,83085918346450797260202215567088703352,2104751010620304756433469724857938794534940218108372137018465671169605344489002883,1685151360999722106284356326849259876945186306271960053917771672737679,2925359920339091454111298426532305781618036059848078441807331857684392,1685151360999722106284356326816592104701050899876475815430468315273169,2139382852079053137811956062165,261145687928841642823145430,7356625184948246335426979297019739544435441886731300526043,1685151360999942791630378687618219808261841244030306826386806621231103]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1242142255943981827075654709187702508686513039659543182092573885822793950600257095504868366824339545656483947675739513548203585237806181729605301056861939669656759598148261643471547328636094692992245410469531814201747451781959705158423264375350837730712387873318601861603041126619685003683177996321776863421693176118654645836127610153982698087083256620447516632137988635466855617127295471966210030403221737357678482285879720103792178810434096194002120379610075418526478200307390070230926131192884153516269967859647455097032227044846580845338375031572334422295789373591524557903587109869361887433216005424959820306704925978488808365704687740019225860699633541677888100817111211872657256686373666739671551960043141887002218609804776636097891314801897111850655973871434632558490861105575486631857528470780411059557964317626019214239643901196078610670694089746574779744191309027250662354550372592573483791425565782535204686805760728453329584860779400239652208444495875010328033465644633520873689711356695155209077772813041038947644178313812034407994671349873394140274851944880322438756531992597060809021530522019522292233308347883068793488948160253747579429072145337804144228724713510539247571164315110698798881913636101481653456783307861610376627064828319541869698323652399596183293608966826382770529055739274238567332597424924566493958547037547066213178656508381695598752825096977211403807297273165296647423431522331198355491577770444672942309259417937598529015189898586978941577138154410862501911957181421947527662679007204339932310310846055613270018592175660128461625969490891320979759186821001699945943177697207451201930771322242203167929782475199258676466095345876351176456932250943485105644840256815588083713666837034698671711423363460582277521614633837312084970830950365568543110905496830385120988531687799469423703288866440987355428537920418460903838107342204792126605800449157470745989567463462118251609369363251167306983123981762817883220075438562801604268052850614623387354651883804016604323034935124610462929758608865064086670968566560343615958987722727212745705062202748031543200244160454994234596443779046550391158039150108068748948886259139345702862671837048609257931201671559174133552305982000915523517930236000101355678372053311273464497340748595045098555319445323270529790978701691122840457637277081084845800471552289451299093578180912415631313260336940871961766642527626305078374153530545371706180646873329035944882589294539131867904473466543755239939091262731683316733451876751951941329451134986073317962239704688331803421964114096103473469920938932024895400475118216853399402355804304724156017863371176485036707674360655546466966812455925105950669988874650350022985563135367846567440119088855228939008900697896207424468195337183426099955024625681121951083637836776874842438375200)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [309521316328595364503640131,3763491271455481050865130690628,3763488851832612105955277461611,25110712006424783778385296628061632182262137729292543182657916,34977260815278487689598,2535567191292615268062612576643,2178996933336257329013024512446,2822620569248778707427927284159,24295845772037117829196522325049489694547941451511848715457690264265710025,18596551996449538070990,9679220394877206880283058678053237192604178898,2535528505667036179848013306323,196324096657614031639454405484844419789609333857849793526387015284329493453268,13175087107044784788838053474925890618589251909609008149453673291157628929676404742617,122299199174766398647000532723442670051,7877348553458017303775366781937596063867601102262508611413018825945682445290211674928498776103407,93547256435940465460464673011314141967551379298801,4152253086130547567728474128286272041314736102196993480495319124433407]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 12513849218420865440204954668642831460024864942101372914463433732297667070967925007330994169838607542227796048291262018910066064640336327625563275520710747978734108348073610667637935306847495023449943004447669590276101875726783805555159170633060116640592523868587924004652968277274762203231287748404078663021473700906546697608101658605090290212975170861478724152926796865487580908584612980058025784917630390544267404627084989066102979930763550753598799969773364840646978247481711918871403574727558635099951331680666271015483412751025609158327279845813137176484067670563276238886758354305225112196346134546355551026657446540748484128137072293033965811324840532854247280993828888999435404893667345278053747223158798522933605359276374931989993138673111163548332801336590341051211137479753554259536461000656271965120194324906582972691773020124877620399213398070138590306019936344108255032757838312897961243388230735700843807623399272898345702449935485827798675898140815471797809171490203107152850799421249287646287529298308501405252148242526736499178737951939368646627678780690088816984249433443895541221607817297463076003593692927734683999674508528355993858707910807695432315394556420545328554985941500223602049642018213001890604605025821609118883761003987125391122898251889639886738279071997370244464700655941483532182726955341608757412379343640623133484831948802239317324522972445379647456337331705144085963500630698434021242897081893270170201728187361967333089263665119205867800417622777079795508971807168515616871410028151038540770793388616409902694826974195184712565444694572085104549070057823428730073095564879296587416252569631057503317561928497538955505493939891336484155429684869586995587005305522173692897174057240138608201489758041519142599201351560735761595835503543676407644908296850274194135501811273408799157852104636953104616078211835374529847015930766192917454992611253577721258651174190082061442408400452522441021116455783337322736025617314349087326570226647427272164626943887033043052085476336234358444367401507868190124352235884607811760907399255896898556479327163550956663810261026251820757076550758039015887254106769790784795050759961045480934119001069615570799578076752030753889064305907646613396369525909156327115289510707781092366172263795164079256121768270416946122264548095050180479133846885188647085038095128930373545969603237519618161777626635698656967928274266660996201111653337849289411430626863224266486999943348718631945885359437887368055701093124078854345258445200419946338551005320481245010255001071108172659958086115430867020934941824694034541685295005704205183234025264732712545292457747673810406839477255790017845291290399633063403870218227749896660363924457333028070195582592971835859195716934569898093293570264473022571069794930267461442598427648592610431609449665461503781998442715656314733)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [84216563009641213871482308355615242157722184943795564695148477378309519893866828235916871410905143813,2535603466890064579184571406860,228505280230275716007975438,965648560722560458964874569453281361697051431550048616594140019456633524734362353782464076458,166172729059495779901203433767468194481,5174322840856977451371709639765039052998990631,5709518950208928758036117229259115807277374263,84415795537805400529972387965500185411,139583219716643022757180117654748524502697732758387,23965343830275150076866932285487113051487274576167098499087748269611310004,11171279979938968432995893495013643741285823905100958481742642994495145472610785188805,196324096725058328939320952073580382541611143508808896020181193457394289630185,1043053935130373091674912010553592523648367133807997578405088118642093418455154934186250492912,749692406688669167527318105059765887948857413926044250876901609133759887088009844237281680378,127327923608007899397810286788682226167560460862205127792785408441721296434742384597818367]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 46788367256686615253683618400392777200434323579456825400653014034671749049817488958645345360615292516577663754223375553546435565082802831921990647649416924923220951946836277185329816623787736405639959120793362055132518164971355034807259433692665434906234590871370702531282854998001443047941973035375169468479279811127613989190450101016260433839857042528828360547016667026619429804568836733865599142521832266914994893839814525428445805660695853507007560306427672326433863855567131805465252715487074450825096131973300636901951054297068784822067672552220286195211723988154039951096020782024802599229543666316176168889306078965181714486688259441760079313216302585802096001561449326125516824105453543193095014161427363052437499103889493989802103711544958923353688568528598532457299182106246511675748558321806502864863977112574259028218579516301982143041814445331332342075469779573715880441644484642235590402155715121894931853840753586142458188811125963667779006619133579733918751552162475412522999445093805941343939491558262772340557161173224602177818659293490335241270707409945941294167638789964992889675551760444710496686079618214887761410112237449828122905864239319467152894189998535956616633086749622439963587413736016129318882979231159393786074081406079980320295384944448754078365722763640123577303507298285773926491572050517689867085726569862442839167655918828252508838793414846396794388416562879090448781132643465088022147728909810089708319099281444847478360493669207660985524334570035914806513423322767958778093290527640717158668931500963952579860350393884434610924933617956302965194185944754612884826755942014669269859475827273707524701064507098623605256565374654620432691974271786574536449772583128617074883335022589501189564103019137538863919085465365768987182033025428003492695979870734996505499515179858167598239111724117219094797501643350205901973439772804399679514327754293094122235235851262258129235057428852184172338896262053378881625372146965297622544575939952980910638781731415926495802081703728359013550581697716343483540322348737684785157535627692341868690680838369837844278512698452411996238926244152449898837044982019982792732184100470575663313085175625429843890298413946114335618766651011603941896337926845963420318085964839343042630507538648139425250625005970524675994998191074219873089039136852517081858573279655496228491528773673994641990303503520638582852197407281160230160164567407450553259941025532612636497545893998719859498951102838732688665108437225877171221761511639551421957968002567156345130097000803071788545561234258409931483711531653076868968354563418209365584287010215606160598751952927400322942953960442657916453076564537456819740763012232810586446942953721550942316290840977657611248217117991931720479327432283677068635655236305387008381955643675071442304907593730180698833)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [18699818554285304610799275234692586998799462138279508773428327032480425266305621449795,9479216637087235373051297701701134051915602704103827531790270677347756618424975857474704391691335,1546350085606965687228981647318056264424520,196324096320614694282456560228079560119774615238369084675109305671208061263048,421298181325331179062997287863036153602744659982038559680461167817,696982703006072403377599915781830193732830,24795396738501280455903,170156112542091316681658199807118728433,1862084285050087471287615642885,278081128415299336834932030,32468539656637070859585,357098796181686006436268926930526950632134683878719231493413166412,261155132878006552507342164,573443013493394810786856197437210286764928069817201350166407649545701062213370644538936559855771641339391]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1799085638438588590233917550009678240477927891825664354081465489288076149288455643103858444387100632144736390075726111731072476611042357957218186662283865010079196474627178884546281906122947300960756512310876682727218631783363939292060309201798150669519154168978310908819380930932878118818919329350910108996192126995689923358573819313473225753252176006415769148649822970361019585076083262174846497398184381449207538381968539724112910160787940920347495228191289074551618736437892331778743582824292563313706896176862668203494655939497582368979789021157616870329611572864077954739868212221071674481298218019635017816105552159777947525412589299648568820827249088718503487161830229639301499981361002710526304586511807077262036729059848175300540345966534717373102909809967655762224657309250019931087441153411089497547774161521583582788312733333739315743762592320291146360708570879173946512322054354549402711524769415635514531010223848887341403878797502683579005216373513369361368637936377458809192279839459912725609463054772004171717595439577129616446641396941100656427735848339709552093201800686266479707168084365640323499422444074818609904019700856100929855463981671359488488855085968453278432472960165578120957139359196365017610726047975903068652251718898985833920587019448802160418783695904957941604835294944442706934222123864388476953322951280918994248181974367742783904455355357551953871875937674513374587984030601896472297648090834773117636338413659219776576977239375957728845183769645709168138937735585957670955209565738558793635264534172816751982139278916670430445499273430322388065739766509430916360291151514438054608009981079050998442600678871315015549318529469364050955878865688909352447582181099464549311010869312834603647862731811888819842934078876753511285840458138024897882222564234301256018845376638284739939183535539770592847198879598073518857719982706964187652685820694013601202577550743491576481243989790726195681126910101755907050059247747892588948169124808206080909943478174532004426921285954298497177486965185860997086587925637446860657191409475328126953490104475690269374364571934810701647366924192824853096721887667764049741735784478613764525639170985767758888632348773250388289485732996372587901793881394894603919962692227691816492962767361875789088829648894269926364981265478947180304526939483262417357982180120047448284905522903288783187123229099662807979708502043081713812872749123450616808429808476614738805020745141657740425218551638107598446923827789214411543065253861395263819583109993422044901958277300945476744480083250922224855165586040779637222021586393110941948401219588669948613024028408568024443589961087375857867976269499700876448774592428802274466804585146474624784530937699837706106860569758641807152252330350630194088425282692415874102080744634127311931062707939170187721630674152146178332612609)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1862084279737208899713297309207,2911881598536998448555940151396395416771133700174646590917491508272685,658863766751302286359367580386674925919795,2139382853850444941243904974527,170158709324407545182366215014141845187,261146277720231247856033476,17526081815759922472238680201912009,30108635492477640695505,309521022099644417903320792,2060145019929677868381021691617,5296675774845350692011898156374366865897110811755071823763,24307242984295288640614315581891050881001036232401146765008811,261146278368793577884639148,309521022099644417903714222,303476393019532904718557103,1294232134326037829261684608054807459933312305749932698388442338451411,21156252480351373085847034638930219565428102734353616478082627915271719902562896132317294378317006578247585238390500264927231]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 10405543314073874722319904526157938267826124268309241380084037586537880128952565404672944533852561913495221504335850636171002274744740765475606980382253774368782003758173038759707626191136189511501908015651478029172885201163908316219915995641606055110823063651281588375294204536078449203746851195305823349796825213872480537558632238113735901131877370884473565261343848945980538690516402824205097652778364300814462369831722554166683397880099880502472594745653822846925508156415327165654826914026031878942870958463318934823989385681468641486460052292950468235334665124407191544918656305347384226991104771474966326223873592712028272683453814353989097242532099273635471040209291623246107695277017122482499267443662654315060847152563942250644778074277212368870636206336099290112631602688435618666713070422188381035612012710771565132500675981278191440989203744610787783136724583665305180930391629712550530325561561594941292070483709140262206790095057581419751198471377686648358930065449418545863298352802107331536064200703538408577626314600083565812889223142087134656785334500889548570908440673712741694927451651583761335680395280564736552051957827144168972336645360133220548077143430649471104228757267364273348438891910801148080004907777410101859388993275535568097253991797230126791310197971747365866362195328914625845856383764456366544694128272860884677938022856683108367760681555284589705627037610152663436583691810108776056793894164713427763466639456665296547967974916495644595041336999049823986930281190242072669630470812230854270501554891115488969364352295494323928372680016334157053869154727879659532384575844464090528069570558563189060381001707973121997206911020544012379390227784901972884308611623679620609631443763349087185950984645520142414700119416899446820192624991704595559066300867116973206855603934302179779776526443432360040664841750222081920234367183671638504651973073832456985359980676404708520656231911147188847668751488374133269207320164374319450920995155433585820614942424583169389304459078483486333753056729984682551680610255550238413396706003266548935816455613975156208412404294250259290180390706327104103907057903890245035384120947901979040497591338515465170702988825967299327812268988152822281872923927913656676109460692321976897399410745985734146819182871144820821736236648706781543128884809840948337405471524871409714199652301344826047576962863383036399681551396226467918973783339672504342362713407578060700864274362200283743260216035663025721085613466116820644147517264949590658972310420943275440675976766943124194751762427682012314391850420620006004722864684992712424767758228296916958257814315202100656980587182011857735826713960986606394509299720362123804854289548517007818503485759285172475489778118610350737049826999398891136392817179689257774639497710458276850353037587535793738551422779704340316262681297188)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [143572607906006375960495949702813737026,18883581885634657918442856184715283048019222130124671569518726,355447867472861578548634578257572030925926791535312820615606591685,28883300220580402643788181124833673,18883091481073443161202157412077714249449074221082828949578132,357093372030182784590789547440129381430909527400946400478955200942,7706641407147791609246587839719276689484625695291456858085259091674422610900156134447210972367089258706657791]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2916969161843144499531785220642975247448854828795091840206894767672745551264691263349055348005473765995163517189967820759281566450223654158435467850281233502951604446076592192941424438933852425500064830327105524534216017736569557235203036950375058551481110591933338157824446980728579848316063677914884123905523831376341244174893393498229584367847538572326307838393592436892176282262685796627308491232917119424892708592270399594027332949203328625647426923994717729342144715305193127269012665387078810948631931058313459567988477969950466176627050298520552344351779294388072323589236557483393093165466938852147135661108160575962217222808275942566815373291141495268133729790777660588459027790230409163545017125197578984106206217274845291196215011853987425383765541420013265085678390529753421147773124216024866053181276562087068249930469051266019615298449210203274424522665144583528084240480748339741756560857410703999967659893550753771020599333827639656512130317064012771659574625181713104192202844253869225144143077512186691530180858124457336305576696388482243636238995965291652550571757214314048809205902950203802465143051954560734132305138771076495247992016905972541349755123136921472622192898602878751545100493663365065785979886950339010957788226417025700084569473503345624069222703316130049297645358914500727270557413605314046990328314372312781218860457367403361386957350904027673477869885810205622042750862420378350224429953424623590945369705264129976416382747639918168020424900209621829440127698717206411582413070850837072981617651331539287658548456164155980717664699164790425673238078674085771761791923674930139488847637625964240862892672813490368605575315774398363693842705448899638237487232199529462956428751042048068249735448840023650485168680402252426831904576127634123650029393150054099489666654339671792026515320583887220558788354083593739679950580516081180397682588609926838116395381584485305015331215775290644013797977036057151573834017424457246776474042123821605961523437620328689722868197612702162140929674924096823492652015758148978061835561839378686467687055330359598450945085220605167603581194654405148439392399395313637268890123543782844942910726115875178937129251743493955847150885609841938149253538923921115994192330622672861543415487758472561396922443310202681917611122305057568345847207513951347072954685035738001428800594493570813686903125465781882065471082618474803223299183562886693157532870235631190747310813890219416903559795378143822958871481977275790416759990802661272927979583067003558413485969662579608710121026758243525319146893535764306576535701343536745602310640424041092111571834826309533281930352543519313816634922271596439258093954411790313572662119633956716717027102229393509395535404338479576481610545425489070856201186493704132807946319134513464451698879811309)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2305064878060723042138935230966517852715951436405131076374,85080896432359708217188662077546980123,265995560090341356329394974,2305058889923050236114833642085818221326038913661263831852,261146278368855160199471919,170160981231625243708859417549986226996,18883042438222980099505000768491698902152545981109545598083893,18883042438223710939575648339929633763353208248922871448101686,18883042438222980099543113058606569323963149029381780875141944,18883042426249627668062636228740533211695482832812011906294585,22700304934048160692282663606592937938996685583426188545778490,35557648378552651207485767993260079550905632007746632250712891,35557795498124574332816170394574685980587259406702361876521788,18883091481073443161234825183916122234399642245281195533427517,18883091481073443161202154088358677772695446748098380980970302,37966216360496705982720997354556049995601987072671855711249218,35556250742619381516846945180771318468930171717667200805528387,37966952048151713180820693121912275232076731006252849310098247,35555809294108220569408050227873461677211393310558380984787784,37966216360496706027333378781200759986878060961116985726493513,4305953665045816138,3163444975114539226548711412048295527805461575502913495883,2972677039846908748,31879288692395890238286,2179028357733001139391969387343,28927161102461859160912,3289501857780220809187489174271220121628527282428621797755746454233937,27156814112127991046994,36012007788691680158547,2399688686389813669413013815439288265945577686945130907194669146465108,295006827147074182463677269,41964343430781685031658385763823894534227178698302954118451514790752969558,411052636774753270959334231,265981981647278481251656541,297431761831604795537122143,411049685295701477432812384,309521317301383885305701217,20321113927615809644710576182298121617476266743143644718747611612013814626,41964302971114826148822091762303862833046791601492228818492943378736636771,261149819783396355015107428,3387157494937410473052787663717,41964329950811364931056104771019712522625440106379269694123820819025126246,222464193916022786269406055,222465965307826231103480680,3525804364289945213765622588265,1257898213499540007081870254954,4313777428245508508959666066661287381782558952373243762237372073403243,4313802110210481916749942996229819840657133262546595814067313750205292,3763488853161210035821708501869,2535598632217677814875058529134,2535598628087192530390775522159,3723985993964836065257055871856,3367459261470054914375728948082,3451278010906652832102696599551701687010083550332107206818935305560947,271400188868986826937985324734713813540927652550066446011341616731270716482420,249912469606897050685616497825895080821,17525824365341722594201208133280633,30911660032861337989466492813599610,28558890605644399886687116328985467,28884458940920835214720812751184764,318447792873869867814945444747619916854816968279070450470667587447266075632509,113090691810923703699798426718382526426092663793980032846213451848145904493438,1897304054886839651991047436348540059257835383398098337455757889054135376123421567,17525953113526168670173080490632064,249923746626636680276862799100389778305,80427462354880965071798862055761142658,15879306736797751089067906475286580788673012611,68697178655777028787448356584016933888964033143684,10883967038906039251530185089471015302858564485,128621779008942860494481291656733814726587713348486,25110712009417939310055842410136344553317694271000161927979913,28271710039540381108650130046420901671845301363537964581343413185259135915,3289422874163997598108990901822824678504471793420262879867902204470222,41964302971115629617844222353790880159272805647673838502664848509012960208,355465947904388362449846341201858425914884763371981412441725756372,855424878404566,4090301396164705704361229640663,111947932632,873017064448985,278120000846167490505010360293823542933740036988804531948345254875,2359265224246802499234667824699018055037206352083831623391534678959070,3181561698145027546238475489514124921438694067065841053443691626259424,37780733498543997510626,285339111073832814094214116,261155133040171328833479654,1822363807399419796633300788200,144231542195280535723814552113768883178,2816197508659767076000925926684648433431067462167425147926372244373538108550046700,10385792185696870026214208710009838,941271192344216480781216143023328717500512126327414478067272120796579863046808560,23070556776820034306114125052081026672036099139639389213227368524714420989576939201521,1203382021391119100291639982768276772774903,691518244768239767417667387265196460368888,295005056259649692946293754,28558900509164714133658722028545019,2416686261895964027211686241277,309521317301386068491068414,26946116418575456061966404060076797848440957298625805457167406868205822975]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 13196511011343276232720411451362240275654727977497792119233044354697222637783134291503993182990683976388879603501110120100879363529044513765456459592571956663803410760082561041869740011509029742459746763823054218009610596273146759882731602258706235152841691940959331494278535704274903588259041598117177930970983484721868072304770391693041166157424934990165767853300363584346777970455159022842184355041886278796439457460295701248360085928700203751431420313679577735705425723625190992911563441211286293862178067935845349215033618451150686234868358200369665046663428707795109801647197482713699852972443036874252265372136831076433425249192155910757032666236327858634045752467141507292408120562511422046903137804177076515942862020329067440217214045681557169389574179452457100234030886650762479991200847996036702287591471682841459176733773011726284738433731402855782440588093690941608228325058777982031425361217853810744284484238907795929881617231090135414760545770038646462195951768119780961523574891531739786045706066715280289241310059155852270318571374014568938609830340512312050934668322981165661693794250889545438283307748010682799742114885266582244766249194771510795048681255218417077004869680951631833133992694342305695343028028124670749356055400664557231209009761733532824865138167283390347526339147283123472757963782837420036502155777285707063462219086619958062798947492057377617410705738845651387649342973692924609196409239368467764281620351961156282085417015216331457082315051684521480907963736743967126904726385845434087398111918061684992312522462788965984403860568764324411648064125114142783831073354229273619335113048995201875687027822985239399944746929177375695863556170641301443788495828300602822498416873321959689327848481247938665228547511611149909533388966445278744745837106970817593048331736608629199451897388679646381899228172961631686136199732966712383035067895047458037318611178000116015205613272227675862247886960663079172150762459147435590585392955153340427666700430488466226698583046906393264142043779244381566814974071066069175230593235968848601515140655059879168670236124864464963748640425560415536772963955471558197216022375986495964807992750614695397593665385372956411709372122307631885849314467599433346471410250512686559022550710563436662139704286374025719233322733265398164651079314825445461617632998153604037352784046807351392157689422359290075527898494345051237994108889120313460192105039670742631151542124369496580207936637635057118131465874287339067688243972914812978173662069947384378550653485348037264186954174401867054209886941963452294505244718427942792550527615781748280525742904378583331678690266231318277711096233935446570384920826356265589721033237325542121546432944775350069776555435077658670224321423303818500703184154672323233746182874802285300089484029831528880384218653825815700635479939185039059429629684430068870260425220495255162433750909144369848917695868783690635459410429785329953177136181701447908172602615411873808891442879983681676725002438360508483600074285668838383570834915354288451407750449978391628984055268804371351621862367651070178178592230965829008197260773838518492351868203332628541287396154748)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [295005647204031172940555266,294999743326995349807457284,14929042026139203806710990496228359,26946412971403160143515890747203483551105279893986190941525554182005875721,28271251710577226079869053017058722390496659157974429119187549954647417869,91884855868920124072420367,84416120086069619899548297712387515409,421298181325331178332068057788819392622438979257779267830548685842,295010370146974807775405081,28272465001972614711222183740498589346473745865618382149506347565895017500,406475182105239941024628008906714765524444264486410501087413036062,1617751494331845506797688789131710800179963806801001941019223641973794,2654280067161604426718857290788,119851921331930281814451443305620815506905298527271,2305124741167788115922464448169844466604612273078622381096,23070556775914083123166409197904538394914380479884800677314067180014427729455734744116,19437474705775432116740556872004912839469364469855197038435686993872708663,1630467517619634688046354480234103191808730576598437209734168094545905218039735382,261155132878085723250517079,3763491271455138766296455210072,573424965036679427832141957714426110667446614155449504630465926795388760758597777388819375059956146529401,4129916686052077215054167696517,1043026084543244597041085123379419700568362757405283522077285187910944382802260771290434659493,23123214749892438353622262155469994,309521022099574049157309612,309513936550057976763147441,84415389701440395862944135414152914101,25841837003085751979888325141561389855851943784505076034428650165578654907,220742916984809592151043840227684564780565613320835185135143601313950596228285,15542284997400281394503596772286511458577233511656192214334484590696103201253905032399,14246512171879365876249023826807188892587633664267249266838003957203363061,164170043321144034932062507691821131002,1685154654017509304020178481182406511109477642956259189463265772201419,13915605786486758923409280883629109945699411353624986280204938245004486110,26946116420217344273084179620812339576858740368067696744204014424399439357,426769706041932910147036670,28271251710577226079869053017014110005081843603568546051265651507688793599]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 167072719547872341307589276358640267120467322724434962855825961869171159195568643918330434718250002051634404516028269625300301259693145753319586185231943767005648212179204298221094156246271456469513465904512722235606976027265426414531189773454574475483162380726496746818366689443958556669049193962200793415619246108331631999206626078499008031542911233729166655350905580351278347869922559275438991066310037647775207224179304331391081295106867522950781474424739032976540065503470632369555833136570639088243074536974270258417417138855388964487298492239921704485809624234073222080705945333938668639340820764371406655248144103448480473457529734224253451979359156564966622983692155045089616791926244691522818724341744462005520480600382102530698890865900169736770998303950709529998378704859864827448842723107140429799806513595289229340404639515225229575577623065388254635609920210610823018794932695546728101349955861687387998785451341305565126183248678944177557153043616867525390563559093817081437833737118749836904727447320860772663445344874728083408653295104340803538697876460388771325898650944095357151607503838572250496492253961044433202308018744389803508796867515246058880139444139251326361758146788546620820397291861313049054439076849941092291859496769640875192318852713852077289330540419435501962344632750484676455772949010264545755682501143016983336418561382876418946066897026558179665925132155847508675592782476599973232184101977204641160599184473368656515475558839213095938603277050450631212667562935414964263934137487427039227573866154225876651247154260568471439963085217945173045564478658210434668681296208872332500763878526236690881532816877238931924893213516085168103752252527403457092609847997743547205254803031765356343685913769708080329702188952925139222990077759927863697848479233272095154973805500105278414982152967791061308979206031275349100445649488906537300152122514998801485382740229760024353830790245938998751900243361195835631502850492459408060460095611209266583820150085174736327862283273887334797265423361445206905255559587610475943171541727706201282506160532376780387160938982639884900695136325276991369464410654093281718651557266150989406012865463296354996975252395895325365622008208055032108836012122123606253287061860474376512612274370003905785876335627658152970228753052379981550465998273263310206532748643814776512492366362673921177128940026162570566830685218864222146694071717954517890161591855188378365787028042373341253796414726284994884727630867507717199494859286911036217069728563114814711125163494743786022273043294417776616349989494432698818620567884082495874972290330008754852849333288728957346822119933153212687842776369350913370311154448102307186546324454377755092230536062650202537736456434335535693182548688204470098774715490539129491260324358950898533021875768579265150360802291055592154858437199459507400600150976939696044212794073166485369500270955825400095598374758106031199703115099200158)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2305058889923050236111509923049342676624403558240979412628,227305209928726561501767439,19285561595985944029545684042919190326674383236493572057491230,1181540805411853228528793164795951495014223,13805123925049395597462803868204059805819908799928116460710055120558253911,421274277386235171575450496031309385180341198971285401213329368986,91515247101415831160425832467802432045836396876155575345688852808826947802658668047132587,2416681422650370122837415192512,166468798447972167172077566039576258968605860533413467155829348930633739692018,1904714752573811267933291682880994937022753583198681371059842960517694770399832063]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 56364796066654924933619123165347779351496923918959592563458013304292259275467789766108075536516133594655813588791657710418645550394804653849086212234527808082198253049571991334903549924677224377755328700989930237973675927144757651327323120724103450566937931209011108728972204688276964463920336292683754487894254740844898482911315420533090003632970388068803262124163542077952900497741546973493872616447161291156741906379068297454929528232418198230325787809704232673360404411827444475971997860204234646980317913101695543231430194483330453092165379252056010541984728120637518985965690189634933716317745564308149431118076771520834248384437513667660823041560608669707567998798900923850013757265496606273773637911631402357921522571513130987832612440783891697728071930042724365036345579347963422785858740311563881638903866447508384026159780356412080042906013276597475272654832174602047319176303424156579478809166589444546034299668824698664026771896058088085040514355997740004022045190434841170979318285243070873961825666304403541460938131443965250342981181190849584513767424160563445784288724763045760933649871225377150574371690021246151714157761881171630914262638336557621413987755666107415983281238922974616477307369627361947439248906054429931297235591206440355450133842951146359326913801600852492389789091544609891921541531558748103785650342373786120150198904625402200885924580416642707857280276108972811233744756938124273149923818709199766251179518338429259743555958403115265973483126647203598244185361187180125435800522513445572306373824464224892189953045304380646519678847878918890920557304953351765107069304406361082805135480646905070933896885884294451040583580531069248550319882096673299922106295593120382456723896674661135962845758931934868300150102939467905585539929044510993320631767875991673173171462101331430368716701718219423802059172625962080501546829000474812400661493003439071275813359335716129551836608193804552125962338655476565209398241493428452635899809505742346613449170229168475034958444256767003390900903905336493031503095588740148236443527306672849865309836371071411685273685147086761559205066185336532001232140511960083265914539526348109408635735072792383144351235900984006441930128837303107445167986047283406959504106492106752858059173429390082917941803261479884813556267070020943174232613091202341492742845937368648234605157720003760630243883099573165208850151901512797633570304170429840156443777970271547069627419357378941664083243737419093758083148737249652545200805414977201213447148593760765403430406219505743152487613236844074294722397770125291871988965020157344529322204934993410655045873966497917698969248376371228962500779720750675338312391542533385782402528059071486701493236764656849182800540997288864597962409364078018223336214660107652778960196203915318914643179745963813145326595920380)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [295005056475738919154771969,197479429970025798501757536732065976720162703370646869012161652915,25110712006424783778385296627655904760817369088956196085459184,207357881465456256600166731317807648951284275337423127581592545640,36012007784290412423562,20320372476419889170461306990735217164677821013359035893834536467900295668,32770829750869215087096675348468440065321285491108570004988796161935210196765476427715475360371151872508999920127]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 20157570589412629549856056396067632151304569019471781908068395074315065965463875502264357318893868946563896945513437603601245649447288933167425655778162813066746350818100423554978129400767168130347187057518599032598422076278788537398410232155675501301822303560754192132977335814656564614067113301879975025141599244868831948094783665879482041285496154790526783373363537311589614570349072389362443609494064843860303853386732020863479746918104896681828483127858435809322204788029837367191826982718099082891013563250144655724717497272865179591788498566366146570614247479970413136930923399664110833677030938113137601375039367299424074383718719608339693743817665291700336792612160032865768040595645296786287589151229290024789236004938755142790594562328728154750833654268717048114949849383934205708309426632706591473803227582569338270989109425445088895494501303888483788239535203271917984247398331983598950003877591047162943995937026266743212603682586185157605390509684593915650929351323556081355216080019903905851457897795680239870997702186762740617168095210352863434207774930864308302433039938988088158023739993197799258327078495667788350988143493188176860366456337922886439966586203614580376836672299712512125625931064446169730967411267367210098435676050285841339944940765302178188362281788049796338192417377563331125502669925743918487117134585068153820181855149001436356799003342840459501393344781178171502048967146605827757523158928789995561829935346780747957850850062988856665553202259108958774106330997134030315085785382641216075878063232716468842138837666601503319380651403661307142517262492545261976333267370687794649755108589578172161248150726724646923934482651688140154058359606469334300571739230626653124089647153954125953033816380506536822175796092583545138555732435937920327156688856731664499229330645331958793855505262524373367327723987713199408635335271584619549258110684676750882594568740122362889271943258258467408699002699239693542296958632896323460200660243766188235109238439122296065757638084575613117080035983385004993077562098600366895166579337052574318390400338243123696274720298970610981546067775156379849342700252425366872003865770211518859577423744428274445294056369083556197177407872644130617917300080316924746455085160285681447297014795010418232065137051831192242070161497861629967204216136034813833196080377406855104294908924442614323288712379430329128770342308124306969695499557167646363829773922593474080121360184079290003653972842038301424182862903333007673282207576936526320895150440084304589863002197883469264833053702931489339698020373387797551913483800573222125773646189939789219854489754702936393607213978592003621400864397513965902450183720264328824832904477494059488876973271731576175991441500609470736071892585746037514937623185916244106857)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2305064878060723042138934825239096407947311100058033875581,2436534405707068896059181263487,3179184777706134166669339159168,948671028448651683645042906521419824785567140132293728103917493899814952415423107,2416724952244666249195367852680,2139382852078620761445294959243,2967192746375384639625035175364152063699334061336790461068,22728766788543378647694,85080734133484514815473901388221541009,1808323262172573096553543992542280244017762068064452667516109502063766679830293157,2354194530029029096281696364504028390251838412463349591009,2305058891384641125427856133395100393872991834444354710502,1904769032765925304130715601210369731835838634686407985084238936968300337517718518,948683696300434828262935048143908881260960894909424320338599926175215910257847292,355454296598304290413419490638701431300303796161241785353338252286,20852624746339173141722946752015359]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 34306782127353304106175888095903976518419047602896077205478394721009433150896511530136714199626062854408484597283194882141918522963139652790834382744870295410063033834076653147588325010152254689102768636291785337624306630992023914856036612697341709069590183569337392571611835235478009394859356609154406712636264991100220731564454078968419045389047956373199419987798168075465963258638481142058106258699785277235339926690062149030377231898919505210277410136662288113724005711141948883484949508996777949885825204001302979453929890630738802538566132322142705624962997898114655794406153852215289856322712069239351733727554986666768570738250958558016868143210749661706451831912542353138651388203703967914882679738734510983798043782355307621449502739573276153562159871059604336567328337985867129814803431950466856851266986369685654034384122329782476603216828323009469460589439635709159669760911462114219244140329662984143465755424945874017611394021306797046993151187515790723868931783673499617328250194318868470888308647111763218650018961042382441502009734473421885589509855945769495380048062459284025518549844419089516425489381097188380794623688779514274279306686136286391870114630526084855987728987205625554305159557176252056938628907541019353115325142563204753039437463781170700502127790225253425329502562507508862043642463138402745252862128619350049862856755153501562861084475329633421332437485277907959323655509650011710876822541758762403752954478881029890770776347510084840546921868056017095563508349371499070310522287034081674194878088190514856745405623214165840799785394300008920287154846423697688744314833445483191241478739242371582532904967921910947790635831115643932483624705087899924682157190671010033022746182715098292669329862226029327413821051067714954825537005844086467849227717384350706088658027652004817211607266360802355983861183481972899765447884780379591757512641119335468305085120696565439752610600543382844924659815997132745585571423305113590818505689621992461049296196464429414354405295136864096431729348543907368314454657722318984658926465389907976257107781783088587293070609253872690650310232814328932210396365614574140842719687524404357944859123651004566770987298049723081386428494208972475206906210890972862105640408732781180608355254351991242131724123904405227685894950181004797719398148159552331114253337819790208469625642639184930475890753144229093765525408992132183177335819597822888566053237536157187478397262781664000782559221325559304350800068336077600979626203982485857349867957912090593022315692557781125476528437611406493266164044573885584544818919779457449376584925318685088530583675674915688461001080222697029691190740016149653303107966371727035357465244876976006391266722878401928433506922090906256790224160007591382270721551636998373569543333975375993107996962033788957930174092608634717689508827026724)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [162180744597126237475716571027415821315,114901268596706111367229611575579489645397692274958652912759590217017165245450,128620351630573748646313157450943194881917008505867,9714441358699169864200038227591756247684371142791663442414791352384509094704705596437,70273640728004568510176965415271860547925068563933941914640373327442358285525568786050453806382214169,15903231575286415233894889966693404,17670169328485724455631423618396972878044245140863595911614437489431964708,1698979520724253105120092396047634826885625309254593617752548146677333860149353022450441546857,12981970327939978393006643297938715,1822441187802396988364280458595,15603008221669757804442848994774969293629784954028381605170387729892409790900608331118,210643466992553805877644357397300929306876665819542317853168528887,421298184022909505033098554709901434820329505559142884042044009983]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 9599384390213488906543125911319086151965248351754828956084478931291116407090917514736365062272252965699417028381649643753605040416103094461696975468038154668951682501753568971328497069425729872935096589933416159658106587578977525175377655549770003004402346471147949919377251892652695920075732140296853597987993960233997667185710955949064510457939905072764834203289024986011530194017771944700922361572278046246261806794492639749281600016533796936913857269455424553798558759303443834117186226849746398421931889265116134105522603830432077952302498368354829778395680525161440311968489232926674747019568744737989832590725747725332644817162545177042322575197892480472164501012968561291288270598746942897169966369669052766383956132443246162994296275971105517129932551111544004434458471147140050405132757418799872225816652032606215693207254845438294250883758843811159286644688852747788030508783656882029303475748887814627290058417920861608857517760070338442862712361038915482378204764519563781888452548755156832201042306399691386417577612685730288137450308470550280539098657422775624625219551073291897693689133982787204241299738064609640158106975993586602615148384648170970594340670457743753100779556483449204197457908064812661565281869972172380033481737561311805588846780291534809228421374157456846565010529559681964106482900969771232883034392635433307471503231575761771152760402616706589601581220812423344155154457572369362779398614619599349714740803193280815487690537975895888329390347685724470873635971682055520844339126834380762709676677783382442196574921344227662611876040933492187548595896209133200890411419307252682032507193375617733376400613517485705969995091376878216694287012693012656483402760277996299413938762478500254357881939910230596130347107658227235124977685170449954445666908570438695140159877714147273267341125959476319524288517060402475662083127324997883233761619213688210850352696690164161893790912963583718757384236042549521019559821180884624441208332172423769804259225886084810382927256421771147739528600580535772735304401678947476629788682740252749151708204420970828123500123359431867403603461396974803210658679711286167039996446712974414262183268482210513080968002802360841160615135373732663502885048114964775509014704359752855298644694134414184600168986486701483044805559543469142850480340131640207616849778266393037673858014136485060388995683552857934641990643374824756635077185584900998607015585538969416811162517342975027381652677876398898895800089628901593392843117419024120150786346193129417489717501821795932837154171072846101080642106882249984252114058399810619256058833600408654644053576487849796653260968599827411104994544373281000214733855200912068078726410671809009746091538182873619845428052433452281793236616707772960103995033009377396091546080369887195958642150709913354477067916205504116443237)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [281379259023809843275330801153484065881168199660236612,281379259023809843275330801153483918271186812964859717,281379989997646855729850442534069385699715956309389126,362206145797776445266727926680194343677257821699862343,287377261966434215854699263245120653070874075499491144,281379259202226699881330094408581591012909405331156809,295005056259504555800555345,3065272469394658959559664225312497808383663813517159591841,3114405117806696951386133811682258067247452175498171543519,295009778229807013785563108,509318679915002926430876043104777457613827327507721187666471198161385540728395668446075056127]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 65658164836653337073789355408898926795437938819626268606619000672833211832760261348161677681605109744982375295566248034734333058422456897409362889294090848209527234226492531810945661958179334398314253652632014141239860783233667587194558603747955559940518783273367409129830106150549707879121243307182921353185691577720837982394307084869194087303100440770867014286786342745908332774896079695259912416559870851368412123045320858775942124797419104292137022906701386094021372088695814893326369277573200773195426669591698671400812400314889203979474003651617967193691337604203589612245984521834960559835405997015680054316733636503742443805842557827741801505270272673966066858375729838507224210192388274669970906591528609736226938912103007776673885096649333512000171050176926772713251434992149904640684759983118286098867963669474598465213281676538399657989500964745859356061975267340659377808333928630075555527294430058827380524142736329196957913599187553151004942791161182373543864860944944947814800169800623020868182893054899854991739719934554032184046927374277797785264857994834515940225491478724955154729702887789028978786051446128878304397225602065769702766656448511750604239442209630893712211273591553896048547401188673719581260544987601759653975139912744023232544316537278568036314008155996364506738510271432601129377041451035820964913430040574666294984165167265790095500153087296092962134090919307747370091401252545396211081739434179732661636813251208420879130951759714045170747667252184694068347656283321012857827098847049055471605815074499799798193351414897557356520634003412341121638747115184871899612333452845495331832522672529160111292914801991917366312538325210612675343317630672908248838349430092696266457530816152810125049553176261764984249046233739920564210150444444883706024041688594098503911028955640486275500484276167581639765685853485073981990800956823506769302362385479968698874277539284747755161326268202539254500110812835387876737395016879936820685286162184294988329194909411508767972885327582877084675078513380159498932574901936477204460454184139479888910075067031384535502829112597764887492833681542961639408256891014667092009079491709447857342613812709715587700917991546436223022960248823427483456977755651291331192881009249321500428311343894221902261054161155837467467721967421848449640222075803377864494717208921807333856603583195899263109571362836066138336365377000382615585096127904771590239339849089323136670072709291400371945099669531067092463904031618373557306229932629370760902362009760375583006319084147408293353466992563271267350092251803311313825278709421381356140968424169325577666541176536394764433557257990049924755252093879513680189595196413356918995509821702175458363317753876277511056151870164777021702276121455030774745229163148715428255828897782253728374819247423167125889708568465414087144)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [34348054080054912509195654437681142360490090066040]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 121 s48 28672 (Replay.Compact.unpack 121 28672 20748946389057785547303894263722014534826533244652562658039280470496342434413744933308726276043719669451344091844641730723463892714268631582638452696198952284572696005238137524144734798169132485728779797342094383571658627349191959493175573585054295839647837781654552803998362044245267585281328486425695574159955248084695282768624061233524085858049900358270577046334352967854163660670039754267838543459818506590797181970971020939687111677479535228618211108392215364654087047779399483101273016127571347076739867567553130248019812691498173701722053743913732042607237194779740268302915002522324536236325990378887411952614458360664348249517785431456382531724546607825464)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19807040633357985876745125904 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28792
  rw [show get s49 28792 = 19807040633357985876745125904 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have bit2 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 11 = false := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (19807040633357985876745125904 : Nat).testBit i → i=4 ∨ i=18 ∨ i=22 ∨ i=27 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=55 ∨ i=57 ∨ i=62 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19807040633357985876745125904 : Nat) < 2^k := lt_of_lt_of_le (show (19807040633357985876745125904 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19807040633357985876745125904 : Nat).testBit i.val → i.val=4 ∨ i.val=18 ∨ i.val=22 ∨ i.val=27 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=55 ∨ i.val=57 ∨ i.val=62 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
