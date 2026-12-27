import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,340889143185424,393665701318673,464034445496338,46981746707,49129230356,62014132245,49129426966,62014328855,62014591000,107763146592282,125355332636699,90169885888540,230908448903197,107763145674782,230912744001567,230908447985696,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,138553229807668,406868431835189,420063108370486,406868430917687,543208410681400,402469310664761,420062570451002,55572860988,58794086461,63089053758,58794151999,63089119296,63089512513,178141555494979,204530908565572,169343313154117,239714204815430,459650896138311,486040249208904,521224621297737,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,459651433074768,490438295785553,525622667874386,459651431239763,490437758652500,525622130741333,455251237245014,525626425970775,525622128906328,490441517404249,552014168559706,486042931925083,490440978436188,230925093015645,226525972762718,512434434576479,525629111111776,543221297156193,512434433658978,525628574109795,235322064867428,525630184984677,521231599505510,525629647851623,525629646016616,31947657321,33021399146,31409672299,31408623724,33021464685,31947067502,31946543215,31945494640,33020809329,33020285042,33019236467,26577834100,26576785525,22281818230,3664450022650534889795930886263,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67384742017,67384217730,67383169155,60941766788,60940718213,56645750918,302267762492004626020765831,274910391472264,266113224183945,266113223659658,266113222611083,274909317206156,274909316681869,274909315633294,257312835670159,257312834621584,257308539654289,556419732115602,547622564827283,547622564302996,547622563254421,556418657849494,556418657325207,556418656276632,538822176313497,538822175264922,538817880297627,279308438048924,266113760596125,279307900129438,560817778692255,547623101763744,547623101239457,547623100190882,560817241297059,560817240772772,560817239724197,279309511921830,274910928015527,274910927491240,274910926442665,279308972953770,560818852565163,556420268658860,556420268134573,560818315169966,560818314645679,560818313597104,3723878398533908750322635641010,295011697808224143180173499,398064284766401,19797929666750622442888318721102021,25962752079892577304330685226324167,305892473645230301950415050,468440545136848,3723985993964926170235758448850,2416735833167861125340178550996,25962752079897299832967334202347733,454574999821002989960433879,468433028944093,3723878398533656513549465063647,130083280804198016664320581103066182614669075943663,3763492480381300689685440237808,16950504684325989337030410764894259761806741747,111413072117,102286266614,3773396000105323967916475683063,36750057930947762262267,113023029500,102285611261,113558720767,99063206144,111950074113,102285480194,111412809989,696981374102783361978077160749058582122759,101212262665,3733781917667420008022474756362,236619865813851644096680911161841193230,32470161148251430588688,295005647095979992025796881,1938453072505124126963317885607733932200211,250568889313218673551303019961871634711,297431763849446150641553688,3723878398533872666546276143385,3723878398533872686337485443354,30506576413988409151515739703447837,2416739461273719718727813075230,101210689823,3733781910583005487027845075232,3723878398533872666546276143393,112486027554,101211738403,3733781915305948501027127824676,3477198968457204005,110875087142,3763492480381300689674971222311,32470107067667943395625,30506011840789485334709264214954283,249913119525528898899851203316619186478,30506893262560675186628516106244401,111412285747,3773395996563080669823899799860,696982703574168056091517517974264265314615,3458977827935523128,4110115687248704104596461588793,4179440331810156906986159477050,309521907741522755330183483,3763492480381354750475570647356,2466237714718169757560147808573,2468265072334999871,3098725050708693312,114097164609,2416686261009979831326678323524,295012731510465797989470533,20528215269236653302680787537269065,4107722697297137995,25962752096817538851023880478265676,295005647204097169408266573,30506893365324092436534248543588692,567352831906136,39195906396,24795162540335207420253,29517817253581004345694,29517817271173190390111,324003336069786156507730272,30107896891158669955425,30108185147923100733794,3711348761659150692,336089347386791491111817573,26861305980577678692710,31584104822205959606631,31584104822205691007336,32173968282603196322153,32174472690159777059178,26566410312165588341099,33649960036470056161644,33650104151658132017517,4143711926126645615,3351060798986621297,4215751927441756531,4215778315720823157,4215778316257694071,129756600832376,402469848453497,411265941475706,398071264022907,402469310534012,27452034198080779260285,391706724319651455163306366,31289353326164871090559,33650536567599693697408,33650680691583862575489,48110946184425621393795,3855534333513404805,4143764709665116551,4143782301851160969,4143782303461773707,48701314078768254816653,4215848693592887695,191337842971024,472847183614353,481643276636562,468448598135187,481643813507476,481642737668501,32174977212080062009750,52243088967314674127256,508035851194777,516831944216986,516832481087899,4215875087778288029,20771713134087215073809799312282016,2047375332365407694500056957029581749096866,4486062474086584739,2436561010782828160068721873321,109264081322,38223563444901229498796,128159419940173977735008685,2069153403604909313644324564816465576989103,295012731618618168333963696,899405343494581,19797870205724148533510801257304506,101211410875,111411237308,102284431805,609134273761728,19798018802064361204413032713818563,37635699906033354150341,20203696715578226576055978371224008,138856394134090651218749632961140965422449468805581,2466271571725911845520245133774,3773381483992414502928971338194,3050424501049752422387882791379,2466271564641623431916009689556,3763492480381030438512956445143,459410703171527897864081881,3763492480381300654490598871514,1181545458683631829659652092835108796928480,2416744296976998177242364416481,547623098323426,218002235469401622465695805461166821859,4060598090105047969224826229220,275160580959274943604685319674409390566,251482546378110312668205543,113023685096,2416686261453242209024809800169,36750256177291491480042,309522645467146318597034479,102821302768,696982703330798930958641585321491863441907,9087618921352024811394728581337591,696982703574227489305465317472948042207739,3723878398533872666537954480636,4630230433353634301,295010370129103360006689279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9512274086673788654678787816972074872877774201449679414568543775398962598506156174469964778781956050651387685418588420203434348132118173290825054051942566153483376335531867915668986558946129789290126551868696713759006996520237549583717193581090433925008044911640908369360302248126382120278757426748300229025727913729262517818644839915313927743036821845553463840744676148623483253829918102625299860975167630302824734711434869023347712546922595020471805067094392021473670916581785347383175698573312188277848575971772380861554038976919974444786673051316000881493239178304668506707954966294731588297289878917747879083929611086910584987853682027788959609586029048002774881359995433351480147960359801036511450682248142491376966418443217598942995138796882589823073946571735294288221375907357812084441768242509418353263839518072566821327057449288743304535742387495292859724339966923148782376037655965817118652283862431940172736252823013116154872198004523035844273376996724583906010362262194771871067229409355937988853453565328887627533433981150744352369279163245126242092088339767652518364181509422071515210705288692241986062837116246488763383498230983447074356608485536691040950636727973972593103104433263847136127780709805970460737281773013663776792642893781593677738733410950713936345731596864172199598072308723473877120252627976028219898381805506068773540405876676502663349988871092630866703338294295175218054887037198590472940149114958734413483518332127606331288143198379108196737749368651028800308787321307861585046551513608879040629247488383997103189296471691547507922058521066355014155331245086479780041974272829963589005214037051686374042918478064649146980612375726927678971559556081523503008357772368384134926452506103249673474691228751620429939842344919893035836959182396208032031234295343227767995991191861770534379698289192456826923636307118196693172093359212924916720766396405719869793816316879870254897866175359532417863211696294180344076772163219688656017538273845195661889407980054244591625785374003328462541382059285416269697732329713536939739543842093669061281579270806531346256210302911101781811490490150234055305430240837976458765508390595217194263097499850611554076906163131081363118418221083409198219721387288008490235632345736502895055041104019705129765844323121264759980152490261372376593385982410113298241480455042317639802106293045031129348874850500464071721277950196765847340813602245147777181745777242161624309970191644654840428734483104471818088342213471146062569481725273807308809368131590615884274146480273417407825483494899295711395638151561661672740522168712667456835927626039314010392097230291753480566061862294363730379485262583107300017567385398187263989430406369463610569752386343931410248035080812145836987408986253085691590245349072662461857306090253512637269629564318920620104105185852554213416745810329641613269921580971557218870254919827048399815585104467147474337105904222700912228107321154963888925986942915538208936446421065885150764428217784618924553482569988575961588620913572589793555632106583378786880885761125822265033702164728847718348891192717615466465232112505460901274680614891451127016328285796758640777717300564877619508502337533209753987952904783407435074839285208567270882675503107395935253515559969746948490623372354883525357654553458288094355527826704231338746510873343987112566044065735172862715194668511787795527540691126270322402241372649040670345542411184702365884111027541278235598022265432692124460124333160692509940099485082575571020770375050229072491216785933257531765013765386366064259754958778653463243278910436043172289166226995229729752161518648090665669900208119809559508679895660957767132921420964255830107033052732437320035994967961044549397161578817689327343991415781130897598731203914087055449498711754048217773447092007970080751375012614341124354012155233571976087752329895747673940798025809616785748437184970395484692548273833669831640991400120403817397385339345996760818150438192496220478452184927431111498123244268334184615217901491706569463160299115770279244319106741788114998608616634813221973905042690163855620254047428146590228944723891207938070930259970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3733781915305984529824146788864,309521907705489559727772162,110874169860,2386957563523451315283724341765,2535609509748563508814213517830,890609250472456,115168023049,309517775202462680950510092,2535609512109710710468713058830,37783526058004213338640,28558900489821458225909292165796369,114095854098,3733781919438559667069225144853,3773381491076774974126438879767,101211869720,3535711512562530955135843832345,261155133526665655663464986,95841587740,2535592583753909079911220318749,113021456926,102284038687,3783299521305122734864689205792,111949287969,2047375332365407694500056957029581750145570,275167477691614204853775309866681635370,3486301506421700763510507573803,30992789678531565876407676505526828,3621230587740164653,301051014243997462827766318,27585552831790244359244673040814645,3621230590160048694,28640030164507824100883262134850113,36750112053307322602051,295011697808224134318658116,308312834257920928134238790,30506001942105612290022095569293895,3763488853161065929439659823690,301051014243997454774669899,110876398156,82955899469,113022505551,3909566521305731667,3441099793833661012,3909566521306518101,94768894550,309522350517476503427224151,3333000191993844313,4558164037853516378,20528274693979708235415442967007837,86177911390,115169989215,91546620512,111948763745,101211345506,2900667845796958819,111946928740,111947715181,116243075694,4288379048182891887775764714095,680641835962463888170527536750125757370993,413470488450011326327755380,538817878430325,2139414284149948771611616121465,309522645665377284733538938,538809288495739,152736556182827011896477696010168569419336030360188,114634429053,3367343204000553657863777161855,101210296960,2139419128709628192471013134980,30506001937269466253670415752499845,393664624464519,372358007887384040822149770,411048357058066173695496844,3477168178373071501,3477168178370843278,4630195248981480079,94767059601,115170382483,3723869932510838033847187837589,116241896086,4053699299419361943,3733781915305984538622387294872,309521760131528172884660889,2386991418316611182935186608795,4120019207563023184390914052764,30505942512520507894589773817057950,547622561387167,305894982708713084797325987,30505942512520507606339600282030756,388074043542374220093330091,2525703575124884535462131929772,36601799413621196591790,295009779743183624014009007,102285087408,3377255188124370147898277368497,85080734143383198393100473984323556021,309521021829358072054551224,116241765049,308309292032646041167401659,20771713123204816301605542233117373,85075865770813903167380887598541705920,4110115690790947402684741456578,111409926851,305885979526554850129711812,24989127021736596126433122361938630,2535602258555117275268959965895,3763492480381246631094869955272,3763488851832684163550658040521,3723874771756413820453822173901,2535602259293131199588933604046,301054408372735064688071376,80427462354874916752865515037598028502,116242682583,301054408678979835053249241,113020539610,19797543371422103634332423969346283,20528274693979708235415436524557037,301058836167914263832040174,229719520333741153487622895,308313424553731295431004913,2228553230422868340097043960573,115168154366,3763492480381408725489834431233,2535602259293131225977212670722,2466273990020489103136084235011,3733733552221550857218802979588,696978715159736631650144885105955707687685,295010370147111160102130438,35569466286038946714377,3050430546416612128104173409035,4323598591941186316,18256347678913287934654244387066639,1125508632103991030462686182256869025419969172814435092,37783417958417406104342,4159633288820155353187686028055,2505862676308218940559023149850,2466248598445738116050577986332,4125695326173926175,3367302095947641991225313727264,15659842680596105442085650321675048,18256308055159443653868521228505899,3723878398533872664338930373420,3260977809439724333,658865094681134689894542967947734140195632,455778612383807453159625521,309521760131561166825886515,1911591006289756746950906516276,2505891698054629703074910245689,16949922185389086792063238585050590917808755525,25962752096817538833002884093711174,558584391504711,3763492480381354750471275680584,305894982168248144163705673,696981374102783336584288512231770889917259,76513317708,538817876071245,4630261234711532366,3050435380791725033106872865615,3050432971794649077610860647248,118977832947393811047577944239087686487,85080409288097755299539031581388313433,551988664079195,3387186512698874105117072888668,305886717450398385488663390,170161874024146978508079233787874284391,34399838300349620723728113476440939,4630248025539613548,3367340786149004507199608329069,2047364698541441415170712255066095569474414,205376111140952779020607747143664014196,2466237714718043650172706362230,35274390528624593081207,85080409565408419409273415886410093432,3723878398533872664343494792057,3723869935315049426208776000379,3773395996563116707419159270268,696981374102783342633197795423546388779901,298640689741153570307314559,272040188053505202720510852,261158970233148043407823749,464033369691014,3405119387944752007,32470161110855148245896,3367343204000643734258934485898,3367308140872104142332653867916,2466237714718043645774659851149,3525793482629348993020049101710,305894982708768070848746383,3763492480380868238557358756753,301058098532389076026004371,459410703171492704633394068,3773395991840173693419876520853,2228553227175755047148752343959,2505885651211994240328923124637,261159413819881673613480863,213350911158652800849216742856032129960,631625224633317973171051116414000811086762,4630248007016649643,3377240671420984715371491234733,4485992089236018094,301058098586432271553434544,29517763210385475900337,36749247195020614603700,4179382293777139200836807955381,4120019211105230444888230466510,4630230441943569359,3763492480381300654496773182416,2525669720921750189614031705041,250569863037253999955964889059223016402,268414002115584923433702355,94768239572,696962762638974782829834699979537490383830,3783299521305050677263940293591,168167706273830821572112055185643934686,508976661703661302822212576,80757600544266084901756893431337685036722810917864,696982703330798930958641621352485758178281,85080734143377154207030551772196115436,277818063068330149456789276096889230319,3733767402735228284338795320305,3377240671421092814961251062773,276875892503018377040204791,2069121502376488532259658396730630276256760,189425375231147869802389764286326641662,3477132996147942399]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2495711064458685674269497140572222342839197076423285968167218939531850752923259793714949465700514956468419370148664858042788699490170094567320459320491409097578654605131655005967071536708352178866850624571048027783339254327485113116348401010691461578598146069144601971198237289270355613195693522031413732108689995290787846602310277577634880498629946290342524026359411780797742310019125558891100825808355910415995976220673124268747951546326707259808653342555120515297010884497755622403510793746654722689902363996200675746819967323334851341728989260206564732998150834696087068073549031365143099739377122249891770032857818356866392850034120722934553938474570339697743564339155897022853858301250125978526377674606007729853110918890961836180167628233625434135954107460257084775351269690583362120518531751915676277701757310495080175913353005689053202420672470615392232811161783748382047918464018879058218967320318091543804341809483735770404492090744983608171064151928705980363662933528085045208959649928384946664679081242055257320562738922844150456099436801803162484208241170008608034150229460735660684841720820054028699470429690164637886146664085477527938697915506096385084329399409415455825173227043068507293679438540221556839352942298660530007578739542927346220892663329984915841305683338656654147789310112139770599982416228641129208652778891374189140012990074738805470193665414475699323177924578695965661407893836103305548417068452387360255667436031836096291296710497146694692634974286088892600760271513226228039979081294092916284368577760297849728466083114358680043440709697425204976093174602773924256204197919220179613001112827668992425637460356156973044126309575967676235134826586925638239389489418548441752028692929127249676703017739772387983849716311295496263638304609858467848149637391575107822291889948910326071995511021405568830401901382957863055481661436292442347838886976161726611687281504071574581923677607723797489067383484000742986631354450194182772425380716499287024033358728274913671807145918382222860824551012177515147691978560069217347638924760006557698200358733730260732767330033741983776681580662729728914986057470920394940820620864803270402130938623310577346069058608597703961320396660918976492401839815925903979227481256248515946876781343656768545715065155664208338826608783988057859566127013218148769624370523230312777462888145553739817192134097054637497409289699627032010743731454835871204579424494567618418122450794643435397267385917853397644649086912168175360909121118717266772972955710378374060880366123324233845822699039196170153046947740695532692959107350849594198930417580592514242406469403786211969090442334131321879052069179854545046313856038765268857267692948948409928148598386508726251056270004970175082028734742864723856614455035788495507148941576595722661328124622122618723355777224252552012700314427720570519686905341067684402876027212883380079082731001980441150051600385053504582305979895591654131103205042530438340354297054472941756160334868346735567645510580160017081659067171660373892643796443898555057169535632860098517867833572463526461379904157978407357121541045491698698121281197488934866421973087949754833527608293705184390250363632512599480171120768279477876924272617899474868391400885633814392851971386351078954481293455526880691893136010727142813010663918753807377785575027179669606933450715962320165672981408196044012114519359749180620254540591402549806462381107978375353048812762561252418558350461893233693567531547749976756515042996031824503701444928751329820466467875506895305312561450855495056462307240103627534318316663643307978360405473077942707583063666422668538502042887632402381279350669342826018945780454204078440191974)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2900654636356604928,23762162853617411593218,105505985539,3723878398533908695342758237188,308313424697861878548534277,309522645521213707139388423,2535607095586705494855033197595,2525689062996543793000385188984,309521317409670403855225977,275160580959274943605189786606227821692,277154422952952317414545497196648338557,696981374102832885625458265680313627579518,85080734133502650473727616095751115904,27666474501114692461457323891496072,308310029451983044836529291,83086567383553278262497110602514601104,9817686608908242480069699531576469,20528274693987530789730627412202649,295011108088938316237149339,20528235079903912113953252200715423,309518217924320462598313121,170161711527160271948743985524848071844,3909592909584798885,37340479921228655137960,4125765703511381161,85080409446555291025315261403993478315,3050430545678742395942117086382,2525689064472805861817576264882,30506011840789780536692823466742963,32470161148255189767349,3783433712218764044866279118006,37783490024808610927800,4594166460012500153,272041219575793519569081531,25963078914196836047053282165560509,2535607091159018465829089350849,4486128434318415043,3763492480381300687475947508933,30830500685096632955806379701867719,295011108088938300935804109,4594096082678387918,16771407327461332594134554514840299200068687058,16771407327461332594122464813922295139292386518,33798488866542829999331,83681005232346111800123117391014577413055357555962,3723878398533872664338930373883,10385831803406527768505412305589505,1125510093828619434598272782495048907614670982602462505,2387020436816935488611519829291,5885456414713423216697465503668065537616142544430636635448,5885456414713423216696800889670153736570924485298722084170,257530865419563517665383767,291385068013400438760281432,199393368086580535796344335724540630363,2047223800130499298846135365848633000629597,18256278336130116406695217073165672,10304702164991478401066422056654187,204710522983212065327464229747009885548,8519565311665265257324064585170917663999628665,11374420037250576941008572374976487254672643452,8519565311665265277163746210812503277039359361,3367337155829698741366789117314,37635573774458804376964,162184477164676966329528653120705009030,4594096082678388103,1393966072005891313583303992896390014178701,251480184870609704674923918,37635663831053085709711,20771713134087215055784415351215506,4594166460012500371,11374757671803687619100892523074828361549125116,2900667843649476093,4107661106390144511]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 119900431798121820001047187868845205382076317124509877455987514406042665791294004568016543947003033439299079167702871277979864834716350143863338454583642627786984418182952084065174895843687277713300442317559775523634691723722600958543581262894779775058616918901857763855706376177474410848873057471286858673399279907463798497397034862950003593727170011424077319627455792949645158117683362404135979115725138288544305599737728974817144672132229664062982363607869585725463048574361035617598207103012895497031290593849558618670792152139311232277374745274272512741881792735462577223996924800754532741359704032785433827084082837000151390987657480944257959013429844194131214460354488265214277182908098246550886976111124945503457733399112196017394811594339304800284466523582163744659643919702520283167302940860874393232503612169974930510753557847703800552480260633637566117083612715258243485259911433810610615646671065937075508157511214245728097646063076533670771576954946966194405929121785491931390081033863922474179062594641651455119957044612685478237240447252105736913408028020842258195481972748189636631202309729498328715346646349265676365296956640026038993113738176419429719378529879554482929246261549615183147956870112711519720869079197966746067729663211079100334759550206192516840334048672187213723554040724063855278287920195446705348623113701940024273065307934436812198665474019471992901794055762968134649005910011554608486838606091155434742798627912346427360373877948088829334669111336368637362082141432376838755907482935080668412370515148553960576066892249265661828190953304451130947190017014754170493301714783664921684280140770086014504031228490507143793179248271182892539248734155549984930819720673940314003324684920662634060642488944012071110876276936146543905098170232832289236244083159425753535864877423545673553913392930219144408354085337135514151064496000300532554548433386301333672083761328128092540980628171397486855088258603448970856937173227477099507508271201681299283228191620853978339627272588685720439139338145121940595819790259664607436824030671215723144279435543212095759356275245950179650569899770306464333492041474095573826126756100671379845623240295572145018643153256831694243392950508605347040882324373846984134113140636688300549270032766026505395770753484385227854677017424603697113691747438707046016991918964303058924345899488791339298981187518345312825227955783732936411657873676980491813821065890304923011305356183465228479893309478195634895733199957830209912237410224118709407500823978334880573176616285407321946591533218393346523727603603904506189943838076154067254238034481162190621201951153459392890145679751056435962476249085018053902169601598948781857573942070351794454234980452803311187951896179105199117397101328418408966739655020836466125506433080530846899465484046862157798097942058357333303916362352027034637616736567334903677485772645859020336160064999802998545979350342775281673539248921591624721185364215713604679057399919838869100959229)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37340551996411657491969,3050424500902124420003460683341,35274444571820121527902,58490900147502390790198005455852803681,170161143768255052534732516515558233801,3367345621852282965716307154634,170161873984538946456008863840242538188,3723869934872273547238477403854,93182014847413144921163486931193732866695278466788,3477198972749027045,102822352615,696982703330798934589699265315005591983849,128159419940173977735010026,6964321263761788196238049042341986795364201991818562377455,3367308141019678125708655859440,114096772856,5174360963117194696409208404110017364249679610,416360263961302281967763666587151699928611707851506933352888407831,105503627037,864220971407134,416360263961185537582349083394771319135095539342967572375338620752,3729330174547203921,3410823282371012813808573810903680459367621528964814323614919310841727,225993748123297664182642430146966591371,4269801720039970701,4558164054496515982,20771653705711036570010122649638802,23041728506159402222755218484402067,170161387157184811581522937942889994132,4486062439458412437,124239058510516860380880824730073782410013984823192,3477132993998296985,23041728497696921485452814261458842,27941464329175300931893483721473901897321487357634217975521940243679942645,305894982114204948635260918,4209277832177764939280869234680,28272909951356093406875942871215859064991256204618778569247244670781626367]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20809970615457076747222556273190411229898221399803494340694197061743639635948868782246576712305803247934213847970269479204102641408786261042636486062987082719640636209148276700377784522659280664391679570894369323841304487291324502126939770725428541066727628859163568036000986305416011671018990260131604435476555415628704423150070386716883903161949954533985203763221056929181139491696467460528671021954263080946052680218967345258652521865450738004738963763631705474367418133265230732519115501647840441347166645084196173891450181873810000822554101661164181449617819900191342613004408647062799776165831136044141802296669383543126080197663865675848819769622188620950703839491022980652388535482175115655719036141406277854815488717845730276697057135922466963344448098567594256038817297186643736913966898167221228972805524344033991863583876999290530282262730811374012713532148049449886152322546830121410499403381869477193169088382968790841336642596352660246298861596918204233901558257668559994534597298061941714628379790563837387188442962295351788860157945872560881223816516353415050619492928551761235279209002598817675533189095744442246501675296547332360585656414441990447155269041971360415690916032711699378625835278501975088146257723815310453968284416994462459561020481763288527574130038089730331042169905424800739821696930998003956171778341708294091762416829750126769098486510522667788902772226676357349754087985991231803944094575409106301129033121302455911495752191772392264329867157297735928378120351243320842485949921063201545161057408590672508894764730177546050682577044723205555652688165205887849177894190799243004397772100737476458424928339309225183709578525158901277461823444059463551288202409759369478433358684475633495093146931065238851090916406492379611094121891327741185318979473041502989893005554769923545558802174712902127217650880997099991742077007386276920333140735732972424359131131827136939165564959939563051215914311901604201018858523610822595593031071968925313863167036324585938789157595528357431668900492764000323664722257580504421813318790109453160607187750619140193628260618408044541850341067334061446151224386453641586861024843351140371488425937703876863622651241959637276453501742143909618435999490053212616643945552728755432917416667905136291888020502593123869432940648421899152473837459334928867903569266669236349871253633102601081172525652981135597565234444305732228314556150278080707364651285739505074637520344285948438368740537255717435354165482823550879529358569858950639036504445120857088038359411181779527670069706748965928991136617428312868088146080423998395275328430666361036248511085069545752963768180035597507301009727524449773707549240422086389976652231805761719749522940337982436216968112600032168404313868000122070419761874937006877298779191320383057986931858818922848502158538492970962337973898971493310696441057843714962122878244155573029243219481018532538162249294751995060)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20771653708129330787032541903132713,500954137036009880975372828121846432438337,22717170354137377278219939782105248,186110175648617515027247286822346823844,4053664119340865735,27666325922917665504982516741216460,696978715322035523773821349377396588550367,115706861792,3050424506805154581182138685665,3050424501049752422387882268898,23041728497696921431400822639991011,84415795329816962539971963397509618100,50825227534324405238863150558631452231067529178766251114240455,58441194949686898072008,3603101826064488905,2535609513438380744113234319821,35274372424054317783502,35274372443847674567119,4053593748449204692,115707779541,82218789905788782762706350968488053650607573998042,1377623212498373719080254356883194757388769,4100168644276659283843026131427,28558900489821458297999880411322852,5397422866262004092265109251983708565042502117,85080409446566175637804836508893452774,4594223630059444712,4288379048182891878979671693801,28272963881132700189385196380891458836501614552553102893572643449718577642,27747218134252147841516,3387150244924393752633693903342,308311653612226236653705711,19797890041791246993900453969009138,160190229839751598514042918786382633462,25962910554358576839112192779360760,30506972598331164416485735612029436,2079954478262363281442927647229,3723877190198438995841274092030,261155133526670056931203583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1158326491014400995373618226608296950927055659783341438117119571804823386720865834518216380901553003295822382134566872756466441873887230705236579970053318822303525214686408737201016877128876147065297570526441655263792390740648382522961395898517760137403309587400216051445684827983135695746163096809360693856140608424632611279509794832800356577057513759577049258202473238284819374285173060927466292375812712768300202409173788521823182382040827287672863614706533161143849480767359032766100616854024980185032952072849727655605150351281579652215860821456355397956367950801010961536335357622532311784820371346639750183506244115437089989773661769747395913461446920566325542932458415529317438567459433459285201939083267338310604035914574129702875256928375771511294194139767468879304011398523932738343930467238178187186909913347771841314777925159898187588071973811129330209082354252454429481084172804760687126223650505175635968190127274421080462644624822331279289383968048752731219695972278381655811849374183553580504642442103342750789260103766730691531240091375751051774243735625708497547072120578964877595636066593439238496672244002320963056136720124424287756746483062890587206617783014450944161814662611667536477902590703323997863322250222790611722160019265515107538912110631042810875902850498077040015469261413839027729219973582551460660910093659573539161592396192536877017186940552891107198877448087560978168832117929782654911625549474012876468634407474653442859538037375116420296103706158350658239253523548031969121978571005450278377963888622184108144321461050624620237649898277048190200396431164106708067266659897752711984147772918042720498529815638203511040387063521053427811479071682142027394951531379730763365781037233507802366179568525397523223542031310412845535884371175025922558997276634359522364268294654801656473333775099630718066128551745352672886763480296734482059515660453422334883696278729718223992816139564023405339417051944122600523248353261361282441395749839431386674411577818754731881047833803153215561218001812797113037906408432316525356718640684307830415501147797909561745540430023471411891297595424710742187659329201086633730552698725830608148843347405719103861997018579131895640483246296174624727115899402440957977142874080689308600457849766186876264191736016976154679388704900725857798404834720194377077361736007641489371836878228980180623402440845904683542870743801534614252995491232945399921171372128898507640118991533827091772728163641387871367532213308199927599779375447864344965176086844891871387055238002590883769020301529211468702679692905463835930287910512394609033662378607396147662965760712772813992292464895461764324125356064269717565055496814726755673103419623898458398640828753364354455340103593745150692732806908406420783806552674740526120225695200694741693046295699324876381506471742891588696792687440832896817808564084980586767270122573109212786368748387826736539384079476889490504)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3733781919438559667073520114176,29856974738307892383735692444310023,3477168185889266184,3773392363734387113647961414335,696981374102783347463882910898697907346114,658863766020897815031130392129531162434377,658863765777508899787310347042164147002186,1039985999877741791892963601987719406656334,10928590305379361220164624452521489271962311621,14273571376848674254494366700456365537994120140,3424283508645662009460651191261131325579331630615027217957271905410014,766340952090914584938104794555820332622505919977987064,10705054676668720761646198770025372047518735359]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2647954532456001140816719433825754483567480482376614962853504384149535004725393854498008719036735223795806445741183273213363415568696641842569030749262868824287416279695570238399866107943580906991513995571840258664136567525031789892988886934602060767852062171658943550490856441298486419324318307445336845839329091769763434564525988704037883152016980229216057684336540669417464898594931795007342653481583135159892226451854185343801696608294476360322836000150647050296674765871475145356359335612963460537832234479576694523111615749985800291840315200720369842312434093868400115448665044153019894873564842255516192850584630890262474334852996543479263210267128765222602545691625518899951012782037869361018676857761133667853764825317692556306446175723095833811768693978489737663778118985856469219465468498912164037666223218265061240614303054829795644171348445495556987377167205670234795138652647200690314708766050251783176904441096285484672489407027607066527194939567740313587530237219258234259962109992380378063483526956650868977527788624097557852200049288128860549134043162936156259055980783237564609215865311882841068492886761235819912026249306719675853527426058845046517114904252930126714617171276714899015824081232104059056207715629261466276515885252538570667767146932958424122489705839092358301031775446921302487230940588867061591020423932520242118546376151435183190096145966689474884861203229144903121480494042381305493525348917857213097863144732686930589777179661821906932724978435378843585444806121428281661072510274984978197634755202927512446787908648861520021991506000693361032409668046310623167848433618733187513759770137567958814257084241688077872331019703398392971951974257059091213074620351829473527218785699214564970866052360530257843590350099822646051704682918305598443983046456080320638944720530560751513422644748354681049738544541899240592976797241211429927957293286546584805709277004629168744893960609180136722864067284415119504967197998772602465663521587708684336193769914305275881966257038192371522625558358697516116945968543406361353633689430292480852038164947235568261218118895349634532470231306183966825880210551869677769028524425286033083651503491646099321215860651353641425180292972982747420950826989584438525561299136565350342089380106355929467775325137431532064862117802911924665894403675549635523861421641337448534088652103404701319991306897964893437946622354025325580413255189955825319143995475906024907454138542648343236710232292874273961220713940638749038951156853116807890671331284460195358990051214438881462606578205649730859233412493122777679199837966522518846878081826436965490566734727359523945465958912320585899804244907388558547257665465694495475643187306014692584144723007966971454273421759398056300968532902317009561793239549962929706369073325775818342350)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3050428136091370625695794994229,77831608506921116541696118548624475104792832285763,85080409446555289696609179166680161348,696981374021653717518251031100181190548591,2535609509748563508813944888432,126951659389628234818737558537022479473,4594166460012502130,85080734133502651802055275002784914548,5709649635920062280552764076766525960737660026,733405280514883008608670921476276079952818578579922136,120903798879048162997312732,85080409327713050205361769213288127711,2535609513880561791650951240931,2535609513438380735317409570023,11374757678449827597987995187293903152835632425,265995560126508718927519135,11374757676455985554751913081921034207328378336,169497097697633707674127224990917893604,11374757676455985594521949016410447140518534634,308313424697795897379823084,295012731618618159744032237,19797969284462345950088678071246318,766340949771435596580784974284620584898341473725881850,1043089252669620195104180715934669926690541631055371604701738929050527151590925903642444832254,560817237663231]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 277256847076862348013789941507290274854614290011892821536043162859433152943790275230170859143310529733790867289549405456261288208316012033899989376113925830963319478357020810137725147524557754856027054616926882543849372707099124847924568593533443101334924631868079717711636042780725839874585590784225691872323565083894598132881015541142400133483084585416576948915511627257859963817819762628359726828417285438650339803450487207386465876164661156997997775558215224268197603719831014292659979984159569785164299271578220726115781738734000209446570223474426763674359880630044280791143322689464158124041863749950696255122173040779786588188630401281986805464474292497953568707425104834220377061913440430852583011083690175345980845822299814350102731959749777526381509772805715234639698711962731776266045609689342912681974877057392154196338977497892499949994381630543143148674307170116480098562572053823760347412832813079400388849582440712592108828661293730467975880949190474841808788290101035102695259559372744612642201711843337285287798824577080791477110189669578476107670245921099706567911367826069446201787214530618786808259242146701300266000319476475935223064829313569116342815950581433088206189666024565585441910957559171266618700106536720435422042434338466687730006125425657896129870708939319415766481343224006134650069747964339248757510812229442149817895264001201967179158793372328925292954893962390473978885902643852425197827356304286378708559928424228252129679632341506079186449279989004595845785205583388467399426843051613888224867935919520797446816339790064875092112301403945381136743639500597014080973746964414539169585566266602389433793236143341956357736022945269569408299581606251633510412737517056252242490986898456395496807876432207619271099438407056380841661071097050440370188912961935088454323794329326707436289639442040128401502200921139451109869607673128884300045301163413652658173950079566707185102507641987427111970435218917836107190164651116355756421071144751046253773100552144655700424525213127422609947187844182729844968546459348260289632491014093206392038489975547619169582038842094572263919689588368256885624481603225457744378841233853631080201547741478168832943895277071465081148791738289839979733524289656311713064974666150100086339432999340319293211646381531048925439788595172675674652274283907046961927851417050080067225442939590499674542779006179178157708892607851327151587139644857550163860428676207886730147112208620466755577253802716929727471338438289437509626186190137739084164889550163160636347125521630958768964074667176837579815126022988957279519224342428365662837797591395885061458460287299813486232345749445480700222596985213448679480657851264520802510131553638287016507607381563229321475709346726391840521350739767528825774688818095520036566591454655767555919960583295858106304876)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [24340010744287881665600222415855211,51227354376243619914508431971171538467784337349763122637971188,2535607095586705459666366144246,20771713134086034446171294494170874,19473341764272217500552294321594109,2535609513881156660471224082180,305891440393341992135466764,28162535898440812167876643146590946788918177591310484735702837157762834430,308304273977731468416229375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2494244790734857524826098333037567812006101788135974400829007151768304597600432987584331529696827764464646285574278825062248452231630692048973425266151746367606004940590391825747278948176189564889596122437563880186179095699863209976138452838887261345087030196405552780480850016749763155705938175282115999938503328753829012177589991833882001470787049990807725045929187143461834804373349081756757570802573214934502409707822056422163073588756141458906433890915187976190036344190686023020903161154750215289038748027172763203187349602868897972272387256367805804084350711939042465910233417012737708420421792335463530182006206640059265479203843843277858138818071718786938257925484841049917952294033919829547436913802444935063499906346576001710052276881463310924525548798031938775255603710639958258698852988657762274161114972290922344866105961909195405715121756972705115369993026617114281062126000661172495507065868294891046658351317946339956025619383945555129835432949654423263669233283241467171949332218240346677636411039739636640487862455405557508229340153508508869857778773167134356145022708437482792589054333180684131841440012956951887560559393462971494663615248595116663418942297955795171450386440104988005931811093432602128015820574512404576366476917124621646359855313324896237086306190595326705200036105377416403448630311115458141947646038892054308844936438896235260904324891560103914607883311325955743460033531378610876920662213500236651048237996475154291304670564348830837241148348742507527884386221267008309777271785736586968407981674940617936264912425452979604219347416975627224808157295413646179360338726702984144051329083092405269562741315498016470399264027318820762308326756476579619994752523529278012018262118138370800042240938791546638306024750674434136502137722300163003764281332643351375893987422637660230189077202487925470633843454481937896047657518358392871101825808863658359359406229183941810897563893804870038003630242860124669603233610716694837038864506835479314563126889685502192187992445366453383753427747422976460649751088886203091042473012400842661766949468691264585758348270003192824660222019388629041295861640403106183986545413118728417972617611690734183393185388338629584164376614324050277317399920538365981300603448916971417628507878110597663237325125840000662602522271295181142402039182509635385918485331980646580147111139972843431905289703963248218900596694482634356548674433377678099477018900086063400219306742987175076497653010581277600501240501964582750832422032326465542699302045199557673481025529761368246495722646699402685411253832280380422370076502980773000876257705534626719744118247364039171180362542641145901837950579413993563153077228098107266119518146133753979328192692094311509468329795701934655948953055639547841411787041396996108765295120603207979645)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [35274444560822589333550,3723878398533872664346716020899,309520579431803472500269221,169497097677846010301360746454853230776,3260969004756771003,2416681425749423072238327734465,37635663806857926156506,37635807867068273139931,20771713134083672740419935598289190,1393966071762383533127007692584784856621354,6253339157256301259095267574605886183135038370055496802647,1897368296564417099015024824455505488054090294985457019099363141601858416592167283,261158970827684766871888246,2228553225847193157073919123832,315254381914888053724991221439608163988723085861823331863758393995753953085643329459068985034940130002333273761653130,5517630535910651772382718169798828264805483869811661250972,1897368296564417099015828293477636812477426538709258465731941924783756811939488188,261154690570570116933525950,252570844993723508733944868938359677377,16772022499487229543104469770582475816322146756,10142403239017879329867730445279687,20771713135295107641551540827726283,16771837385879624552580341709830894660703003084,1529994602086104729265390968916284338381266,28162158444358846324144352770889734631498122762406280390198021177529737690,1043089252123059280110903626492475880640886706978718157017146965066076235521817077014654493171,230704401976342370419815865092327379353871774808518693790229768073361418756600,149555675350133316065521379372937683455]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3117355689435582045787612089381731112814743089470334943536525318631886458914302885937832542111736519503009440119955915380811569611293989071138359465309091776680794411967296571065709894290912679938575710712625346669575658041913402033921104863158763434153679413948150006463043176895649803017651843276161664196219515213353972430509969147199374379323493451527084455954332987508765698197567819552730942403169475499686522027429896622371593558035017952715719066621936943754046310763899832590701411747228564213071749234833800956028965691556308650826701767651418037415620777124879185576429532760509332854153932782940416481712969062031089730550107908197966861326537352669194012427344708004060104562074536750285828947725417501098926788324981018068355635995684236588804166466755621134596426252208701444133068323928383247238004306063136338132092379679505804662383149612268269342135043239181072110831801694361098344927134422405123215896834788419918984356385608107811711988975705360874398462766648368899660843474822658464194916731138523338435367857403988845739900027292627412266224355023707994148778572896141459347942622052502765553523222878054940956030701870858107561225985020151662264193518765081793340118518505890759114044023009813824539384637241885610646294548957829170824223565624613589712023630920450396670052908859177213322143498395192902501476425790425106552720843268291607746672631099455401245729628934538384840155775404829738513989952218453778076352238177969003508627118199513859979643291592339712794131835099646896451563823888181269847157284303606032844540974666900503711099335876573785208197018070010143441043770809219130433429666470044183192674605171387145578124673159508794015073791312110207514521644173487398306490126352041181112243587483494061505619920343982897576524724508277859546958370693411111158367269040878284126440369737807385299835530133405204482788696214027957249650492357275974538889058309526396710939026531798037122629155230040428161336388644893745858271901925242837542429025610296087020289571247820614904356378803569192719186691179110887740347576896412354257464565647098365901606977892814698736641864750346780624249782668911166090155054362821633988915497625435851292731289326865546442848905188605591107547327735020634816437975685710098122762701541667941105786315316327767357981192802981351181936696401686386632384366761268821526705282359049931115904476999628972936042365032059786897310570358683599212226624442069207919615060763726034472525607635052630813901302446942433543313387981242769891445970773379255893673616208147854726725346704673218977182911189997112558228860653502697108313187186864247933979715618074298415883447641483951994915376248541758469308590317699906288598642695863786654812433187868331306250831877550491978651738760527876674856954728096336524851539762648390911899609586632693441896807401)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [275160580959274943604685319674408870453,75532365945244764035914372013411474915917999522103336475992642,127330230831246335321236772383899893057979295208152415849606454873515826704493715359146574,3451292826074526781696164640774819743173874856368178312557762648875719,6277865079894995139247287683825153336544992971304830935783,4053593748449207016,20771713129248412454085742837113578,2525686645587860659281306329837,2525686645587860679074663113454,3693384937730351855,1393966071437825365387176421834016080831244,1043089252244542786642203939901450821011094670847358084984707981471206651319795641707021869853,308311358410295443220341575,27585225991437814761618774327337801,170161873994446093104884662605880501070,4594166460012503903,28272990831202523518326462657979795211443368546313934672356555492560085963,35569538438201992586188,37635880019229707379682,231612340983570885796290344891043777958143286065418778330556972965038833935334,3333000207026234344,2535609513290770745133011084265,295011697790203145453446124,20771713126829232270789476226212849,3763492480381300689676313404402,20771713134085296324112199046669302,3437763481977398232927777750133965644327197977418314871881516095513594,4594197233455866875,20771713134087657903736380098126845,3437763481979139321477635053970773165470702161181855933939250047886335]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3719820764190030497973365246492506562060589597618747227190542633360917767727946826177484317228744940915101244022869499206960703717442297820876587811541602260252190633069529709254899873132930155647449622630365262273824509600994409343309626852028732501369870157640234606563254003446807157282180306194440908121273998681184208588895808119955117511385914309727714200010096212124315826351611184801021914559995742727042341092383853005765013651047478049678057347728656126137770862972267310516529170794112072855535346210621532707716625645530131700117226873498387288972956424060602931699882999349562555850767945524352815361518619643312067542954562670911587709468770478308053225879919897571606854828442277202911106937844336878476234265734442347733851631559706912305601557309943413879580547923399652906234602369956646736042606170032618617363327470893004044850272963216619040340568153996585193959849504052090796881313232751312593149345027646488381309094921560141658209547204534215155700708575913594409241290526524204365965824135277749171430512904071627616465490132944236940272643722601025190741665691217465629763527253929255270498594223546559207833840919067022565383895540922310097189540333948584814611705712165262493675753990680467325109032484314503857249477595743893345671816200594876784569602815755409859153834829715696580235811474685663182718912322351483532771139634622477125987445590495653462952704215462715042297325424765986869990703332322139978449817642546641643072572188184904965033485550846189748734684858737048562797208012464460817442964689981432209190109032573728367678834877291775729484159273064814844835891591968443777035563346275924181715383453269591224500996988645299657839164263141670310088285671812219472471475545651543931880602603596535527647742475249449971182612246583109281236881399411281571759032537562673443909520501220655535260599246194142885457967710178410215042616895046069242788676513373722967570649733923802648677646660295695096762495445749722472348906040046858063397014389649173115629931446388878065801542303320817414863691937775299504484944058500271570413335276880291841631264640740106460410514900554181147786853535064244958577904287085603346224321980454592217066208656531014725442668291353375247951054165997752283136484373995359812572767116277508009964153754750504227388432939206034307990169206800816990935480300016136441027577001482508257335166671256169941595244440087298959743711472893355608595504273817338730354596775410699337954487971192100616897887829070036057834862233748929661673819541535646520708169517297461188582297606254599446333371371494783188828253509550240237816044233057170124248119174997194388674883677741710847356422420027505842872445040959594760825143953550393185169520161607413655124089275006518722498311320155285792177539458643541328239351854992604959244183146534034243391982409995426750478100211652219247586)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [696981371668616879535610481117577068815378,4120019209924458653791001519123,3451292826074526781696160626602571053338568487115118376013273252373525,11419370059213399892184681947863272733923812386,295011108016880720856884276,295010370147117771401077903,2535609512847940792173610345618,250569863037253999955964889059222496504,3773381483992360453135567299867,3451292826074526781696164462368858154928889724082432131370870601033068,309520136169443359844509046,4594166460012504439,3451292826074526781696164774579290934357613705582487948447931684758959,127330230994302404353194554238849447509351866346946803242312264521437213243546446562731471,1125515574058346063087565289968479732386460150674499030,3333061792829810135,6277865079894995139247287602764854073019141612483558122980,231612340916202284719339182884251173712404334966716039565314547144664114177525,22828256851949102112444782005669258024203676676649043617885983468197571081062909224445,20771574465456902656123809060398591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 793715050821869796220442955371864187774756688545846146430083941214256393745850739479568841309592821221959427575269458177303486442437307998050967534917510054986099753428051764877009909987596548671565980302644129333378201999811725671401666648750852191345108659777673535329597293071630853293491301845231391648676642440722901001748022298580971684076117878676838341929835805920839230455758955913133269388665649708447632948793800377279119523094308254242670910759056646188821003697760445953283301515126959729160939957262919547250631556029999170296956554100805944621147479839731147833509996077674679537487127631111429357018216944195291967452195505417468702122349400996409149614916636275422408707668276884144467575002587772321238124294077667449422893257432367842946730722512624426734437071668792739423635931326562425432848372354612529989567793394211602643624839470257274142203567727790808147547356778763337949795517597889022929577302849495100428826763535943115802489416222998579273398858886141931196353555501471302481741142149127507537751705128210232926783219593467735335808897155532939917982709722767241430809732239970295507844754637739419196011098599193083481861997780459617746927949956968966636345176455301413082135652560723842404665768886714854079363379984775378447327130779095741782806377285512088320096201519291433757996035511538414892839611288641487175146147470568646708906175327963273466948435721837248494706642097183900094482666534711887571160707703339532825476992472493775589451703408222071215914228948501819098267818428498064320719298860709046025275943078514823996863938910425702180873447995580907189556932384267727288792239092664022786812737885076626699170372605888761593561469896258452682027948798565883041375286757285939147171318374446262237882134285556619894549256327814605541845024415692600127968214278394702847860409701267137653065171446142554462244210370263799186671548253695353164770233249783936132905538885347189320483229678940468307111473486281732512479928797138583865480135666097162730417934733154074581915155706362985793982153547322095399608890336295300251275352406004563832047605223707023657577660344268837802247159862467711278597655227503717001485964659832871241442011389407058853118520674061938268560428359332180524219073395244843457157648995442452445048857195557176772603413253168245875146780616426844530673330058936619722334393131750816204918145732081589130843732162339556830605666810069856484984528058631469035123564976562239054304298650646684436342608562963319450357427173325912110973056033660487903701168382780194353270411985731014174620097216533414024957779842057321852428027139310314378034760689509081862297148464823880853894359568314646293509464836479548550463251110488967528025992817340590538575672096586217898205357511499004508770378020939468181870777021708178061530189389397888783120835593659578081236556672110738291036157)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [421300393807925632531269607739571093688835673018560490716172265046,37635699906023689299550,3387244546008696476932430702237,421300393342020040940359671216260084185082272570149117534998243244,231612340902691044990486515346019155756711290429003718695773497238567704995826,696981371668606973595673671415043409455095,28883300214535773545686455465158648,275160580959274942571667651546674276346,10201056660955759502380438439317728824145827740528600360959]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 107758391146831581232302510975600201141675539990302372848942208009762277445065688534080274243430972920264398369377418227162917661210453735509985337724693102383794567359824748639016476757021339042223713475112746062309915248519578720576326653497046470101055352806415098618925584254668163826997303482660139269998863083642251912616675937526804961624542429699939787524005304628371141242027279324829009136774529827329402217057488682739268689123740021509261721167065102120043223081255834726480097978149124423457823865798602492268749244068292441622651717894890524330008812370687028228281373758519573770537596359340013814735746008592983696673143928723938343813507049192270146497667161509040841561087698411232642719429255142885283628537352289405491365770006476145476622756514522532719822813047489486607315207823852427502242061213621497424105707088352066901347319847059688390667391288277422758448925099309844215895975871225288172909203242123010225643935959238188092876520862784475860928332893143829992807984792416563247247786984610935902828874457699301342202501945344913859752801411679245446740116238337898791868830999793978259090311930995251422701287558259644065914935454318748742658636612032626867914590671358472879318536139735664416962649225376976837750542756569836784705416364045166259782886925447450818770595195052803040878985612994522463661387536984928080861170914937967448369862361325480774467564864191551027744577027014875287819461606645710941217662199218000622725007979386083667024747938349455745341400297233815040463185573162279910323079403563043859490039972870955286159181930553312715856321045173700363571177903314589611290660073473216153499411751090050113145401930601479245886289951489674161473995650321180807056945797544283645867229409259949175794221957261402330487189801626450211946822740563584123440827401904826227255857900860277016748474826727878899173114202602806600656341962060305320915409216796370336246515520106264678211133236458980892905359296043036881992794673708745972691270813929331032258190639652219756702429572522934719651058423514411616964914915821144111231238475498415549028941042351428157691917451036545385994399486655918856169891738643789966800160700480366000782597285849315992346449362543607297656235965467071575651419175234042620064005255014866502821855127768701371343595471969361157942978332912891982421395877391045935466291092836171032780612717119488567052318640271755667255824256858043551759043568450147269858565414551782841566268971059568383548047248534793307383043711748796625254917918402333852061061691150797522486099201368097435752979863991455109840817000493998619201591091501221649337587397610322349652390115559565007018059957175138830180185363305270219817180254625575056277060986374178532072558563974311634088288499276164988219267064468115383358775161264217)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3367337157157936372267916503046,3525801946881099906468215400456,3763488852275532122107911186528,309521760077484973330573440,51428270671633305778378821219983837035023008636354052346751171,25134946398296895891724237354526129059666416881871726516186467229747993971247280171210,3723874771756359777260442233036,14571684293200659119877708805882725236819337426038455261808699025504981308564641556699,19797929666752393258261807511513312,28383014327474626359926215703578593721106328157108127536391063579845077225,28162333710361148906826156653364623205805309582162564384061207883869727058,673538883778155733933437276586771028418638167701104980,295012141214655439283824988,295012731618552189046368618,16949894967450083475840103564243658275897092461,26713858069393739000176,41967579004537288991093751526395426985440304273482931533748756523844905342,696981374021653712680776631060791145671040,327693661153764,28162414600075583994149840874578555248003647390026185411170889962505775608,89522684957933788478152861145814134208960536685049,89527189724800104787028232043027489066752054045183]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10462113546355714817121020546615628283748463370578463066659260542449048981953701345974251254681551634582018808212259745720486199294939874449846758964190893945244672059429096916554122237458693642418291647119278332093771659471862242719503565820356799117689116720272583565503481634860178905223725951453847696792434805357285018673639673309007606529402348238188989623589207504880104607501111137251225096989254892014149782822310960620822407581949484423094959591565611470802229952574633575506706560098659934814373338214332862509672116424425546427919796127420043798880764949822889356185295171958399414879475098542166808196850600928981172504714866518420656459635938025119785553137169266156731731625250249937879164114290125943844880084621117388646483280596407628497308433781057969611243794776360311230202826262208939507654805608103122969202296272444544299807340896262249954229226972461132743334328637372052771837103697982193730400219151747403311352889573703042974364709444601048317445059847221180179694003863552261422536478381631639104537431096281215070054142627780878478765369504968459328683062255549367738888619715909191437431702636271242704153137226431757361494481371180145061450795562511336021186699276053882334063174332815942083932013772404467051623841958895716038988155286648509028098955667207280984321277670667605563651273945708808428999850533153040950532391584549774653725149164816260090654559818754151491088096107558193359975543990150895636896507142858075049854164496618672635010464567303536849179419688114118002600257174321194358950737850638324902435681878743511255487966950464446678587044816064850107355643374367758223641417161846738016918452874117920338245830864833769969008119146588082793479608733184915782531904190050734978645491107620135551326411139626290715554321549653690326334911772577349942745516125870176457118963298024311026392511023964654573796607641853498188379088672639373219416624762528608755285618554074126458800470242084704743543339264459079370315330728103624823328514325428086532195839975623693940933060919969175266686194530464227095762192182615846847838743681311495770261623989541927070354987939240999913663004241527016043224206275779264648172625124081091392420620746760665105669347920240123468685393645821986283319364089821473075714810847949533389076052245037439143790995402857571107417272961824306128869618737863914406222597824424411185691036384666785851710720399287406802566579903407332439816533648144633803783331448101312848816738137778485926970191340510691594292123148519966161640779712767887902838124855953426830624912922629820126212259135662563835954002139413947080160983784194605866906251257893974959589008489658988399508587410395993291454989368791037358325668774270017778429944059699562394380567976114211901916338398581666248983815622735233725637565639666066836374432467541226339834203971557635091477149549916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3723878398533872701730917689880,3621195402294602271,80757600544274061323891967377606375058472657889847,327668424518310,2684411477176920744,261151591571659518334741168,29856974738309073029393002677152478,538787542870786,419651474213021232288528451082764889000463214216767210958797024069,127827129220007209756102225497732961129563135812801174967091396222077462885903533128952651,121361441368284760179981868211060458244474933445479050786152736020001507175317512011262833,419651474041354784542977145556315283783907748292247814776635403173,230705837660913781996020672426459436999908298066812273661815576561109927340996,3763492480381300654490599140293,230705837660913783000430509874289921878835806437342115079006147153220262308828,36602664210315654474718,281711595204945775912856545,408133344070803785588190291977040073175661512515519451886771776511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1022530412306883913525210524603449460209900004457037025714982583597682186735553086503203524984687433549470068478100764838021692834360855790484881221822753792609695444496664805296915085984390096853752427271618867681575196771697718260530330452097469719869364607331186840055127901305537478257587313033658147991154406539118437985958749472538337963719173425254910960883356630471321576364201167923161583878612244332105131849236843396162408178713906202306106425330855184128118557804340756003679953567931944746006874579994379069282848794007444352700417918084279482428434549795938145042711439475170385493188280403220162456238836811021836617029494757793432309388232321533019414140009322949407757224308728049922751814408268203585545015727736248479276547131675755917488359222858909266136197269341034297684925233208904004405883603994140163102892173435683022665994553495523964299297689612378554651566039550267385489127775250464950284653868691410491136547621301846225516721821041087490153016199525434616073646339403433678825880354056056954315647794837933679746066083418816520317748126054868382466560396406207868312440992207262906228028357479183738341298223298085837332405196953343956863818722531795801464136505000652176855170905291036049171548119966875424260615343441477758668738190945128812774248141074071048621208946137862547046880179957699387979667441861681351353181500456905312858935008608867737534731696879458186438771689486446069200710072828597479228174082831056338789858578563497705691697392153010531962168033995889806939823204195171839790140699331451943120298780428844881437741805684278427905454363059164273239050453232467696737508507102361714251883281007085803164207955633881325486727174636360537902903907004901366602980583057705225427949205536741152101268259558885625077246095232891642808494878065466183223016421687222347660087855052835441113670681664411022761710303529330278744690222364727475738291084054452903548741309143156751791829165402255946977869795762174464303929034279509538823948750359635274321740814543826210003623609462878448434934777293552079497283175139261268495788931008915615118514584599789706797777024897690294529572215019200201388771822920250528584123862516191545935597113138643206612431496650277228782699625609556927159083837014035590665018270185597071959222607339133656903340716516023119290556064118887199834352800755362891378017986075385125238686466929006397091276547365439317478318300087010159769287065244845837868994749758055983053511178667905698259590654937100104292614984567808204353296145692336491564704872416650329845232683224295613879060066749090012521046233517792848682706589576992770790685154339600466638611068733688841089097977080055693499144089845819617462799203762226427448803654979343418809948820048911625166135070577378791201310470524199449634761387919614848063769608313309723982964295797391755261)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3050424501049752422387882273886,3763492480381300654490599140549,85080734133488141592878647091749596412,51226986577313816472166602488049806825609788965089969302547770,4540050653231033660,34831632655246777527614,25962752021863400093072132722437441,25962752079892577376412467714370882,332092512808268,433248119991629,9500928772817519109058698538210429056945401180,51226667803275539601015618069462426874284858146075805873220995,51226667791294144807192704079703341981852217652018197393714585,10385792154261403776670171677896091,19797969280835569518417393873235358,6899419519656671113840787723286615305327546377658581692508576248569329130722862948395015563281075329613049262,1904764515160171263744764804138894271690815873020469061014686386049233267904589274,4100324601611032300903697591774,605594694491933418893464896194706424908364361013367996954718383592,31486583509628973132345404698598993859888345148928122151337835436696179013531705929601748712956040302457330310518034109967871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 264760634065844868580110745972288713495160090925951808834721792077654699411907672103135253657630828959448213282378004066290200937036391435246876468539805270630258926799602338355811491174045039180356963930470592023209318817945554975085810621033407852700260791814672658200701908240660601355493325352547957516041823569159939195754761233323516779091849312658079007432952580767371132638760454844041727473372639432160334777206947336296738803179842081556972061658964463564041235169521978376299377704616937699469193687914929204927244718411357848101419722580077486729911136957631106582861005131474431923175385935012446828420376109994611170610024196863752698592358336966611396824080983465335918476867614356643120477444270576244910151945753567549280367505434452949250188090087868641288497976806061481059280626340117402345646845689091689089278650382678197514750929141752430758418660210521647488559567756168936266706737841989843829088948798531604430542919139120794956549632135401404399858528112003344941861396295442031282543758124765158745609497469248199702472953750516543726999290929355258338658784278589460561041440569365736279208416700873010161193034535586285239987893385010869721427954741385181367593706883606116081414877165877785985135128923848836430472718494720813056589702328125882998818279679229134363351814103027367940036439482593423115155208124711261935166727358799164168052528451565864380819008703462586699055944469279868961259384841698085773531115912143479933908969494880986577752722446222193235265872519559232910458547231031673310251573956711618606634337378754244911121605145582117998945695835589967834080396206845159008076496871973145493059747559980723149561513073351675131647427134428806303287352021244105792901495707664713579050066310031453065088675815624511257591726899058240451956100333965134534847362979604102323535732586930171937234702629647876513906024121729552531656719005963976882017542753903765053728210239694687747010300082450778543860823268048051378988620551995757423467986319643354647853315080599210188741412632661677954703524720975271699846371841043950450526203909526069518876987243301920160317816717298887537250538665686051790693954423775590215917701537846551583454531010342191293982115137568814607848220629920707807427613918605402815536836903335617583280324980788898758579327863473383289840078116445054548029890849729847275120839006006620966963181397555901584340305218971136199585219981176825216488176651203073088023903591273927405823159397280441520300211350031955282593240180914733172694549776827936401289464387862836710889947747610763404125701702065913531971533509361155455261396720125603458526745058394496164717372912555452894310743348471805901700283649257938093198574372028430262303505098983251752270305542329522688481711185250341567966750627138961393817209137290216765765909057327076002765077)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6253255345616961036034265066633754312512835304681617108524,3723878398533872701730648796722,4594096082678394433,2416724952245188607386301279821,35569466310229545758375,51226667791301818895067044995000701862976535720722330682535711,419648862644433228088997530840781992658189858499000323185666305836,19797870205722820133627166364708654,3549128999011888944,3693384937729830705,3549129003306856243,30108635455094245338933,3549129003307249463,3693384928871460665,538792912629563,538787543920445,464029343166270,309521022117658833593446207,538793987551040,4197618765568028483,4197618765567110982,3332927621004275527,3333035391398326089,3909388381899206474,3909388378676408140,32469800785501563268941,295010370038993982719668046,295010370147111172987039567,261158675986180504375537488,2436561007091605847881825431377,309521317409705596817256274,538793986895700,3549056431244455767,4269685152475918170,538792913153884,4269863279803903838,4269929250501570400,4269685155698978659,2416724942208124122881864773479,4197601170159841130,19797929617176841428231210399313773,4197618762345885552,253900693057180352771141489,26861179837989486636917,340889142701942,393665700835191,464034445012856,280499716879306876570185596,3188794843964256126,4629973125887438721,3404994014357368708,4629964329794416519,4629973128034922377,2900529283439538060,2900529283439996815,4630107279459364752,2900458905568554898,3332927624225501076,3332804475701964693,3188689285478363031,3333066162691518361,3333066177724297115,3333066162690600861,3332927624226418592,3441027209422122913,4629977526081433508,2900458905568817062,2900529274312994729,4017487970315481004,3441091004450418605,2720464454055374768,4629977527156748211,4629977527157010357,4629977526083006392,4629977526082482107,4629977527155175358,4629977527156223937,4629977523933949891,4629977523934998469,543192570933190,543220756852679,4630243639841206216,222465965343991384744144841,261155133346521670568652746,261155133526670053709983691,295005647204031185825705932,295005647204097173703241677,27747218096864454389710,295005056800169633320153039,130083280787847178787715108692435880935307416842194,37783111678449780797395,309521317409705588227321812,229723652944902799149248469,309517479982482315373719510,309521907705524752689803223,309521907705524744099868632,309517775202462693835419609,309517775202445088764473306,309517775130387494726545371,37783219778036588031964,309521317301597208548683741,309521907741557939702280158,20771663611648759644268030440976352,309521907741557948292214753,309513052187373504032681954,309513052259448690256654307,309513052259448694551621604,309513052259431098070609893,309512757039468324679856102,4269898481625083879,4630186451814723560,3404994011135881194,3405128185109557227,3405128180814589932,212794558642941571084333037,251482546378114711788466158,268409573888082164520529903,268409573888073368427507696,262354761052225871796809717,34831632582670418063350,19797929663126354065530604550762488,30108635455098540699642,267204780931648221076172797,30108635455098540306431]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 84584468366882831730693322999432392460067342389965570371621480217586958140911398539385053553189037871544690738573996776148049849212021514826246891990683622726497403572135953679637078607259485032488620652677768327843732841185432758786095842278657557889871339112587321046393808382640097432474575534698857566064267532394393470256651671504148123608995910731197452814056131645556293611374666614688729967180686655504911046624981873136390253384362335078753441210348076356126417260415671343128980750662563109892902663546534984715859630297411441645024155455388781254397021925762565640946902548771097924674569449459737293583224353841858900623401945642862889127553094779130935708205752005023559030668772177817726916704054195600498208304296585109967474001583641673897860721471190822196678168730567445637820798483282661874913541439061806433644513560047973796955086375252168004125200306418125716361039841147203471784015742751513085740538663066677904897648664050466387702769968906083481200328673111077515481610247590838712206943988761240801265344326053120547760848725243601821326094451833724836474317174741093223144574114029997972033023643301774764863620989090208745136923463018100018149201709996026017448454215628288236932932961605512018264923834383899232972234905554074540028461468338023346029290321210648076291257728287718596941649739840441266816109784814306308371388239849876667798251625760869289688729796442741098311105977811389224183438203011183036390467754170110704524640051169338940036030440640311624402818725116497041502847325328425103513936926344563521650251502007321259586849301640797832643162681750911103359716635553174061710867730759025647505776732207661332841414909227781473259546191338443461963289369992464611775567573627014751683344503654191256884550303925459250949463742826302638330350128334353287452064097026814171834462069717806543285966512703576315719653206590143803988322321170863319123746541028815251246816483049738839118938151444193363052471001757137394706177442392239819761766407365030421220601690084147653636382956570203137662847697536288838769424863222796780893342051847374784552043377498337202586500336615661917201643606295840491097231711166152613083781209105269952236776226149493316619756298537796718694116537112834719863177501497587066625829082297372040896261619775536765895157422310549962388674447862620335655142762290423804025039984831966752683098659646249318043695531732321203788618265132413003867680868082484368818917978072869543147526424441763477326347215010966713778792679597879900165213050225730197746624288329092202571356602206139684214540279819240695926696073556648217854525435602269093046113719264100674718873601325593182503213095470338139127047251584826787683281244643119655211517789291305125725339179957020242014418838091657343409412755540544677071551955188166971098436369656865042016265548561192593487439051101759886320088735738398808915389530709990184487987446567816652942281340217413068411623336032323722043026718832481053256608019467781654378440563316369566761078575462462560102009473971849887221176910630173153113803205980660693446307321801310730442709206342575604993845050564814217904137586161059987899143756002468365464991288061792847109502149245534113769084354169885294374392095577507413070349565763739739575770823131426485594141)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [552017923551232,552013628583937,552013628649474,4522135253719855107,4522100060757831684,552017923616773,285334240503034159461445638,4269929250501963783,4269929247278510089,4269929250499735563,4269929247280345101,516831403192334,4305958048057798672,4269658764196851731,4269863279804297237,4269685155697143831,4269845698623713304,4269924872050847769,4269863276582678555,4269863279802069021,4269863276580843551,4269924866682531872,286549955228785302861951011,286549955228758911361658918,4269828109657059367,2540322671741644841,3188794843963338795,2468265085219909677,3765255598414245936,3765220414042157106,1584734938414475596268090961973,2900529274312732728,3765255604856696891,24794892297952102756413,24794892297939217592383,24794892297952102494273,24795396701117885362243,24795396701117885100101,24795396701105000198215,223678138114639618760290378,223678138114762767283826765,281713661005989281802793040,280502669871779273676959825,309520136601859309996355666,251482546378114710714724435,280502669871783671723470932,3693261792426209365,30107626648762680127575,30107626648766975488089,223678138114762764062601308,280502669871783687829598301,280501489100014571170836574,481642737184863,3981663682461053025,3981663689977639011,3981663689977245797,3945494157615640679,481642735612008,4017692487531311210,4017692479478247532,2535564777426914143719394914413,268409573888082166668013678,268409573779986977370615919,285334240503047360043430000,285332469507516692287598705,227304030166014491901702258,281713661005971689616748661,281713661005989285024018552,4143749286165000314,4215875087505731707,4143764709393019004,288967807336567047101919358,214005550966207418919858305,33945342142012089970819,288967807336567059718844548,4215751927169659013,3711403721937432711,309520136673969689182351496,309520136673916904034283657,302267762383909433500446858,3711348761386594443,2900659047018475660,3152834207538491534,3729294959841915023,4017542958513336464,2416686261009979831313793167506,267204780931709796948553877,228505427822304281140048026,228496573277049315358847135,194651372802356177241944228,228505427714204695943622825,32173914188804359368877,19797870205722967851824703669186735,30506893262559937046592414670401713,262354761052225875018035382,262351219097215336421568699,538793986371772,4629973128036495551,3981454775251775682,538793985323203,262354761052225875019608264,32174922995128408387787,262354761052221473750298832,262354760872077488655478997,180149575989614603318112474,538792911581404,538783247904989,4630239227298984158,4414040056906133727,327677015372001,327677014454499,340888605831396,3981632903651668198,267204779508510738827096298,3981659301863239915,4630186459329999084,3981632903652061422,4017696910007611631,4017696894975226096,3981632896135475442,3981659311526523123,3909584125302157556,3981659315284619509,3909309213839208696,249912469606891006056734628255709311226,3909584115639267579,3909335605341073662,3909388385120825601,3909388385120432388,3909388381897634055,3981659314748141832,4629946733313405195,4629973121592471821,4629977519638982928,4629964329795465491,4629964325499449622,4629973125888487705,4629973128035971354,3909335605339500828,3909335602118275358,3909388385118859553,4630177648204591394,3765255604858532133,3765464512067809575,3765460114021298473,3765460118317052203,3765460114019463469,26861684241140236857648,4197726519855427890,4197862859297272116,4269924863460913461,4197862857149395255,4197862859296878905,4197726517707551035,4197726519855034685,4197854075283452222,4197832090420261183,4197832094176784704,4197862857148477762,4197862859295961412,4197726519854117190,4630212839019917639,4269924875272466760,4305962474826903881,4197788097068675402,4197788104585785675,4197814501453869388,4305953663701496141,4450068862515032398,4450068853925097807,543207871754576,543207871951185,4450033669553008978,543220756656467,310712679785004512639496536,310712679712929322119508317,310712679784986916157436258,4630177654647828835,3909531339078775140,30506576349909879917184437866738022,3441165780369027431,3333035391397409129,3333066177723904363,3333035376365023597,3333035391398719855,3333035376365941105,3405128181887938930,3909531336394420595,4630107283754332532,285334240503047353600979317,2900529283439800694,3333052994590617975,2900529272702120314,2900384137167253885,2900458903957942656,3441156977833554305,4017564951967117698,4017564950893375875,3909478559836287364,3296966987800654214,2468265085220172167,2468130931916419466,3333066177722986892,3909456565845635469,3693384924576100751,3693384937729438096,393660597940625,402469310050706,3333057393710477715,402469307429268,309520136673969680592417173,287759176700890805498818966,309519841453954130643530135,4089701713528893848,508035310170521,3765460118316265883,3765460118314430877,302267467199971058545209758,37783183744840985620895,2972668238117613984,3044796200899719585,2972668251002778019,3044796222643253668,3044796222644826533,3044796213784883623,2972595670350180777,4215745300034662827,288967807336567059718386092,3333066159469375918,3333035373143798191,252695900208876776013214130,252695900208841591641125301,3044734633616617911,3188920201175380409,3044734620731453883,3188920201173807549,3188920188288905663,3188920188289823169,3765464516362777027,3765442532841107908,3765464516363563462,3765464512065974728,3765398552374161865,4305900887143363018,3765464516360942028,4305953672291430861,4017688111767105998,4305962468384453071,3765398553447903696,4017666091199181266,4017666099254407636,4017666099252244950,4017630919443558871,4017630924275397080,4522139652303303129,3188933395314913755,3441156982128521692,3188933382428439006,3188933382429356512,3441165778221543905,3441152570391802339,3441152570390688229,3441152553747689959,35274102256442300445160,3441134978205757930,3441134978204643820,3441134961561645550,4305949251964776944,4305958076243522033,4305958061211136498,4305826106662466035,4305896488559981044,4305896475406643702,4305949273708048887,1584734937823747352389596230139,2436561007091750084027724607999]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2093148557540830873860468783476987231466858423267402425465292504045039145708621198627595420946961648088917995489303272079840578951299543196671555476758030783841533228681642381294205721089509119269685441219764263878760096790000787312874338764481292350786284167355271482974139485099448099475296068482734175724598267542464957905374619323685646475779642225595850206611150864660855089406200063208633373160082961969701877635275017715537106320396406472394215647650756067387402757672661365290155421761007905737751712192138593265565553012236060485977558208311186364115828843345237323433179999875899088314577175169905862431741401865968776075132907907667172365983992681688090280136724584003799151578150340876507060721929449070799077422824195681387021851232459485348542965513946646120051262987936493789759963950185842512503193419053295051706445996238231931911271097975245899231585647408907734403133289151788903542030330768975659447252638321985501177765313699224277410685150985017720654917285986689694841533564945308750447062755696012422070689616996775632172974102060270964278309395968794669032587510873272236833548942371549559199333300932890087092229674897363879932619912906803316827735651482521892841757418510341161845093518138691313883237593015787691259634117828970812162929713147375487501240113156559625966533360670329420848598499010713907288502814748795971264832851714069792047080351985562829022463008039357575718505549224515768672484401955927291246961787207274211499681086149632724109698268770877844864852269953589314701763622430830421917388134124311472698187959632303399066197392880791410574137424888901271907455740806782088917160142145608831559125616181246762045849776571155606444069106275481086203230186371789689164621604178579146769176063917639326303341046863645484747450176037523364329501723945369966759100681231909840066579866519054813592203018512155331472114773702751290681513504377943222365035143680428206046686450621771960703615925684770063410718962335911230497743682297737394013199565091697154014552248122465669661723559373399308206548140528298803450568385005147928560639639664199476812718967801123677196138318351241494135342773922815341588375322667714149705541401311454814151841906602837094018993220039399004242290401484987787190988070641837004343740099205043218556506814379859520663268175734731618669728694708446994469806774524882228697508427770732091007663276330077930065302495411051218321643272712545745259121550741124773973398301271555980027494304736533020198765685715528909657621844107601700172346942422386996571616296227877241338266593162864832872059046469937884003900919773193402462185593324000337574052968929257555504960653695118420420173926549997063975954583860180444543699813182655608341397397438108860680069925349564339118568223215549455183281650551969473264601437599313378733261711649088387023276581494219486410756259575613159725556487975842818096748436476739122327319685722722258671438768951187611413486276537726277819970653291397810606926510633347733147627441883489592448110606081663451248285151209476678367672791938230968689702145608517669509014781471268367138406066941715251495921768728453268085567944614709258407007479985923683134528408423744990659154980647057973882857851620607791945425041914727794226695518256942354352352256668590773227740896736145655434563145469855484167823927778342418843410261034628443682085330679598441814704073442266743542093803230133243411804380934646183635517295602468090793391259670724336197873098563994916806180049464252581301832429351359363379298780673694694258902616920739596108472011283704516609623363553152450767504407138614189989555331567163596298691739668850550240220637460881960133976034148758060995615485394992677343092711146104597056958139123288552711247030171107969717948026720931418802834429885767566909740683959415092553317900208806873780579141680791303039554351688050012051369305448103121444659395043326)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [33945288105411482235393,297427630913880183925649923,288960574339203587943444999,2139411874859382312565744087561,2535586537648440792181857595916,227302258882196275537261071,261155132968157723046752784,34388009956585591943698,19797097653767791632988659221410324,20284826289905448847676945359843862,227299897410698060177748506,227304324917506126621848093,261153657138559822728278561,309521022027578026697699875,297429992673582371053253158,170155463524823686767427400600671007274,222468621639056406016045613,2139341748600753815682359767601,261155132806010540784628277,2139339328978659500904604512825,27303343091059478245947,280502668286327467560153663,166828499292906827820227497280958902848,24352170440183073256002,17526062023222714032383129681834564,1733309505859761724858858746439,16949764288381195541269676174256161663643824716,2416724939404651450613618487886,261149820359863701973774930,261156904197888751336829525,14929438187508089520926071361909336,2535596211121753634608466637403,1393962747637560196879402538445858148463198,10927887883476370813238584864613917918199919201,733358141779463616120333406169638323623381687871877731,295009779653006064391696997,5296681772117854871501299889856832479737082875308499153512,19960307770096206695849335431410282,47610958836590701668622892357706813225742493678289301782278764,11017771450274985278380590287806336818268254831,80425758533430589018134332803845337716,261146278386880552751477367,4017487970315481721,8519570758177059402889998526485767942967243386,32470161141624292913788,295010370038774063212278399,19797810808792143845019493331153538,261158969818808070590870147,170159033932141251440337205470414123654,162183503628755323419111549355014140556,287757109908769475543446159,20771623968550035493797628031808145,2535603468218824695829374120594,20771663611648611601989458031817364,3114405127674107891738775794462490356199019506434728276633,193440528647535644902175390,295010368723722972020093601,32468071220708540953253,288967954964510066754925222,124239058494181967479366782519505194269547197772457,170161143768267149908631502665356948141,2367204931050850553443844567726,35273904049691459269295,2416681420877915379708755620528,2900529283439997618,3441027209422123700,210371393944979154694845113,295010370146974803480031931,20771544684763355480449786313716419,30506893262559936956520422124040901,3723985993964926170235758457542,269604626044585372315235015,2139382852079269301783479726795,309517774391616823043764942,2079954477524385385892320916177,28272923431335051363271794818513276006033264361507721253095791032193397459,20771663609228546569633141534503637,2535603468218752640433017270998,34536322565486465266392,34536232504485276037850,11419342826653051267887532238575831983011672803,297429992673586770173768422,5811872652083314830362024350791573508345744706206689800948,34977260795473318556406,1290433157317732867077861960576318361449208,34977260769088261108474,261147459050506075830661884,4522067079435596543,34684058707055683252995,3441134961561645828,309520136169463166354862853,4017487970315481863,2900529283439997705,2900529274312995595,4449939106989617932,265990098719082874792456977,37928235323162301870870,20771623995146403237001125813039897,20771663582629964478425108410544923,309521021757291681923478300,2535603467923100116571523134239,2535603467923172352289665987361,2198842661361722366229431202597,20771604179638571621174652308566824,146231956085829648354565614148709724970,309517479477901026290971439,309517479982480116350464816,35273453658931121894194,309516888839801699788665653,51427314098049576071511873532581330313799132926984255308968760,646588792738165876218186992039690897713823861894296379,24351954225629182440252,19797969277208054009418049148826431,5296681761887254169086577664127033088637125934884579324738,3441027209422123844,2416724952243531265129094722373,33945288105411483808583,3441027209422123849,5296681761887254169090566402799687226142699401322487231334,332092513104743,127329927444877301917978456181699458996384489069119271797983599099646842272700149655024621,8544921954313379266836916918197600919956896644667811202831720613785503241034976259566841255572474,8544950486745377623324413112869820860107646705156664833939590437353204417298681763553323390743551]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 217552225454686133578995591752056314226058480817350522443240689890799204768836405287615428303644324531483693329594788862207514052550174809269416825733690204947353584947235804668607824107113700177466447630746716701778992377118725828552612358093784548722971249124588177913329100666438505212022164879903706208554759690699653355990440244216990658319451475126160138243821332060645600786439386891871624221028897132937269207726296368423459661064670801602042743717448422052908467025894918024057088003513204890204225974101108039459744684166645251149364985029223341186997809692590732933472427183410383270063115406029403786199659953875512086302761732218157692819549043006641544744780807093689116520843654026868814068977277002942491660724480019203658091436976909386719543023313479924365769468903721258423833420837255885786130915522577660348111105201412750867458675958607887987388465795101707671787398753752895098822586853212581427711360618027228185789884018621971302519816106930451998096023318299777443894830997689318576028633833537506982900941787954794216631246021767663803143060549943027943001083698321159722006765902620319908261215627020715009991512927031163734646779696986215512322869023158054181123903597232061204039562361946166718114815804832401764752324890967019057225804123088230983637270578530457002478897117908433271793649255821765311792262947671960829266999187118903778898768141566896885245619424347256084155649865410656097083947350753157012142376169918073035221268497634051717975912070178513905383563789201275472898196503802979860845903288530120717466349438646655098295646205395813120956510073023656665130860002365158965497759814032787073719025190570648349630620913927633877124379416473787871560136940398757693057132121995909317220328145082642268058506407797058811440763276455844478657133192332563440219116070085500192461602738295719702905281266841054613047139266162443350418507623512179217017252604786323721728328588408626895529422976407847481238958115056363546001402628190344543943916320694080224281413132783685862616703518384876879939745661302926965300572430143136736871837730325278592125719615879426354158670878192386663364841926106037979072378044981287992996333330036245277738498606551564484062641430323173241299726060645458769177142431889436748889727592699380291125668576806662298701273767105732974824799540378411540467222636051183377391076809161535819644989433362740265882956304356235554252819627690294933676968047987501995151278278660430527133149126495590722487843355901200428659176590823265584473283577055754569598575618985388431531901415764752384366640279135528047043287743483071166943013928545865123982418105539365918058667918444648709182885809158998513124674170625604692195196913973405618669087065330971569124413654521382673718999711679939325937614363352380600478977482940743655642998971582078731441514730935286053234498443758490838784170209924020797160410849073620614671505662849542858982154265610613576002010524807181385087552547679263661698797126812615081942116241924321003872244620668117467073956532156530609133673500100266770429768546885019698146461339245157404502475707527575887837561748435801813342918836401228356648730704699818922022196691482011022411765570445271435982568623537745935938028149266229368830)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [83085188219319142924822189584050435130,287123064924724094276169424281807762493,233958488471912458624851263858265601124,29856974723800044570442618959869029,281706577618392367849550958,10385831768338971542009828029903985,500954137036009880975372774069854810977398,285332469507463889959433501,170160332115287353573304142090535875871,3723878399419406515654096598370,2297877871589615669211180840355,48701656424907702416816,28558900509164714133691718383449521,199944919295826933116352974556965623831197971435409976695011804638055290254834,3367337155829680722555200910836,2069153403604909313644324564816467725268469,10392827904353099017723255372770022425522779647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 130756506662657053735410751489842886568743712885175076344254643176448470990800490798355378009989248205053975667720086214300150546124250847213654498938785188029804008793094608328264865409507140204660353193059284482169254918211244514892040495520221069588213851518472035605877796445113028779963615673525217825324116488004890988904799910346231795231711966067567717192967415488550090614010745590467887829299593137198179310028118239351624171541870837448818922942111446685069756124312073451124596327203355802744539790002468411922679795613182360029021021699035751982710857172762601802768384692755342945774645458319068072404379239380190815523728281634854761928413505394725526802607975923980481759623451624421358022126577511000239123246584286250174768826063597343191381136471328792507414165988404880572667459463942250048761852291101838608606962511369862397598583634609006375732607031349253094918874098518489702649738551679269898925279477012948595347810563287204021863416891929490633215107592208689006396277000853684159233200923837660877222513565449158435621819639385921450484193728417820821486846499651228654441300205005166132859291982605835324732716416462597796887624800809522683175180146276339402315599078165501346975211787023041302905622643819914289842440606561365471557541443070824225840099490613710464785056345191893356279333083558907569843626853412700550176149165495235143261554657095585799157298115547066550495234860097637151232545859051097300587393949611138832977668724483842218808925900454836711148144593962113911532783106376094716833058585432475863726041883655545441040293399035700077929529252841281668685907803342826853081997174338197137354710867384170272870315175065342303360423637207067641581087418182048849162462398938953389931040161828162464206662667034971900158786542803884552431994491535607367017625318530657641575538312524946161680432007506785376682863092239670761321247929414308411812784686544110340753365474194865099743948843189939466392313812049997167591430807122074243935943978475381569762089697975990687047842457918680164549609696736516229767348521610860239265325256294230935106758587973069101106400652584622022320815136270686238527426671534643662687019406395748301672399027138780053980681218132310605470969928641176069144486997735959213656162999423546334867434988195475727473215995487189016041311378322428590948645770758140855245440501329389985313463136490881536657133850712740010045670297540516024393375743142589564527894206407211232844748176786287828044065464537262209867584951854586446061330752212054899030837798812141018898572523952388076677113396601757262199888009788121455338518114517625714914448753720726600873132033240366506645212387232425249674250179194102366670277017756410238567403808490637510498871227264104497686872576891028619438104911112271763036095840307030646583452057518227084118589823461419447702188762218584)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93546721076488264604156801840809511795058824623621,36454964027177931060745,696981374021505145368362236227499430131211,5026872751303197073908429165965479269606749762046709085710,3783433712218764044866278077967,413474916154993170077890066,1143478891396376797341141047287441841197302122817795603,1916587937562055419905010845448511697204757,227302996751809671010334233,4215789310565004826,3723878398829110705291095979547,10304583310654611597380836070143516,309521022117588448206272031,295012730825764712262678048,20771663611646397596335467165922849,253228318989209752806616308317693294119,68697178672112576322855961288889438056367640950319,2535528504486444589916928030256,1465880603761299216141966259762,85080734153315734698410127704976275002,122302606976210525231227183333777126973,3763492480381300654491941320255,227304324917462142935250497,4305947072536491586,42186385556473070173827333283284398372606139573728039564128157827869062723,20771663611646398244932978344474180,2535586537500866839592181184069,2416686253778423729694073828935,15254204377536866687000707178313292,4209121874843481996410426242637,696982703330590957036026642619962600994383,113022580307,85080409446566175342656931329540634196,696978713942881193163225410263440180164182,2476175091301586310109243389527,166173459780890634394043350048433976922,3733781915305984538622388876892,278081128271184132114953822,1290435816017202520108163290028941621212770,48258592220999225587300,2535528505667036210634339333733,99064264295,128988983101170572015581946255177935021575626864240,250273620558495683493508722,20771524928510009045533165497103987,309521906696472113339315828,6277850114117960733676976444306396600495555366996237366904,26122913731888301880954,302263924560206647998690940,1624356273226471383263620118142,2297853678904484611162687846017,25312216875894822427979768284375969354058924579575522595583618,295009779274655323624322691,261155132914114527249053317,297427630913871382464181895,2069039090078490595482028491952406785701515,25914941313970941530505212972313594252410183183502240949352079,27155877354625513436819,33913100087572523981766689873868437,85080733846266708632088552369308710558,3486233806575802344279947097759,282921554708838226303334048,9679176833416923408444497949905246373416679078,80427056746302973590760540080161863341,27747218061667197400750,2367161405736433252528250468016,30506011840789780536712614140753586,309521317247553995839911604,658863765047480833564429114803056401856182,4197832094177277624,1290506929471498934744806764433229389149882,309521907597321788165469884,204716121522546432317279392719275898560,225986365603534355321372511958849992387,8251945478917522665645625362517447894324885191,29075095441968912053960,170160007675944926353579140730567702224,154870071730134526129472186684343236314,309521317193286483294435053,696982703574088814630376479980386853074670,1007320886820101421965167302425823148816125,46605715324571296369258422532349051757723563554734150817462017,3451284598550832662899657643839048045126795309752072276139831835375362,34643504541972847946087474830391043,1393960087964307098277453822588628918384392,620406644737736504136027858384835154280189443741317650007160567574,34536322565486463104792,170161468227340440968850270882579363610,3773395996563116707419159279388,170159196122080137613480484889288029983,30830530401702795198805484865238817,1862147413749195516107245573085619169277731,74901993253,11151712076953426178616785884384918095436232489,3050424500902124420003460167466,11419310161540560920952526444180803385414956844,1143432118660357444349727765742275932859284320897414957,696978715322273232442685178436080498784047,309512756895317926462076720,680631866995914133150873128832839021377341,691536856232048346562072438830242864871232,30830520495764186554722439661008706,268409573888082134455531331,36454765969963087640389,162184964378315543928678748691175356231,170160332115212391907878313500628924241,28964152526570973050110250131797842,10304662541237633958188501883729752,2179035620733156281831045216090,4060590835221856577763650647899,3050430553942991833956418369373,30507051718885703751330304679917409,4129915477421837873158001604451,866419994670948,82956433254,298631539093010370434971495,34388009956583444461417,10142403245063541571758180453594988,3486193907448872413047189714797,261155132914114519732598639,2139382847946568092348486039410,2416724948111604731999782221684,2535523668783436422144662124405,170160088815503791401106830765908244346,2535586541190810320817108825979,309519841021538180491884412,1257898213499503969488221255550,2535569614457565370476894107519,2179025949326851566374631716737,455783925712684010339972994,20771524916418241695876078283929477,1393934830117289168279579051821067371820937,1938453072505124126963317885601132298516362,1938453072505124126963317885601134714435467,83968790560857883665128205353010952274606923972343530946836373,253902587453694885521001182204386031511,277816521605200270749173371189756311448,3367337155829680722554127005593,9342829212264654658836209840592815138541645832548680087470,2535523668635592042461983684532,139219004098505126590474146291579996385255122319298,10223522983585053952924259036182473,114739297513915163111393139788377184343267873044429,2307751163739633055309863335886,2535598623364970281461831841743,295012731672595384574818256,30830520495764186554687263879346129,16770879150734375209708127220447683603405223897,1393918878164177233952524055261262671427546,680645826161727565198400144518654738708445,386162717893146562079539433428611731823671681873360890,46806754390216295101076080760635141328133332707615426419210237,2535522459857346516771054303230,2367165033251005223845533333503]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 54862941580606566450554032342387771906479479804871647122452688746146504083896620537688695002664713170087385359968843878661317460322834869386099839525308866861196507964121748887564199551927685400984090200226748376043856704242378760920844496555036880499572673857969178270991178014194802243906919805769823110732474012082264563498162127217533267085223467827951698771680867617240609749785819244759897378193658501750789046915787995750700629552312090741589780584028647069011195446763607140656529860311622779127768222672969136592522806989181241398925386588311395673877381597014032615299397095055398420528491474047753384193563387273175800418943673357032289856592537042657114845618900015196872623406766103744125730677257322215798058621093978967110508712578939052865395602930270640779742599021913639466036965765389481920288111647123424400086560393485682606577745949951790018147680681502957775806435180688589113369905758212035378630329016090215765171827975047583074296767092573509835278986345223926130538331144181459971118404159614644138222160073470847699430055439122473999759522559084756659823471114117010087361131080260306514775937828145458255515090508656735532025735682665432946112076902639206180544692236497121538986664085491099661892227987232467258609184648894082602920598725598662516387810186179403888950989266523197120773527841808992123894565341201713376445151733338167074890697177833391503483332568399205089999697257094904997709016753108477368000678122817400298401113976264123583519154524570330447822892306776063335066932223719934803423174435044561688107637830304859139686589722086105719337070131611091314467664925496290204538630289707386636765249491642682130523910790899249818969716082551492856886836620111811302409077133060221065688049838808402210059844342794055084417611640669255255198757396638761152018370700523794810721598735123286494326054556883195478524513552296926594048435650031336862230225501496866788409948408481180559820755045264019759900512278399889142329708984295202037730379450742665100880568145069144307085271992420206683996395788201549738607141651482992111307546088490162195086760582156231990086111547755590501711002960613656293636058028227776745290991067339467537611008825786761224472399171946285307986212283009616571087338686062238522361058547692324488482260381050219797973597161861634208954155449846477477906360920425333157981832740854637325429113198130748002590981790362020358562056268304044396707218448790899784967028845600559239633574618252974200157912139769446796524353535433139807488598429665157432332032062485369796318286181070988942557535780074565672431173217682210579834984939499017797772916754423636744732647888066353004864128348299015526047189618872760478028277882731372425109535359484135420190430419554820005436316577243691315319324946767467557108630258331860001435190447525917163445313996199986741836031469640628661568141588449443227971630654049729907097979183378792460077230143906451262497777342684808610692323689296681625511045762497458583179085483178755529799204336400905628960873525867602847296699766752106277517063914996277478413758340084157282622543142795156676703444298589034577896645230926947516345199344169335273438331155999313102744121935545653238837469262641369437616458236286644137715351334537429241510085041258090634575153113661865845249830457956967498404360761906177340499504956043339131589669274068369533)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [170159196122078928687156436324649285634,170159196300359219305725800727160961117,766327065371738895783216684536228307538451617077016673,2416681425307079708164027463795,37782931523471180511349,25914941316964096883758901484180782524734783113771762116081882,205712376908203901535707691946640654984857334389180481741713979619,1645345900436419469358906988351422049773229242434670676338215070094097825387034856,23041728506159402168703226862942441,196317581409065954365492212303975258472725744346930635111282530046669760903519,253228318989209752806562236530835995006,1072658424582349537143467203701044407613871,170159196122080137612975870623984695728,205712376908203901535707691946640654984857334389180470746597702073,5321207687448906177893742829492310643805828902481054939587,7242840362845359678589683355188222211898284416387911256076882308619905513973087378218613848816127]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1368026053599270281581513520754461123133092813134773717231945735414112923882948494485946326545936048181014353249811811803517214989120285983623560350329707419243638137856576502777218563458884951085218135332874997709573623479905793010779736389446297755891798166343481927157512181679594219338146191848180414422145254969022275479902758418852577493759546531577891531357034674671941399374712988680615148708703590552102108655189269110030792775168778543582429633672903951838608926237227125783627331386192457551370612172994094897356675563299874571516826284816001166993213436533346184702053791746040902876122910141644682012779581742531096535240761824517941450261733704464729408541303257203841871958525513972751418003142098120669644085637409012722637583931879246525092347028761871966275510672520250432166642620095077807275193580898288509287114196072845796976029261949320049515184280046072627137678302856100620624243556989469847979715540943647195418599711151315170467348093576178231905766184092131552794205814153181865984800186696209791752415834243842853668035356940625210483656448906159693201540374546710319909374442132698287988941323895764593724527751929665155256534189889845591090923697062954164763302716811399900228838462205525752288514745705345902475710685116809797383069755332663482631776642168543635014843174916806199204391364553610440784425472079445818680837007854923061217630292147406555699017942238049733142095496494334667564935965435596314419734080764691876494919934615139899815968100482082944447863869608318036473600853659658756382596155301022197537099274315391460323815555475183296823899701566299539503569333489477729247733029862837500109315636932464066172004373571319327148263211481358721990347318489325060494783060889686030531552216960437425359425990990562914805391864299084372729672763016109301588861346680193264739329165544336911828855887313306350385840674652560618175692678807117874826321486949722622064434836870422995993254660626967480142907666397909731815822661122731236676269420326655244767948302790673711323079527299929887745180417081211103450366933988552085882627346388930864963461986268398635501746713218560248211609917703273075581032163064602160288707044703552593113333269036369026254064606830121526176813590743882239501887611564474864378064030051673749946592058247840986989943413343669781455776895789879804610753179323219864448802958717642720822576027944018968661410466971440039642588811893512916435989705511393385515046332998692888914301025027439829697893069965290472149483920905049459715834006812212885935320864295738742171918084727519251486568984635045931043999884644897247376534290031812554054812610337679960413993080469858184562832982057199218749657633876247081171413017450862279908691117716433187269882545158261073406343881977437185805200647015123180511727273117607145069350073638963961556358831325140140113307512633223341834841306545962865)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [9679220397535906300379796911529086679696292366,696981374021416008849682349984063517506064,23041778062447780691442246074546708,1267796893830737765706001857065,5709671415983845652111005345344592256787331638,2535530924109403565029295929911,1328605927468720335677978780196831289588290,18824235340775347997534425465764425,265995558306801545015474772,19797771170528532677318195191364261,19797771156016109621097509833816743,137396409470041825716845828321281601306563267214027,696981374021534855929305049270319038741198,18824215495042599661584784279747314,1039986664816525633057812422813783778245383,2297877869816926798284115688200,1685195792033912517932152667371885921489201229430219097865688784714561,85080734133473633892297085828121541446,2139382852374705366970240088970,553780513980172237312594242393046687964986855264271267,261155132445660990427249602,2139382853850444910459190262734,261158970233154638063090640,1685195791632006358387362059173191734093430131962260177872256468401134,20320426440743051796548344573004437766920656275556983005157726703382051839]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1427919466098605901362659652569378289584604304411735376227013387384211388109827528739668245032823598097684617680361255181972418646154544108328126089978176304976824604777887499794804318815843233369695343929365258617834332815431936687864638094765402524460090742490162892005206537381856781150739426506078172943959345346835699183920200331020925046897270924881715002352764644219206573938866230853180761539102297465541412392386401270596434950754360857080710340312835727634910325370646651696721116089149206022757984645670863058797781645815590285227003546594949264608413062931442244802037219479502677339258465118411765323149436378314444242229702711719121898749487793121501374121848384421979118449658384095652885611409783420737511534572676325569363438425241668654377373893867519281460823037127184721631576476567299467025788293858439662435841060402092723321999810752312851729437596437626137949836342760212425136901559949449641792865515523795725837829035727494003833514105355108175184026837339136989708887765989097482802845469580056965112363588347360495214925511783198776838905620189924791450045907035814682585758314429010899371077587852523117094632539664624454561502480199872708363579128193154349476489286647570660754080720596015131228888740366327492545672227006949218447734736660651339584878248141723135893219167402513681807323858375930463090128811131386195085788455357251619250237395784087028283657038749806752013279188055306673465032378493973613023888318386804091306539668852840432958424012302757416814675484143020490645216409689516901388257909667454003257111088980722983611442910326494695322326453547549337710712236462992339515948240260813634605551361636797113164423302978414301362545200369602779868683237304747042749370234932829851302779486692607145419531861557723984307767333795464587690799771382632691204732684236600434194262098012205075443414111911503474791540692127873123969152092919206437470282990331381237739452749711268762761929882939796638841644601624907790284642343806205842718810862522215110324135559358628856147942352271300395115694965095416429421738215182197650473592606695308422014038767297229220958120461749064752639281772382786666100283836585594256650056129088886285640928388801024662204318990118342431011605298470436384130860638929942882687744370246471473108846866924230294230620501580568917091762421701731427722946852989794663920375696576248647032222567225373643553872791302410885049197110774920398453257776764589353780364829817579141011801140834157016899237097345894855451302304912756852016934744894378807811379678491242247555618188793010194340014485584273459988437840778694011495984286549711404576350308216284577076393230247165615812840508272800234809557725940008539544107386496436716827927794056967953922082292874584533973283142284640105761984292226116080259512527103671235472367628759934155142894505915115908524091158620097598840131166572962700)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [205712376908203898977455378520772355032766846780207687394148891667,2535567196014909728527961308267,205706953467784596231421202664977151174578387407203844513392114897,1328617233046934563349871148308126406163671,3112604450384708250652791075708475533404033599107676781464261644281233226814602503,42388365009856058952984241292279078079973869370648,5174360963117194696409209141979780315047673114,20771326816993160454655685795003728,1951196625802976387225718537637,20771009826961372596789650607881650,277818063226809448945831058095985016244,680641837828663489052670360903226650934716,2480520800733085676698998232315695255763516920838628520377698681503192,2925359920741071233311003981251519161878529803810547966315908250615261,222551726343815964885940687128267123312290570907563558070305051675533269679601,83086648552810605845092713786143030773,10884026935249244222181235541014421693529505273,401549718731688520065220535184501063685275877547054574065301339647]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 19609101417571623771283855485300274202975963470334158049874034552087246323942273086100275253550702673286453920854444479992945943086060926828860173694807486800825145562475803320570981978761896761034785294411219729899228684761157119073338144095383737201445403750176054281382987058814148537926191028154625390775799932839765430315467686899744738780349264863860108255170773603494122430102309195557610101613714060943901446248611567428294893745630291490836953238025742473287721688265688915404353555494208607815613455927767679914380266464025876033110298587418889985963094943267043186402692143982313075628961612045937810571501445989286480724636522034360466889361622539791519223943275209839164221331402839750764797041773720992748549477154515777160855562014019726806487618173352238283552233197223685454639060640293264724063347644492633277993214346535132727021049277398823701062959021874491040337995320868995727836983914627430449044434715854982512718537183392246883324660098492785470920357849939531198658493519789073223689911343179950993241292018588749552719260578987536370710078447411407759722212806370429068411570736402457890440144905356888482256467135620360752652231506570323676273295162428917686827861481151712032092831791385412254467620648880518300653674224647414086935284770125833469055701892530419369771057064259042467130312377741840790366598990920927109193340532243964540573543045609234301643520127106501075897876597131999805570973782876492056473399866980608504032049303624616380664899737235929762902193538596076332995798388557367644683637758985897621937009771183369311878723630925778072421468600175697016996752950907977851152783461605878974431620192145679941211587436816176023833768579431076340511593068975635683369157544859862861011399960075316878017950776027373329824485359768164106821443518664347127646293940420006414828055527178516150411877018399004504589120364077993307221364666973817016820694041295458739437029097404269008763923034818754429555334331152313538404167837218006147812920579522313236478452428501092859651965524676262239247613752538062158979167861798187660238864859911727069113184002780258151353762364616141517837929258779758952657743271298382708823907707407499401206403804122815783214908897486249431159338244364058317054587748992736738246255710979431147873134569606132855872025003639891561344777753214626397600938498083589317736124539590391866645295679104489707179063840893756781422268141814959947797131498863049343827500304241357614871356523406887664072056224540183719030561433980797334798709991412331249143381190002797340987372767096141828505274125828084354581766736796446373532687836667345833874744344014488028372388656715004500004768990684130993355782424883646538381584873076669743572974248378287080836896390944347282199802069838991631037362316664778524333252143114926227980887674438)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [205707355226815589632844309889233788899633964895852116166538575441,83085918346450797260202215567088696924,22286134879614078041808,2139382853850444818098602655442,295012141034357510748782371,2139382852079053137811956055885,261145687928841642823139150,205706953320656044842236111195046393128536496936932122734222262143,166464933038597927283446501218020089237052654419028882826240482439394788261793,309521316328595364503633839,3763491271455481050865130684336,252563461552855428174528744739916136370,2925359920339165055802165774721800372817754583203790369692675404349403,3763488851832612105955277455326,196317691890924103933285338800257900609448453265824008974945956366041101778943]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 32323926419979561105992512579837782895789552387909412283945580799057129855791687132889877065208080709100405336489209375579816393343681345563156732007418962734348168591401477679794104134866559796443136675305610314961591297673166792825710968415327697031181664770619941125405236439558277711388199313092978382861092132433555752092378894999699854558417358150175884224680161783507702071741095614460924764343312436521482422889610452061913057333308585140809528583577449398560276276678210199816293640298863690209011249679496255246805390251451217656274495636860835534276073459096693368897456799522981291062527764551654140948438296423695381962009952325257913120917276778582604188366440631282884072848847245949878284291993588046302778777739346952398974628656086003726054650739981831913382260237575704770590969434479086264860534138537844477060444781768261506948043822342812993311829771937717531193821474247270828329829924775750957051912432930246299542942950610883837607108299728308219943148360683712947790723182121907090961606398134356316119170045673676801791949190910482865788120380798515632447604477563138830519414866069768212356963008238762259181949031611687485878306330126214733903908920635612341949185340154677205343555065014651219056375767601829741699904210922548659408582266861359834911890725963513366283191511657911564577541725752593808370848040742739235320054001704345512105509267073326361043914192388995412302890230829327975159108342479420953792252826443141823631798502925951084643257592872592749254809298350766879562309579709898380392060397075515666572223211842996018351335210264886143882130845073379359497017538103500875287241227975925718157576545574144766250161095724808971411847104395712763152218951338697244481914592722935257527604465399159532846065413436125542075964807309470863145202530135829691990891550397461118608070103533053979621410999751274549675644935127269883418792545026855944691515436995375964844058880303631317399861674724672081299181753149464311291181883346032960589117752166762478322554579964514024098338475826527762500772959407316618523440639958881684381635253995592730473279302013730010345406362374108319903173219871705383041289712606712849795650539875587947326775308833836839744635082534220891395146584866628574397811476009917315791827300951050215819461701563447212473915830718836224947468064471957110745361361842970402271323906226325102284001329283589410275021064300100386167253356242158596739078346897276553245015053970350063710853935092395694015222068904765853723533595483863919709445453258836595486436793585943023137111924643360889863639512086389572355874239597312637172158318090509733127997726953186094687374800399431067964364238315281106122896355097894621103396647059271510164607495511782853789602426056723262860207366753097295548609599571192196778068014090522395390131478409430177584)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [128621779008934883503606801112842560816592601235624,25110712075273203222001682149712491226124677507095871990415564,34977260815278487683278,9813013979027140080838837617218980195957784797,2535567191292615268062612570338,649561119864279467172018040828397332505784355327361271,3549230175824265464,2178996933336257329013024506125,151275232597508201802004494266165632487639888118043,91515125654945579092689136348552975213463517460985989697782120265815203177902052890263874,1393918876865766283916965900167154133549467,60155536407654348574038542859864851270232459944535147183285461723004435973192824390193227975941570993,170161468227340441263691931287270998451,2535528505667036179848013300201,196324096657614032242325933205352556843435492235349825083645841768991380619769,196324096657614032242178798664364063482361294384640415707062744213380988551674,11419342833296432482528501250383640086296084991]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 783116907838547505329740032877012474080578210273422706674786665733707508031747143695816352079600634099263743172441568071773345870078083943215740512977504069490967750481758733332517765880410365499384377571878919212481270888643427258923908127572056133676234908203417592151187721845371197496005249609022716259723357209232086375406814674058673407183174138193669914668628186208000633263588776598415901697428890415639519492367109163905358899139436212579879006021061687174481794152939708580544814842404659281537105660932695344618457515591292777023381985089809880821207322688716260727441620539614880233262050114739105520618709586169022251494417507919013230341862972102708471242736442066403468937600625679015228234999339269173152898895824411545598133754674883719166058013538203838134111179841451101369238499251851847556454993502343233430927281168866344322604057112856198964025641111998643983268435404070597698235226571539820739023419207133433747000346229024080259437474501276278829696136356088952092353943389616006699124606992854474343394753657093318415320337966488248249421159498798142582752786433070906350834570833195117050369169625642364533348231227515901151082087767872044786087370120321078168278038073737845857675035623292153183411694829349025772046422398574920990734811076135693540223359926751356727332273038764657080138272721053596245308550601005353184619507441608877760107233600171967547156090608777303728556137937579309885794049792971033036862552839133524400656621238756331894431810018523774963801081655702550466629066945236393145417535489680699803236809149508108383522973202381388881120308327488732568338415570284102753354192414168432769944028000016709643474994239873385365661005803681661607102518201987630553168712969850313929283881454759453641330389399172239747696818742999881042232509390084069916375306271277904703932344896965085156389430726760832539682368549514429491063001720012234289387429902745300400865401833435213461853039770367603422718631264175078840564545772286028540549188321104818108094423195759836671042152145240173757642237275109486357399856445180445438834610377536654132669769059186749216988539155730567944204524198004505071826741866662781152233437296150961819234974695801188569451921767424371816897923267977888468512644951723826538562955865575293497829506609049082755794256810665399737636164913643628408610420227232546675992940779719705478271931874144098442467190042063051512695019193207946816896299519882818712262673701027379840975877564633098649257009569998220526771146563151820971794251234351984038880867269337955899800566734311349720172206389263504590023475731633125885053933655084479967255232862383944372946227963384283283327635296840352135503344527314017221391257267717280874849693506196080209330931149585324688794569766624568876930802301961825895757985804264777646128433)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1822400080781674364909269041668,84216563009641213871482308355615242195572003736360517188242137834679916324420582988672212314951402019,14389284859933859988498954991209296499800720536267091893468989326825848479184140255833,2565165311656255426297193710172,652577296544666476773467933829741529648101934502560400,5174322840856977451371709639765039052998984339,288967807336604443114193556,117381641005026242127486057603246871151109356647327519118284442397365775199697616016392886,1248234944433847843519226348236185547711002528199623357,64531239586227236585969876191531735448687597478017074340324956310721601562186095800894710345495626443,1043072340946792506056011168992215566208348326989688537801873756350143459530611211749493457630,315251525775164704922296785961839940971408136634298158326620362829705015869340638366949814087150025809617202758959867,696962762476675873783705716455694924301055,85080409585220295445897991634620662531,84415795537805400529972387965500179211,309519841453883744719454989,1897351102822829369303867863920083766092770559221540860460577196657863307274666783,23965343830275150420187841633833503843061681443437550745491042248998142815,20320439876286356179847166190274048929656073639103278162018273136230941544,1043053935130373091674912010553592523991652122003280171582198927374061494021314146949681791936,91515186363362935489174573371553453160661914321418366983914193767225821945198957278938067,23965343830275150420205802392830072641749216077268009326590348918001910763,196324096725017191325461523613393856534209573108938329520777539859086699545587,1630548940558137089893220769653599028511302208615988444315545433549382836012860413,1203318877138083159346071160960265768027135]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 8628235298656414674761594938370180713008328876396346663572043766392722717215543431602513792195025621990137709550201178208088859261591892821776014637934998690626606932397303520178719288839605676126746658299811146272431633558250460394650173176240169780187242482454008062138400355011251021387898346701266528945201883738729791819739866868246629726669008171819696256306561861659544159404485510408292503631415400313638414038091730018336131956828037036231523359473302079983909718928226254533683154259748586715644609081756256656164741688924082823526628190657702879447834282243882072468931984777183962461845955262128449065031424376036025872022350148966793883638433960891218468799472242576663486204621686279160174408191576424551844675493565594143889089641939320248776068683155685696290665213000172220037221907990503560464213345243094998100016176031981643835414013974898034408404969006191704626463740199508884511415641577276857250416359734348220453124203977035360288024415376509482640892419696783990984721016801488270862782679735839328694335311320760285496232797355277604196091007975337609003760768657894821464783561916018991188293272093858080486175393309588456652621573385863869926971374043263960675869655352680593840003441831904283499008403375868040840707728078720922611143197533826595117475572780337999620724456287201576575990171428498012344138176041427869635289281091557557545067735568170734510029095177840707729493342584342075848329023175515180213597893776040103977182359389484238536004124147168214193180535630109462788157943178826103759982741435291818502980911055699269062518025242144183924553638850450919841157492567719312326757057821106716876579997710816345379784243138817879948477537989007947086531764843690448058110231985266603924571137178050367082004222196831785496819864596564880893800296384689938684441710871651094371308281637556303561529795731191540938707473497487951769370695317138421153511940357871939325813109496627080102290472813904547096919427971076085448627535304640976131526322549483949112871424651284687438657908666301685533926807103089619829447657305562787887674711673362861525122816678932746487554551711814266187601744506822627818875270948423902366557116603774555937305657176500337781907940672835203462335587129645650207102287938497432910420965367446465387011948934436514539701232938500954807060414882429865187862505867827845490330298938991918980727946324487895027012226620193473349969329841599919601724818163055907628438620464771716265769221621652153165391981696609266912372444681718740046253219558906280899912990776153497268039011516806608761025999375055576603951940720496697605649719268996811386402231310624395754460506747351970474491122268240674946993655109034243578861713829641164397415445733235705832375505750108393634652885903403720795961162858341923933293967588273024417238564356717506639452220056)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6277850114117916709369285306512331933640334888129493648395,100623813674019250074278353085471159631227516356237618246634047721912904216085543390964681748611482685,9479216637087235373051298033011964723679616468287622568991743138463249245689789999237384127005762,188763438184444053616819042146467857476,199037973627797162985646990011865873765383173659079269282668319616546891777145,7376714400536061446143735680182889708646704861356909344213012754781820121942482212852141234734212,749692406688669166622692394409967563504879006157303127869212298474089945449377843135562007724,24795396738501280449765,2925457010531634572776835735501921584124456918108504703099073428866364,1862084285050087471287615636797,29075095441981796959550,162183422479377574523268365508885366101,34536232504480978453847,10571228424747354662625285058721382733783385436,500954136062493837708127184733071045346654,11419272047920569433566986417855326960575530338,2535567194687464722361937249636,24296304145440145869631840078861143863711871388960477791233528120742823298,138256263751080854946814046342690129288,23964494550817521242004155280382303602619731914005705384299080702612358583,30108635527666307745208,20771366446794585816978292242793919,766334008263079154976102724429464922250454769005512135,5983569058787383071969188845670426263829824788212698629582,85080409535697858171204295729114793424,16876708012936655694028344369104339,23964494547525105835878692918127001971189854744431489546192650688505464278,32468539656637070853593,170159033842985382125251057384955495905,20771663601974991489778396503754210,1393962747394131663924301275388825364809189,309520136421534974927128038,3289459087116088877920214898801633294366719688776396847172799278401018,19797810774933069437214484898399743]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 25876159668057889615212626508340570941104922169801692264035139305892934881023780455922260796235382683820685470692225507063391649087115713510703917144519503197081649551459231946868220995516049616580486565746605548132388172802658739461939616570953299937546183009693251006620356861251823435021182323223136836953308371288440630165385771312654233440671061299989475966750093503929287337994845707209776432163507618587367465835060724116262391192160684321116999395752222157048973439513297309680202432823965493503863429026068198249550110115622772121150860224987243026204676193066762580779072430132880095898439689276075511755730377800468100794428695474683089802629044905706716623991786822435229105005104795255639867100071418769665922190964590988935468560234830646637486266120288888465006168980260895753023853987650340509823239929785025858587037758056255262399719092673200498665241456279165054597162667286252855722673334079370469113493372321259545050995168855044715052015359331985272562589069534707020787209274181691060047378476987477294688729258668563709860455857419615569095604681018675675968666572713508420964818497790417943185582265055030450918735855764785543931729381831226432946430194382248858453122071377389391844441087282496018375621526140134417116603238604028470434821238125020412361936663397990389108570708353948797817572049606482777907052511321694874583341737281521616681395769190627941655038974533165081024966532396447829704210015201683622907227482187265531462411744729456850430061544743176415618107806787094758009305557812024774167311436719367498097387977017929428259587704626759209753769281828559697885760269930586264700050117702519067552145565022199242716355539975056232501978244365168502626632029135359894286033007268200802204495570176583204943267817330169273031170749584835513797393332574722071090515580936819545493802485445628185178681745455395563029865540238415774200955828136861744593642816983990336966612227163920954785141219119485157146009705875767381904508718011899647823527949026122228457939718634958729317012237922053581804963499258895833584578534081710988404844264643132352138881594753233307817849784525961668703994434362449015875857395670313747541267354788018475664987211445572163471614147628531714734036989971802165913015439170541163887247553110352200505606230016545234528558518157600415233682516969259247119910679292909036056829860666819189149742295006298695915104145747419245574703804211077585078463912685451038570969850028166984186159559523987310122588274300093282166023769252859960515735936923113448939351284314695077042909509605511928160510423990791841590227713936488019597879855470001704880382033850959722945070489940826137590423593616073042075516104045737010777857621247189439206174779094633328243269994624086670671235880349402373527186693447122288722777433985618170359534419833586745959729139701)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28272842538325991771505211942726576618840955038828984740208045425699898996,2925353338320935770977997154877737915578770130801853093386154588391073,85080409535697858466352200908467619491,15254035992299359008612283017774756,9679198616804344637321052174959916000106956457,2347417236038132338854605047469,2925353338320935788942044753176094745080738775399126512003022539867954,2925361571267309942826390747289333257795167919428297955466999209543544,37045277922313553987449,20771604178434959040322799882225533,23964494550817521242004158568984033160761699248819844076618390901560068011,84415795379338193840325076679113230254,2925465238054421178807046510347834370876981831787832870998390171912143,3289470592188559809804231553159710990785222798096368339729462671329260,1897359244122159518176342824899331574027963300815926082578843002500723733441431551]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 479787684472146838223354852103439934726434394301792350205519814189205108470455623289550136407118050925574008507168369279571388417730783026345456229682799486221903725779020059855270725316511808079212093015749538805801394528111998425216775971818917231887853800232779753797944865758122738220462213634454787296230891206877996260770564542249841445827900671598206549175401209789997224134887066913374717015826094909538272964456876434643341212223903748298691223646676911935881563983636237129294500804764198574342382483723310608110711905030212911987442548625910794478553813543605936822414836496027138803954983917688544575761365728277824060988837373744154054401642434112665250554545292883570077169693478086675504990716993150490312584319528053653517017351744887398373618061958682571064329984917556204718057250883466287294500118185791088317397756984065350798139946963139809615445444219051736300987117984482568638245917881671068275767637112260952239982014556025338535234568071913531367182206707690508050905917129821237755909603833929645326545000414074471318853463692403889476173487162789888868676953611609842949446927170630686782827173880543606193759713834105488906355921052636120629941148931387553842004565994934916609650261554400409679778793982126868565060192816834934563357610184827126638782768742880548317092483544356971068174025932941601032918254261879807304804833925735057412137754259791391690675151261987343341404211698780022513103251123875605189741565956303461130108005858321947978744009049713198162740676673963206127150027102540045318942546027298295995896314419061257973232898182545235702652354018538102280316590937288359822007306652122783024980415954025669017214574872228150865913579785634207370878168276995265238070883485932574771795778192166617115662834715145787730292328249414619500694437359825382232330649300959926983633578066802329391616265308299335074621124606969423494283725657973151889615657525508548326887265437764320477804537426705240341718897985503722139956763401445572563323849386354988341366836750909568837969635700890148235994073867147734805606448820660907630865785914604618069973068944111725659533248345489206205430458309275212760162217348652598267134837607757711529439614153940013968980707389941671075402986643849025989947195705969881594039824196211019256344563534153509155956789106946809912323371973824368313671988953710506133676386206042057966251808672359206642322841230579645389511114367734838528640024069248676802590365889571278277337483338295004075235666091365076539268192648187443599177098481876282731740603617002697638920649368895367799959971896719021425231169989983771810054602593806934402430746936486561213801632369387075933347592556791186123124362132533299897889959644175178641939637022381130022550303111579840709853415109084036)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [357098796181754854855712543316048601491178546418497034822220924943,1198462580962195445604309551123,261155132878006552507336731,36454045292853947484188,2416720112407803767952223389828,2535528505666423584736447842542,1698675764965581660320647968418344719928280059576257045495940322052353,1698675764965581660320647968385676947765244581034731787483007743576390,4129908222390964493297386670408,766339124098781596247067486010572951063016194295220568,19797969265108021131307258585827676,2535528505666423584736448104798,113996200891172831636205637349283086914704863112750940240668487405303438133730,43390417077198601492582861859755037173704431410711341538888163,24295845816467750113448625330781846294177333830743934204636198076047051247,43391839304896254496895422452864889275929018712271799578282489,1393962746095918775819412863085142107507196,12176925639837066842551769256282121133173262847]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 808039235410047449845302809456744015704195327213701832486748911185059416948254378329400100078563397786155018997448051973492937278914568333862157839262423639045655314499664009031631513271754839177516232763794864375830886539141893680661763673088510759179751125896795673309873892976591413497349786657524601691034665905567752852829488221543978193687569412075769183112442949324775361348932722225512162870951293564535602806941388269140138595025939828394096690873510918153956888040361996793028990381796293684443222579139572856461259126870962120506758703460017722387523538939968948002473822985699356924624479248028064532987607070456679317722706279218079542918585250448121163477981968998141752356179743572615836459280435286914894407290270831336443285163071474165047017860717829552116364588324159083177462184829036495139251722096914527410634970278975776983748864797640776014175266876629305437494259432675541420865619440474431616344697001749776742312603387907076975293011258487981020346892150552526245212995891580451617213811327647771639907920585539711493282742893227633874773244581579925848992139743206793384195012889483238093545042131310757565387996130551272108705295682995779456086725074166835053747301669149498077710384988241983025472406045500829176395475465794543374272727377896147237004373268259977435345221357581048543622165271627177670193741155697112491297748163594865020429972128765038601810612792670726575068720884558502260860270668098464735855260356657880503977214490272013440127917107721839011203871268731379850344254026947712823239399912221092619637791757841675444400631451716799475532820987689240571760405383407651195596691358556827311606031812322285841740193846056952447403008588162520337445638327640194837500075798094075174644544257429738769915335963350486404429602925859369751405409398573045542105430926212261095140103256046323514538440555077823445623735133254337492294197181715941096278711969321694041317136134433046834474036189730000712237001015773942197942264549240396905544271926096182941591318057372829551455515848985359521346156200771006335102783982265079170462410633836955817269947712351606140366570415132132212822879443300587997636125919911415902690592218842215195359675643298666217346140531353827155777196404367959368604673402695799060584659408611429695417655964770805413070332941470229164918483279764865666074301578005894271490113735958819280642639008673994909733258551870695534230415558517903066432247453486900030668290157257207742899727268018112649337582208442223690205823275147202122165652874125326272702825759624153633742337696419601991204526592750152440976531162042144238998323016989097450628807488684986855535395926459058248555584565617718094734190847038578235731319269141926393992336038672250064335718072961179111236287321217710936494872323070731938584010949092406787121073)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [207357881465525105019610347703329705537749582645841267257497504354,102314928117172765154336683786472114406683960822372,309521021829408666232441490,170158709324407545182366215014141840021,199124935091353256626017903440215326104482414675721173480297876376,20771534851374907582130056791608219,251482546378110280455736220,1128483881385618805554069287883048730539691548084816811,696978715322243508581787191930305257687982,1239202857891776882236440837191648024096758029384567732,261146277720231247856028597,13363075159521460622516012275872469311353088202510648880551204833399557060,1495597204609294518602984868837,13363290839094998768467651994938604439462342252329324092899398575238302699,15254885853956009137859212679921256947897879533,2608873595274019860382656258755642120058021865086855201093840239503262520844241912,3289475547785945247880258702895107056613509368982698125299436575706111]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 282432181074360409164073476750436198556217453680966276454258681071060012752972092232408027876891460759738394034917522313022620615552643949303544092887656875410916787147492615827247676204542686643517968045018009396818550139674780652591953276265059119003455842196475305945015180653266621619873531680677258293344395708793469049770429848686426163523244079839599545584873341208221533169824635931110050609354282927371000963879556905570451799504747474522464304313163797343910363743332197111126927202495579179836831556213802471146247170150776528546796406722572740765613694021499588097720672807177760755870796926639958475597364279478007132169325220987688591567573764311410080843103589997106004620616713078992653169976359574841167862516077109655086825913738533024929710458416356308535210354252230003579648148303331490424417999718827261779333467305303693311745554275524897344870242165426120062728844337277951892167517693892671579992740495511664046131255012411207122203595927065983519342225399374092567431260075372483092492033817642546162814123025728851626054115365158738120249338429459804968428939084757366235198229683445835077611072714847473802658225888645864525553500975898593011549153962141160617519064829598647360385376485460189912437905197280533721115517405990451362810871718163791413006151906303929929371904705127668087184052581575900024488603044967408750480038806647794045267474399220987887098397904512275580028779142773129725036320397514190191504013955090878392508045874511945001449874537038960065960107405370188663713847622305161709754486360261670995911696773163800123628436572473585441862089917950944218552447091823720925685984333617531648533803423982926153747612835522460958196510146574189452393731950658870754386538964549042942498548778442038802531579273336019062805602210716659864404573182125091431767086806529256091110277387652586666578422995147892000362851761624108604803644869829834596911945652805779427585470338498437782488248901064741439324086887643786269360446956959717428441612861874898676674024535253032795625205945635913029739205059203765336220115421383665102918103127650778517290433538163550390967070429491819419969235848550749889310329176634805480990078315813654053118238280266331858541318227232742035979227968474186735861549683448117144537920543795276565928801391896387277995743667620137947894112646894399428669328162489064048298809998736723548222346771620474712813864322386222353181812800183932735553551807081997848166756982448708399379105334109916209470931421811669504966777393711400597296210226048400368745865227196116440981078340433093260521207584142293710173381511778981884004365361779013635212257994695319633210192130412914504857836597098031806410397298556464405028501729641065333472251684717193960980759379264602981594872430733482722609688707904779850946647251015330455099841)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [30108635492477640690786,309521022099644417903316210,17525824338742845138919611322617098,2060145019929677868381021687130,24307243053143708084230701103541909924863576010204475572768142,261146278368793577884634511,309521022099644417903709585,170160981271278016495393566037111688599,24297058999258632782508075757674238228728888728495793698615622400687099292,303476393019532904718552477,3060328028448395935784543341982,19797810808778860243693994664283554,13113934057109544579666521973300305810640310053052222923358214084849021536632114925055]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 569861906736569608241487191028181041062214861982749051502739898185394491358581332768120540080862407306474765423307964023524070488961758485879537043014412644692317113688020295646073358183146142148734053361927473660867963259886132628716145083181225960283844795085824157491791978082328095282090699384799983820533603548877152822122178579686317403142052385760892924491757120152811088520697676761722774566516419426475207492298171071628311973390120432166750770967592614939973205738255540133138106686992348051146206847405078549152326763509286849228118577202172138060947836517178986307229087131237306229293578290390585956047730329508621198725047188657493581132356492630390969424262602071774624689249556182195301359744434555348846980669120561428417474935061082872389127842149358625442100159127679105540052180434538029598851204028018151654892439198628569785326792739471428224667880600173165348178548752721478910724025046809653171588645548583235580995241675296812645244701713049121420533926626221729247594762644569857448097644071470390074593530504962697604383353386413768777304343123473411786944020944266434326027972131300806968959445538155975631357956596778104475270246805468804288705478221868701235557078528335460085895112888118738186063584099628951343432046699246340577973119150699312611090858017808818486089298562741923233632524664061949792748180145211906346094681731398034413029155285533049019596157384928054780793577902225100529711671025516248687489647999759563610026932962974317500257871986023011831434812631121583069227346360046802326062358233169558066904709460993406941603478992195453632098822504465841074864754755757719916338387716394629587350862956104931870947575750773639219277233883347344386427921423157047726049753932897697942946224249170736391336755437291043953922868287208806516537064476034781595343570033022203923285884208444563698423271271449761658171341496202834902359738055200803125600325686676454164682499471119061339569583023625899314672847221921569262733663692959748386198796912377491514018970457375123916824659334574469503566001198840555927700792762407144623138930322536926629122184492003495103663416814973033553759247344876273839676636731143571213987896162773527363361266326267199099487460669408330375596350321432849097319496679737271439012566517796455663749604515349503307170084861164185909606290594080951347572117031603599977838469599162403676659838047748628921325425749920992626533560780812538236142930159607376901419403602423138943334571816255467121997895787317873319456715600541948699712590677679056738039279514459548233362845058310933478937690577861211397571684686216721351780729400939348782266360901330422400907395326490485078632249887164801539479073898687384651040694472780021240754665740598910655275450895797560161044321628311717485551723795201828)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [157987321158341069619742004900883228484037156833558306697112604193,1267260669127329226012917790809354810858987848397238334981381772430911,766339125258518418349693129643087976816876020432391767,146230008974524626888741065815195405925,262354613243984933541957306,227087112492926790832093518484703510815948184665708885506464876501979239698160,14328813534109672792105881679328373648674039865372113904284726634118086526430097854205,357100002022884023081284540733254229681858102554791262069954596646,157531368160346592946352485884074413868,3114369201040011551603569665193554176559269297451048783662,3451274720099974765563664097388725221947512111600036538825186543685441,199028034789523613018076238985415684202994631863400066658899536439233738854306,127329563120331348764318742926304462306072489879761760186310623338310891127534797663129507,24295657052411050866931022897839973785081033911583921508526506431289118702,3925366764892414055451831862556268916120113139,4697577942203478236608777502754995839106558473283738854704907969280360454017947853519228993365652088520069119]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2827355121841808691935003418813696014829233047747741121364853606297853828720711860833274702329367274687594146023867129662639613649337325876316344082552233752362499677325253444552409381003724082499991170372195420764938467945997203652117544504992444569938258744520165345137142287111813442992052766308327699518854716832048685139298067388018789451774807446810986976885756024495641705691362770571436437065171011487902686496751076813382385244578218682204742384754845963280279800955842457403437229232993632425085183904239651248314634496578782439772475485073466349449378613514228629049040468835509130605838142126700538260290657543675607467695593484756791349895388907193679012913037888252853127189448871298422688112706810177046254233324433301924595881152520365294472094602541372972506777703430810327884139438071415180465600661229211222697008692819080666636669233886338015390602491295998455196663444242858392709161747179842000483123560493469574319956734842578191758429762093440611838789584467977739196452224293448377757846717690512087812403877485935398727950088952968076433658730536963987636379382584444239358944273247743861254908540567905923132945027062754572464924408402414107137444915612881134608435656472885889645225898131669811408631572399761096168069409424630951468609234075143461613645891101479461381753840267681729450183169967323674750022132500209015443393782055808612731461883578951465623845644875460767143348474540424182927348225120572287082009675455137198357166390289290086861077869955522246885253429782661214689772378487330587439318781672998620662979483500600563088203416045797595908083527052375554478818733291015123881819754885260805063231238784234240451119088316895673406023592872970915904905864935837153005103563051134390798743213366013313634447261420162727920973304619824098311512521528705212188234490795151401233705016368986442409095486681826320884964711458821997394850394015027491981091586228217394932495132096036139657452683748074254232456868217655370820475357269744696878740406981388686087796754828777671445063640674799139894916588136987897615999114540958499798781141898604854087836263456186165912760080904372915355359260666100519505504923767126107126949595311737588117946958533007880054871256218041120765329249885971324758058085878369577742030286133528547163390866367162123993595093254560225911662022032706642238724040200757705841962106913574025834721173644417903445526201848643641645815093777860269252251023142567819457073755369580402847152307265633547925917341927342354630394373113120649274161172411546697111569732301180171469458939801746332121812247949448432599197994688946263064148341845449655326872315978235844566646103868017341493101651135510809844962642559120159194685174570124882601671608658525926336280454956572513545729105546110617092999068672459693751708222256)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771663611645807696890254180503756,17525953113521151155734453689274644,113022128405,18883655505289572864963375377580005694513732734639815646138771,10884032354509186571883305230816346892091707798,2965778449986021039453951627053656408503002046139207085390736551727528,24297072479231564451650464252975252019755164771847398211305239719645958631,573435084041626296884171136678388825331422795374708374545596743229246263548888051871437231119443809161727]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 709404444761337670235995844286168095903908955898972967549077019246833738208641908425741826809258746676656996135107916893497948982699013760292503115424788224301093761825373749646563751375400587715832380508610615752367514979603764312666424781214116262837226431743105647057545575785535558609804524090750328706920162720348296157873676776047612698813669244111561080611866157690512768450669561379346989787021547566253990164534856495455646811227070808605988946759544064124203121640206027657349755208151861769649719668725307153859197282652433556930511410385365896704609695930300410661055386836812691207163888208066586477687306591937778732602931782829350469846274048981321328963275614057263986157302656116705654140252893815934823860934323095251073810167519790427219504763682265746094647909004844010836791450005550200664024538723034917364212435570058206788083936943108122989780343508992007091922138391437982900864589797619194549630099276397929177868675439355011507782885396090412822324794587839266943887824856293882467348265717697362861681108314871392196593322176570442897366615094913941800566878255001884453893270901978252008340313224052851391284420740037924795166003305803614556475038926662907831738912925853717044148673457711990835042017734388616063098064420006110606051497972862384336629474335517915317686939555623281518050049333459272709421071756276968497310740478634387111166049528493901767567904406496501076812886324943701902655996147839130800563817902753330516814758114522104834663606704293257210816293034014588646879510973783130496458190979443791673170757009983529537084812668726551817793217713389771300880129034446529330520607347046169413008270304313398073781151890152767214340222317563242959042780180716291862095962065985009293337629958228517044055960527314403250080413798642628849851766939709908897690047774594315755217118935194935400482256297580670942494287890540961842471008727000433423176068130260250740846755475338714266376658701567200043761253535433636372693324825077027720011369805438673118956175354270679576668060330843658576699679566123181492252795836778159348114766743910912263724171980614317787096085814140306641684082059790335162791327556592890608137345021396615579447634607553522678394529415469202716423112180535096513366408596275359375288163476469696805778619692727754440157187252259742239207682396847866123645447669226209198322996380167529330182865130588025332285573001927645379767492020140661543533004266071267114355609203619266280613220005130689507676205565909524400737349740781596110625685844004757939719752049002290014766077093567535122870482700067806179244598371641120574217535535057001919868749679096308873772724320528979127240147756263004632195848547586815552468075150413915044071086085218800326779184078291926930132383744278582458797728328237322364187994324763439556199304)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [184315394075462402246623180797199171559637791885018954710160396923,362029886266152654799359885181165189133251806898703592884388647562,34536322565478410048208,20771623931068611458121400266478290,357093372594189036672894944965720974582825057776544840361764344809,355447868036867830630740008450935787113320863436169273430994211828,93547256490385645141558626007173070038988283761654,4165733059464245469287853943264037062669428399096045233396781423416319]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2045415725059466543470416622899070581109448389283507976757054051857064888793280476648321366157711714512783284038576740838987304644176395375559108295052080965806094418787204296276198117588438365476826485795851347920441361115126542676490222251942509703095246815168853253953344839464527774284993550604133273863999855904525770266539676823138894569482404127373505785133151245412927228308911196069148763799361582955099979859256353161388160683380772865864123029703871614665626535868338608151836022571735215313056358248915223322615569517611575744205499436961796417851825767460690896160673248356661636406046674347796768329894916367259936325920649540004746749606607225414627086298122851039852480436938414475143329933437898455927508518782888265097094370811471580521765880903472392927937753407563373314165465557527483366520323857434879316911655974585288529461698871190535340722081084524431792194807366461833640493958849095846692733673545514823072303267153745268652729494534215285494482566329029373150967734193963256007568369811704952543251633066327631941580107147224540057957306335135969623648923922694035828826683613290581779322885196041320086751139971792448189125001811346948102929252192520865787478726249872047934322976515715517996166717047928558381260974047307210498523368045672817610403322455352493383919107846745206343797537814858020360842814734398904380011100372652300888413466292218026360245845467280183928993725529721601391338577223152980533530144033288055995337517954503984516535150986051069063708160940174386021016677571972553602815933351374311161020932364345511799700469851176797592155653918821552633141272832044827079258615089912039919936258248842206773291608173679660571889583081855580778783922372963155850633633084220284440489099077332097908508145028367253026351137634363890784274797191009699624465040050013305119291670671446438962295161578429051748765431640152636886990505069738524549736217036466472235474603364560064811366322193956500358843731395130369099140846911982359376807054905813741467942660329804952750044779841701640584502162678820516979811284482531443986711713733886993478369072538945168514318537338258899146187449344900783237084363612718787873072847735718801229282050052502143317008325503206476904463760196635047522400568535591978841136422302319156259618044888626360668374798557409868669382414702748916542539663506139518912014314755614470807319409541505216772711231166552999821987054523943807122536834574488381828830700867411852726454818790289982402217122856127876108004102565234830255247135125718607884404284521643616458596800070163390108575290672429017869715115135873229319875394094146309461997216039255490593947528820882828351126541777240861057832529333677361951265814099204097405142588884077490091928863352181200546231205933053068369448787961016354391057)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [170161143213603510025399855116448650366,28558890605644399886687116330554521,28558890605644399886687116330325146,11419342833299028947884925535744638070156743934,2305133726480166658524456881825561715255729239733938836890,1238086332150018887148714644892,3828773203368001313029646342892361545147334965964725186659186515662245,43591235283890913397784131601132875866963290123607848862406087,23965667440151165026762926750354006194285658071032342226764243171512473057,3451261556666706539575729228149665193286046035091312937110448536245734,5709649618637826517262840260381927740719912430,2416721324433108794108999128565,20771524945436446331783037396211190,454574999820965605759800823,9679182277933820459042289680607281324504307199]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 7077887985795831663894239619753982468857894862198136678567170821655547940466068760731594712904197621802243560186345767016125938861902915488892108097148260165249015246478489113050812875866308803403764491913404598365297888018554597949287099591895310399550304391906264319747853196111962454061734231128558037010596534089566041822423625471868900900311563625613709252108890407831193737378337240525610198296149339189291197034466037337482088272024178342545633494580307783201980407303861897030320811957622104247632553929366616221545213043917224952360013683298903465072512576281737092078702547915449344428659116081927041582486134186452472537162682120888477934957701141577929948742546290513895026369187882467586557084053801092797882324692742519450700755984000576935544001147835179033079694615636719709539124437762671440305215115420884962735817758953013497957375385618890045959434182141391430379573484025474076671321416143260523414122144867680195891867631906520768140214487686137693338988089358495690633204648797799030116492204168177109456637847448642730851301063994995774473456062336320106206119537229647884586108533540357217158975040639756877322802521708024964792145851055912558679346414097566983319807643986287946382709101063747434241441153995505059478080718343204658081812747740788112147082935406365737651576566612946673556779332720005473241358682670387046797579918496771600608232804583836762046656525654808034586076081109387631759902943531513271367662586468277047578270624390020977167897239773078667595146576804497187635667493809113488832593932057378561058339271789154229519168201237875668336850936799182001720291388422448174000835605234204303446026973887946762817033567389971279851941034996330048557311420522159748588797372375097785599641009204902590668783135061443926200317673234182420015593684338188533240916222673569844064390661538490301630887815676560259398405759946155475765054327172842142438779173703875876366155609850061324466319533624545425214508118808251762472318593062886982130663898229591137986592961155043290076672289503534263309154094849846557693104322372809792294189178995973927488723068921291640440814334166956006735683610116206924983930963225254355946488881125495249639893064048464882470595166171697208942532011850833816036772940925884552014747653157405563836050003455847484460051412925818011129562497025243512141879706128058114415467483494475421844767854232829323281159403832254007696379422075943352242004896999336777538005775536997218329253829713123286820648537016069304065048857394940750855117341257388240336341083828973976712450706828250531885206606395209507357047440013911550117649823767821927741988139771844093404830863500656885751489213225584260762081355666985285740661753593987229661527659045319207243981435949223982425717035694419239167891735724532)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [14442541524448822082642351305315922,213351479155282400882130539420792575578,3733781915305984538622387312220,115802802014907082300572161958318814730153143446683581436098685171858269165163,696982701302320283691474797996245011945069,280501931785632422989289123,93547256446837478030520227552928802510721870943917,3783299521305050712449117705933,3065353294455849480625847827983400325740205493711706838811,28272734672196785504313600822974703550071981833646613292330115341463213853,613532320290623,696978713618273499355357021874203723978560,2925353339526310970616330276067538596082679172321580988358945595873120,115805893997272091785805849741245864520694233569091202447076219829627646007153,85080896432359708217188662077546977141,3169357431523880574146397099953,196316145562746381923020081442142127979868970434605445659962121512270371641337,113090691770473909667318717306979184491496347690567595013182841499791212566523,680639843986550953718021332371100838549503]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 9046674167369598176569561589996981081166645496803334594293114959858798549004993964577051775935915598970544504405815705044203781253672360416728353402156906635030188756535404580533714806801055919059102298253444558295519123926056754021130418031519406564375708589873157839492652798791021828434760428734800753012291686281367658344228667987902631911416052541335308785770379375162899199829580128046643846554441279437036204720389987944603748811845721228969747971706162800071948279153021253567786714303584472617824658388891344436573025918601736935254147527560921210275847659482700877874094603718248610781990993187459853742203419508115858204498640867579065752109896817462865300878436550333960059178882088403873088777605000841886112256035654434188587725561972437179344884252276589528626327730070496066572963803572217900314603740528409240006413764114724158555599622205207084139256463878673778089828183020457576980069059524712548777392138576837874694813826652121514775572714663206921928482184709704720743993254261508034658440587793412691686621137606787676069419102417418717154369134763260746320469151401869919720292578780312112023778183137995693143026769189230028106242548726962661384636404498095896679569989066157605325306963170155007681758142731330233278180465128365107733696845770953197211946701902213176972299881791264564590147772380869516649829598558601898133342912788874407877670010132754612190620305206972135360439598506918953782902994263209691335820710685220585058124044676954393642045969827466186968427328233876020019540434027825141587274263810530013835833472559516824598881971959768531193760119016527063218835418665669842515621404625293388807887837054131494645678098749238205834734282778257090058468997666273395933785731634234430727765708317175311719300308945731065684253098497515760849997990067505110648043366929668650427742578777519068785088408873182958760157888526442253340698753285861120799949607820114444651464795656194418249521613608524602788100871343248939127012336930093910148597100555058594495880028976808286992862450419706634451064137579830984798794145259278919325389915012761735662304366453363364889397138307316099821486672884009718095855023210802920235444526312423602294616679620701884698871376137717329324155502127559919659580150410454294662095443260738010791433184497822359576868229077332958308344456351242894677495394021045688761070444568162450452057045155419237673285323355692193623904812683642586541315363567531237167119726861377684640043980900468111998642870624534665570717136667147259110065783140090509509239120627821827013500365232703445231368836471511005318635870491306303655502657917933451204968357508231170766802277695757442194425980797813526383814893800398449587443521996645646577826563352990351221857067610890850239917660557373057724165858841510890452181514699266449917210561848504216970571896425)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [113090691770473909667318729286542864088046033660360096794685228682732772677635,170161143540459576129487290346199013386,421298585855539199796122311390145696216631839225586895236496906320,85080896363042316620249683705732290672,37783219778019406108785,121354519861785667244796431849554311283169707226544196002044740584393655055557050897684632,28640030164499559346984915500554396,28640030164499559346984915500554412,1685156299522630631476475596926179745001074118693171669770827584395636,357094577969388675006016167434173641527345119029697826085350300117,162183340755459025351315698696372279766,1535988791119917531573085356830865782834226136782559522298128851869704414164936091620769683937,3763491271455571158033459763683,31878207810898504997348,16771488995222497312867021495400051543255079401,7209477789118441018171723970884075585193587338056304554384621807344780278926404954281559495694847]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 24993870589375864726643186217535241002717467041777280266895427165177601636574283289822080058099292157756890467830467271757859097875841453882399849832732944687684023708590032775990747832746653452170112400896711480561517229069521436328489167059930179001961525243712482492264493410213333944046803889618313597272703327424797466869092606261813485263429878683331078457704942284095367221992232031233905177942637748237025875693254544260334849350936588081057403817075129650882307799565301115963809876667512907186943370473443332294699849789341217888957022115506163634510269613574905824643015295180964351116951880677027870871810762396708726254198869094686496189609413319971920711316415611879457663977289956161848680616271406184183197928991740319651396884839643522768568658745910970748943038884956600107641565229450659058254341752536765765372005304426008375873670809567612475679096082842520791034761496446354967292397840396777753242239803559929156149062356265211219434926781111602789012390696988935487378187602135216214457305408339762704255707721553926157435348935694498873339205768999103920397062804642474665921558624381987571865290118237515520177913645585195502394612486703359012553737005339131455939531000565387623639599595913447137913970856485818014097203188511749916812979607322006670137613887692472658040179895838980324807546804937270886593558841561021597589994371887220152025603377793512530465854457486190398468248045143151277715285262642242887748837019625358260075961238920526196081282017890436858714132137011417221356784023464503400115818780826834492959949881014489546003680391523047096204026735351930399205300700272803906136196993064144112078118763772303675452665375771919383629472968024177631369572304923464974694471420359874943412793132508411004135239573087108716757833874229927208544540365786625955861691862621080804583360268889163006811273933095963600841077210997346279888339471683527381317945741015176486276022631955739250040980523880093574311961304903528804635659916302821064052918663332850977096569519782662927561760545339250676071421454186506826651390767406171085641276582828061361254680224508897452164221046350856989643923407661852213313175938661113415176364932130427887548727813476982748491961940618446187441091444038740637903632969079795156654825777620260107332699660005717512860604587916847504135372039484035443678907604186786010216779259540899788450497422611424943609280436360156768452083274386941354097671007064335553718766219214589406188306276993747894527491131809739542064456058719590191241240600859547053905575431609332860376605150975592578182513304918800564586153806129017381890060778954681505000316880134161519337375043653210868453280337309250022087891937167082449711193209976293475815876049670873817190379412416185788782683052807247067423643368654855837517640984453078131822980941531329332532)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [14136461669588677475505654431009628545586101086937550745958559163309251117,265995560090341356329392777,164569741293785438578747002093917461863063761649072090677145393920,2297877862733449157974850951953,205708158695837719127759002638897395068933419391408478657278270307,2139339323665582940298316536681,261146278368855160199469999,164569339387607927913574293510102889021257420546245144718977686483,17525230079161642781551471453068244,70712140173985519512209261477692653002303788746071354915838943,355453894863757308898183939898472459611226877436206003357018119146,35000217314025561921613129500242815048143431023674642082060065437081740836791572916502843859277077497,7710863964907209675739310868511350694325589512597047474147261172465094318982422486015]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 43576951720538456736666007136115119418522436656892396389449023290683061315814084161105401986550169045612095140430309803384905093522131586361762724880448547925573663471775420603655947511697826628060651124288579624549166438435839400565505431374199420098288265564237705548112033194887998422010436255829621738827292771027071116686657026838270687800425068918723469521582720550905658002686678770885978153051198199059120900787936338104306289607088045921940728417259190948900284205599454306369317335593673223038749290738044595036371522514079349191208383696090430417934651253465676332587806558685071817132354748929395916746116178877858660121985988623961886884919600184382923574577610616064948985126565237422273586663100613224520418111963572184423349945220118842965639279075127495018198351011797491091292217047925535217181978300672849764504095602350800025783477594410114163812644247565295721779349629973417881921176732399051241984485384096593968134010138597515755017325723581756495186667452555993971480239287775979559636171757524846204370460405602973658815916872850741611895524568927399662247932195992386107961167519240189744460869731756468789715430691829885388394966409034548269948991709772488119635585586709586682370988125001511135739632203451734979778499481495546295610585256748434522201639989642952332752156542512988536242207681294381427407256835396676275379741690512924065579959153395818664620392681433790015787523101601275749703555479757897386722445081310286756120535423507940012602771065606803231046103012325935232635565417987966498889314088794708808182687118392204792196487835715221843759132026992743988339126589175408799749776889500132305659209232766040214100732972343035098789787704988683522498696093877649045449906234170117415426128609240216581891264627885354909059186757719613327804155994988746600602649400352686699080071451840524263782746863660206517342890209266074700681525893755984510302944673069306494667300981283622698106044926357050152479165593552590261663522410704812302890308009162446207050615960659593111389072750798473914044222473823725971537739825711204031156369921270199719794863038475234102023531419785981159262092189163989793153450517937376628269036654917559090047902831329276889308042287955149251585415106619013378799809749387220875496240170378227876345030624484092869848031682380216945177138249767719316858001592683036073582402082533229313599477529638106067862992344217616487984041969002946023759348237442586009388960166150417159472912325376080069476987639039361957833104125139869036491310700455084731657419719942000581186568067103910828690754327193001743774081920498874510478285278511390488968066349962875137691986546627578103235423871925699432053347455276098599798234622962107421856316246638500143893598136434069599617695772809134344236521968935748409008888269053438255938283780623428673018)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [20089030686963858387854819228581946091436187210995738702142484,838177044918550883725201525376507799056201604366228622,80427705743798627776626941007800327439,85080409565402373894641550811883789585,24307243053143707861152469720977497923056970069675569894809034,1303844281653461533178577994900300681283380315320745817763589073051376107908155377427369057756,4205713423299907514600863231111843644953032874521248708884214598586529066302051535773018439704063]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 6726009520072095753803562179621104729648833636045361823965630832471228671157101569455087722393485781798032157019873598793718521699548352304230623335130676855999636299892968107805931992779529996007461818138758265222617777112268545494219538846785188035123603621196297165758633458232610504112569264335616916904185958465906999307155643372859293992886427880105885848837558595994663698156453443995987155170453876358751898105266543640179796866033891512688869314811832067664712155142944958511644515111274493461696981320890731888876809134105402586403243452457765267795287620875317587264806902608068979889151380692940087245603628418701399217410163924448178822130655648794327596514264566001125979885391795115465844452829025570924631854410801677423594442462155255442414791622088393404438222360882553748985627216658117272621421177575108084609143719129185485261903124150940275000564146527869125828897377618911381915216118766593371053639270777229595594035084798355157096076335879746408218917262418379578014348231594272401485933267202355921360227573921232316182942835943977555855529974236507586957122404874850645070004266809010021197732449371308461157671624377738709096228381565933432054233901753838907515706759918726638719910590482073533194279819685396221873554370451782708616213154217956603205381474872069093004773053191656163028251278014210013769422881000443607879973769774518514545924639537074040684359213643859914965656877804174208969355447967234344616537846507597967737717386477403407409624396600266570749812384719574754721463491118058779594158543002023414044195611625691049561819013716690801019029604167871378936735967180343799771813931195243885526977878299884270320639389682335133640629948776913703370685051222931086021968821959765430087836559114958573881876039746270382386845889565114130703936625933700666575977684333173768824122434699255105399566221030174809191127314906560287658116798279400994696283455791616696973450813571662985490975939505327726020959457705369528065564577052985430869509538803992888152107220685543371369775850875467486534312805883347897001130775559999134533630753844553046234407425202492323991578578999696942130001348689073548661183257301478986155837959451674653425493647376827455541637661126052291939575649068734863795991353767658310372921419840993517229689885480304143728604949406761817094401391879806015373798793922402246301038543947405268531718911443329350195827764146926762727868158952655443440045337625629595425050851981872110938773200954703707087135106321881659355655802302001618360932359714217118940024331732907349958885306464944036439930169581603885974328721681825510785491992258706851096773089148812140042287686381430226387716804029165436814113792752552287306095995794059476849276206047877920903519726484162844000006387705087833119579025360133177900)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [170160981231625243708859417549986225735,225986365603516221433988216122044473018,19285561664834363250083838182411364790175085714104342284492546,236630168396481928782963299904695983879,170161468306616960515737064056525119240,11419342834629717435670828586998769538481217308,625316842494133569221887212822560339972663947012326915038783889263,207356073660225313655327284764593257317819938561532732709879832515,2305133726480032854053265698086712500946093349564902956996,25110712075273203088197210958528752376910367871205702954540997,18883655487324429140442464888760119301707336097477114036641734,18883655487323697943570783176654784134619673125165226491273159,22700305008884717585626841847187165752830050352748984763834312,2305133726479943596627292868243992203933065567035965202377,35557648378561055555562381321570837846678546619402664978571210,35557795498132978680892783722885444276360174018358394604380107,37966216429345125426337382876206909039464526850475184519012303,35556250742627785864923558509082076764703086329323233533386704,37966952048160117528897306450223033527849645617908882037956564,35555809362956640013024435749605420648927891996782885116993493,3163444975115520546455049927817593542149629335275470741462,2972677039846907863,21990050276291109511132,44195945689516805045586534636310109073364878577918624368058333,3289501857780220809195893522347833449939285578201536409411779182092254,32469494366986883981279,31879504871771583700960,31878297830102413664227,34241048387993196060644,37966216429345125203297259795911150538452634768561149864730597,44194155734725073687399972086982397512238411890623913920716774,37966976568088771383091808954358690615351732992698614691291111,37783165730425295495144,182568018140783022290427881,17710892081741086613482,41964343430781685031658394899145780928780186593240422586142393421072064491,454573966370951908428537836,454574557099107831360839661,454574852319145377717313518,411052636684676875802009583,178940503388830470720086000,20983681632855662235377108777066794632037215065388739684543485845826592757,411052636774753270959333366,28272518989348911035125301045193974186012700526191010828018728144619069434,413470488450011326329348091,295005646213127108222672892,302267466641313578116734973,297431761831604795537121278,411049685295701477432811519]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 26316186991390077133815941602254891404943523481600667672049504067290995870182457417425571777835757280292756552468917044320040045524437014971767521381727003984096056113313662164707110102732559667419007673018577582050751882047007740158976794364907354954022152062059510768183293899049171580953152105678077257903585353551177216651660785831373054330716648979907975721987655266283166078419260916720489661047986181988937247200895074605151676173128359048792810128488526307391526222695277989062630052318325266917515824121337927915918641004224674229213247938660773862224183117054894937330490303368420493550175890180852328670023320792154096166525253422707922879606025161647633771243691601049745913641657332150880565603527634283290615111942150638605156051453560557875374420389557742727747612266576917822245935689974207279254921110526712349522797385757008352645337701771172211810366775614845008615223724884138530395079933490478434100117582541786486989537027341491464291459648306319109387096222585457014229682336104390344302112730152452904916372174246336039865355521616394699735734104617088767182920680059735331415796442615144905105117529677346538639586677062985105743553279235746769276176359354301809894828047100858720154882855635834798469987045200846819087386485119136973057780010221633997837721411923284684339835486741686941324594998321963189634926050246943698110898764573927262510039335498527104271419458284724536684219199732551048123367165479267834580558702623482370505606582996204143842543443390982465845089145945556154096834397660784843423515598585718845595858993162951746478040452588642970920227496086092997939973501297696130398307940496450775248324859482193531061065718085150458117954745834700619495731834450159834283598079560120219345791018166796487960405592141067822234883284232116557326965419162063406991211612765846865769324607660803003216841851849602536302321416174836826316425200575370356897156538026994381160804721160116684160851730206251874114907608985158835372933887420353544479837813479996228750304112970109448458525962074697617658674096327706388781949879399407149666742427633140541970326969793709403516787542989502461708788757283074691282941777112072194155713516530953253130152836555209049269250024488039832246392025761185239220234388875031498195103410759247727710843708351951682970269329740386575926252816122300070469207371159931043296882412571291095668893685397756730471564698935913280371890067427725203137977051425670713853014259672595549042154322760433400113838083335339877443100505631245993428938285716648290050150748220306605353326768051103043210313559178737378104428322504843214262742907421183886574729332058872601852720054136454330600593944991460811268552135234386860414225467193570096126431223787889668321761515438428988575137204578606540766694510865446366732621290817012028475330667235837723745093584267327465896339108902826652429714351991219052585299402639122005842077873904287788475272267372932153632273532006702023650597312576226461912)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [261149819783396355015106560,222464193916022786269405185,309517478252862543549980674,3723985993964926137250409635843,30506893262559936794384235247722500,35338666918115885638829458204370038231180997763460268117986654972434079749,30506893262559937262784988800770054,2139411868069124898237791002631,2535603467923406563660082733064,1257898213499540007081870254089,3763488853161210035821708501002,2535598628087192530390775521291,3723878398533908750318340202508,3644646609242095470455102660621,1267801729533547841065360973838,27586226269962689858565980462702608,2139310312397661472357356462097,28558890605644399886687116061892626,3724005336777985952314422910995,27586226269960476249266131072344084,28884102429907475285752259675840534,30506893262560675132528142214422551,28559781940609966855596449542987800,30911660032861337989466492813598746,2608724319222741957140033083441350778318276989663877089227425375180333386339344411,35049202246809978369700637818118172,926438947315086980708749055003887142278669686093715784852707477538984066289917981,10385831803402543199727897004531742,2139398573427604529220867088415,80425758533430589018134332803845349409,85080734133484514815455886989712056354,9946829340583293572717979804469909083506303011,236627572248052661368698637317915697188,249922448552422044208484159472370606117,696978715322154381731119643679941677178918,30505942510102213245252578808979495,15879306736797751089067906475286580788673011752,8385886066379031834405316965822379625117540393,3289422874163997598117029874495549798956414183400412414487929240576075,3763488851832684163550657044557,855424878403663,9817686591979443722350208165142610,59621786596798494793811,4278468282136083506145896521812,4090301396164705704361229639765,114094039126,873017064448087,58588768928670759903321,3891376191272149082,32468593693245193642078,32765308862096431931488,285339111073832814094213218,261155133040171328833478756,222464193483615634893594726,1267729189557044255246621925480,1743171918268436964593495236714,2979411472317904168333220395097041064992158389608792283015726193860716,1267796893830773849479407362158,1198462580962231474401328521328,22798696191397717548096695399407730,9817716302540534145429395420536947,30830500677841897014081954002165877,9817855000187427831535869195477111,10385792160306032874743317551571065,2069039090078490595482028491952398464213114,696981374102783336584288512222968354365563,6557278314785376017656136010097965467556215259304404903232125479168488233834152878205,1203382021391119100291639982768276772774019,2047366044968989874670030739734571218854021,84413848238310518483601975983714885844,27666464563740470516304002161762517,1053679842546887887496870159783888872688395067130306779,2305133726479943580293074317413559908649788710828260876655,28558900509164714133658722028544368,295010369642650810051092852,26946116418575456062035252479520414233962608157669667996945210197013586310,115806004667866325881760623047478845214582326728865090766753565109294905582003,265991426019929860462764469,162183341349698050092445177477407367615,295005647204031172940554690,948681885613463775090606277356626319623610987322294458727619948029739809246437881,79292173474836072524073521332666227811653010645503]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1002040953902991139853728784397422559536301807169622071960799541488850745526773910439858675964598362352082085199726167148844666218081042337224716476614291401727944100253903228391908355172611079019701807622390481869995702341604291564597885077630570816097221569972809325798483709721048474475526626873757959657547584921448402126537758721058491250382232820462354119660530587329578192688098867810460955508718580772672221165389677188171768362284111457844657825221506849238604211172443528305418087872260850907164294013901392933445915544930677326673934413129002893191636177327655424633105886398788758077571858810163311175815729075934753595956094861424219955553317805700953417977758483107458499133865732605463534402457894063912855179573653509787176899245464002808676091010920178519218196657149531704063575197016778345665428059160948796581912815849323618476725868335754492747423536820686824555456940594709002594607521254813418107011492424650433593490253486250782257679322319634662623683676008446112404405179813655834776074005822072429576082300823174517086714519198697114182214672712797659714386584555899268898534306584051900030239337716030437388801713404246768315200986526340190908430589708726958483827181224382734301014029948860353719714500630410956046180091836986188678026961663572122474347487279238446740818453032441551735001615380145883382512205386520155722674595733557208901690128822608550743266779143708826873512288952377930820091837658877949704272211934303270824458527388633928853791178171509996905838361186462597817751696628414002675295227436695753024657916983674548643639695516363937052725718726059613959444680502686763479802102463301413962011925149113937585648514058411743174302855763961503111635338927640438816843446033281555471340572237859839089573549991454687870392406012479039226177376450292135553180784991505988668889464954879143041919437383730047702697521760210997915191159420104361088706219393416936934780008004886359841748863919266300524281246448800141483253389216394660865438919673537081639689112973540945396063470856651701498405806893210890461682130541311388114253908657845157300330039126292695390920972672543902293120360684907934222359923560820633325331421565022181140113264548944107946673649712811957667174817688251468395730295348119754233438503595375989602194647503795910694495841391949018214466178725490303412685021752533626102802402831651364442841876737508168613630428719463865645748574816751298573375366909642583862590079852061781682423876891356780954951997058817894012414685952996583651798972727570499031420114752992024177450440572741792959134710350758195405568982890721720404983231867272113211050028041878335056448100736169124669901511154332527280134966044475058755258045549169787442861771731378363876598506402051910144486916907246608367894239381939461547747803088748680017834176913365818503928859514746666065918526525145317894334527194090160186159447624335242281279363758516146961582986244975627616977874710460695281282105838250848477827622760200833948482799377138251656925149396709099296371814096510292478396512996824502992423204081879687562048469530048102805946039511409483131874726)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2535528504485832034396907987514,649561485373493284381941593867173664736529044355212085,7771616840095812410690368966213782302072691658914740467712792477461284532591993709372,184315795981639913277706587377901142460855056723830465596382929806,26946412971403160707522142829308913744469036081380262842382006997393499027,691536854203589478524336651729201468990370,28271238217436240263800292994328101238346955231280386613895040781223355357,151133585647605209122005984,926421758874620220773212511274404179200159287838246484095058388067746717599163378,1685197441556060190983327469966690223013885572055337124020247496778746,84416120086069619899548297712387515388,33832327020620519832999479015531519]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 9294407727264409660908555593038428442600430300331635422982474154749928648551116612604500619815629468237528407395956497865488952622458468448137267342688037973487991163804085846080707615123120319975853666337047540397941408856796667497561227399189491045490473774008802546596691579273727066652256949248797644445200789177552874178967707879005961929967544963445250300884503397086783639196927888318901650315078739069695053632169119974773019538261107555978349621410920207193081547573884256890483904126566642575110303299059407830354376709115674010490769934542738387883105192006325706848608541268402085312527201450554517269801614300302811193233022376828648962694814757007049380949036453874309622505880359459731844251217442312315458865074056359839521483294944596090762394061171329948611939060534209645711856333397416849407834959049647532839648670330313633393454141144897858870973251121716202657450169236631440626644936881578094920833337851591394471006641615815619042860214211309742943114979731816103584760804873004982008858487370034060694323162979301274743736808180837983473925731012471105643594600604208213668857532140043445889686707740555613558858368601870972274088831001601104357511865369279851721487042473778928212517709150698263895550624724620052253464477650659705766784839208447109258724129306730310070878172055338574544419893499521981727522661694175659022957163914836744118741558700687522074845616400480916685611087980202715871003456691362686566232792404422314544326056893389697975209402200189607395855909050398519889578000750459383524017270689673851653071905427557694008620196149500993556281279617750528614774342250396937702511494245351044358860000453067577917998195624463486935838160081536806390327465960345409764168528205116972006572683770689601229617722515317576689589702809533441545299547384396461455480343107054096786684917461177440678546853712439358850556457021279292068342691843948870926400835894710991098665161920528094160780018347397068968713638124767897912607485865232568924329837221122840595330083025722767567975706213945441158917059323900127701780831917044319084300304271261709262919893957298544562356936071613706098945426608633529804884075800342119946446980535390807442980974905903557117087744291996157607309127331892216600438281592078864282910877318687866004352447129058490428761693044317782494353428710050537512433041973941183183166541662659120251896217458980860336177932927608739277875332486883874769141110078163334722993413730846518711021525066470999696684344126729662783851890454507476703102905456422914305614526831286392377600511274857637778763086847232512541616645829059440666001769867266647379919753078388237552296480279624438491082022996418468116723523364183144014122437060578527572619821807091923940392478126059547194674322792739459525452360654104699988967740411880271258669044724586874446299417778)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [84416119897899106117207531372709471292,2416744296533159259623604249767,33945450215193973843116,3138931043735151666216069000973023416269466552092941280540,22499437753354536901122855662568227993684178857086487009322295,28272087478793319311432745548097625448866037842304567548386815324484429114,37766109393381092744749336877869042821477814964306964793713999,20762138206937647878962132995565420189096303214403628832580433195867202906,309512755958428471849018722,11419005193429330775487575570591472216567637369,3451027868301181225898287711142273633470611927534175987277603342017938,250569619281835963202543885219523257824,295010370146974807775405537,28272465001972614711222192144846665959802056623914155064118003598622877156,406475182105239949428976085520043076282740037401022157120140895718,28271238191108167346660996320071639881039748528079877844440278940745098728,691536855745082326217099636845479807739375,1043024592330701756152942833443333709136799367509679954855971460753847292293559666851514050047]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1788873113542322511229109993235002773238709815203086389319492389375737432104573702433280487497770921542504317946567493446095341158731077064343852175580695907062147146372030134655533206631416009130352706835343598854530648133039410096341048968200832186860876124150157490069512897964027157567117081312833861825605103285030541656831306402101259092469916916434641003484877597671935654867395740274446393222761955563649383122565268485391062720025637842696324477202809881516434028501719120005591175234022566513027530967231150871079034322358233860711201935204038472426703424998586611307093081548109978560517342747207451596980035709279497627960958073766433730196263392258066012105676688874637673266801036088394049206318161870478760196278775921689147509392014760803210377414259673592051055726472403558286328398496035344066316695731537918302508209221204701438792894804057902394663725866141917067736801846960992863266385922027521479833146378883268424738391558437770400586851521364609243004841878629280748101558876227985083159537694441002454116948704273235380855288814095056868352448036935621122577636715051354562965857106978486613156025776744766311127649116219525367788575612961806725150372214308782434288627165621675500642771307820273766252957259544246690271874042156312742794487532668327178184653173931284391833448022062791738427692539454714939313154524209414893976924060672328512854790255334117552746158527209763860827312791166371490139584406005331486072747979789226812468061787962683226251072828729498000726510866702527239097198097205548576662027345229265343015402705522390815643836573448650059784163873604592727010346994763540063522082812115289436027502633498068990583259953389037709345250218270244557783425239447356881287818821770278140708975138346905497949809574859034306412316824158609298646305924898573380444818995153023816689887992004094530087166824338167621540028817593273643401826558000128540025878257621016861269751222785598675579255817214021912320150232714320922961176553632986132876221231759770093703226764538191276698253539826344503508008176406623178745843736687153048321641827989097977768136633914959777416108763825784912299809580156621877209513506529427922267150100578794039260314945746179562691617399190115196006290640537601998351909306810145554930194348450359580096020460341759780380371757672130399455073262090398073716886877147876828392577892639845194254154994696945053862650180152863443529366648544282105376805993837276394595956597362960796179820123461753239047752377170365062290339644984546894629570959190180457519012245964657286646675239815392340709393767661050670367350090156770962459618226006026534226832446196022544420999793355675897745012044490873741307710140657209248149284850048010950242991605296721911591748087229966023803193138683642417827148330522987546831276717152377513121652103450385753572194279067626)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [5321204692466318951268263443398947808360822992396922545714,994180986041895739103262993264488149173061029859825788773779850531147116757864776662088050319,1617751494934937719860930685224938747906783961977915220662721529931420,295009041476857592047625912,227296355059295987581740736,152879232176882277075528826136543389378,18883655505289572864963375377255378200922627890843862956140280,261155132445660985058289406,2069039089997242080972546746790511998068585,205706953320656044842013065631435667124519640751405810808432781266,157987321158341069619518959337272502480020300648031994771323119587,994167064451825678023928254910612963603473169660851392113639919595416129119984931668314187775]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 348752434680104262698260009852505006046141683209055224794889891440394606444812395865351682294372100569294127689620740312592259858625395807860078125129837994581655563263757545502067307957687951671418280870111324231154283477934705156175847506773237876539872086093781421107705432488560953508640995857598723450464899102635568502031778106175179056146933319933427672244776031838888370739972356102740863820623460878137580727112361164259797895634164932877927951435956602776137724122561771270684659197681032635462143084181560919090246875870250709446026059022360821018670531628036573205517817778874873333244751465003152278703343131624810092573762034432950714658554017367444979002344450625401088627983126791618514468304039929680317283061206560134037759599257135865723269003289192054832666487678514121236582417282891559715328975787171166340886059188410732544028203801256004832280291298681109343158515187314280681949743309367155067091981789660790408030190349840997763165099930160470006473393166682608546096518546593006174744181116116534335686107441761987552532149786105133682040978725333711443441934365552178021900046673494644734737930094592781946971691923053632144736181332825793398014196757453953609532247407934165165174298215401682395614085194970957173139678830712629055966229299302579483403124382044217516403632416920505607151575555329975067125116536887306824520702009560314046845020330806901811573582158441504426578375779350429938907279452429634512228648110616996975629459289901780167476712440119667670768884114194981231404757464315877321134763850356963437634800558150570454717642720554886449343111118429828697911214167109851462754455651118934621561612272666976683489637928110976246360394119254406059982140652244079119053498935269568381584486805234370553713081019667037794273433788481410250087926009245671131243229356469368435374025460489618057323697466020373288752061279994683806078460901546336270275512433818637209539618889305825452088394316578150531920400224109754380843004888856016028668246931861370832465334098381978437762795199850778532628222386460953498958824017587535967231554871651710811636606733873057312511027902050567003025705993409860771975000587132175998775912798985765506309139139336532035875502785200628592243573688649072307603948037568265205951044738803308723959655853963593405087660804830113086481962386238800644828844158172422246297072526117611963657664646280979634159930272435388652322883103196533527100567231265219743440457997557781765257707554516146159806180620679286993983418313087850703214705775172428319087777955748865487869378929190145250962091930373864578834017319505790608951778459325146472809418562438952617806013078699796042409045656218943654009168118972951758740327419702438137749240690395054508654940298318111637041448515075158195527221151834703883892195861827951268)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [730410298418681158212733080619571239235108521703532653,696982702843496172789981111226475985135760,2305133728673043535386369791951558373336944127387315104145,2534442339170038099985536210929195626295492294664218441116103802513811,19437474705775432116809405291448529224991015328899059578213490322680474006,10304702164987346168193954175969687,115802470636707810665006898428590658439134404984107783458127901476999965862312,70000367858086887472961063820484841280471394206493436483558329612093317188143509221564445921326033328,288967807390610255246846405,948682788251336659176349163701563566185656607312519735909646456536138381321726463]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 46193620937949483313814611415777562890298281831192950857380841812953413042877262589714350767519655903519854190637724163368350350736692456666662409428525624445839718486144986982051638849569176269155223063946579046611801087593083809684972489672537520872282168979390319468193682179557216923627997726189207119504313093191458724754737324919204842007461138968630071713209233758086343099735385525651408214609063960591112508678831880211050512199434381683468870432168377740431094274922031956772283441805132060793971922426334646323858329848299508154192669547682178731449985696153082539083526479568664417735340554849956614393105490060836666694250503944088799237242293033362619900485726363642455804405422608842390031515606136755769998882301976138496652698562442492793480071097543091907152526076114730066944092776204009032239916803842742433383574331120457319727266504499908423110983829459577561562128403222476930100270231971477622723153308678306574156228975380296125415402722243174111163719434752834216991566803733811027086530038691328697382534759635876248449755670820834448767781722209713751254127525112990757339910934861356178698153850913919355315231679186497678457137671274444555565074812192418165217976833971740698291393689588292694848583245763353684256769786281416409393452638884742082815271405355345177392750455523367512946016123153323233552436622995336746940017575283023540810561226126784928863063952817419573742810754088362262517377531708366185907635068631718985940320771375361099114764831249706889457201549516477504132387067013629600637159929650739135868580130852812899513373895747537216625529923952981678884512693619964929035107032814701999507541899316300589241526487568223573784639811507669360826431303241243647839723017148247351272710609026352161540192000356441515320953398099442883752878465524468379524515372750243042793273313211032870737232270000934967755425795733605369756285030424962489693275739951074198627130264673122186759871496649743165543162275346843015207142705455403629969864674267595090562503186037427530976815777817295120432653839088704734370258180350325947523147658690438503814783784763315051054124554554899153630511855192714991926773578010580877113466096586245057205726768607746373615034432366597666941889562285426925780865294364021989428813396419468763146425299732434579468523206777302515808711027746048567313366634411018149959710598997346277639899818464245917949969570457379283723814785285620584601560291902806657281997995510975065654127034265507107888645869581558148348655235281692265830014590604820890100609975909238606442693020627321791829341274205149711271099986193207420759416500246303690563800464960713605541000325622746434510487475286595928638540173772830625492606301245913036210303446652620914252400679194973893810214185939211542546634126223469127132256483849363330868431652617)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [199031348059144030713013611824906148169027343207884924987130971821917480315425,2060145016977928413664420325934,212782898895321977332230706,3763491271455138766296455211584,8544832310805309236395409966937675626674868231803139321525661095847034063383755739169785605417549,573426060531034551333065848322913797198623080545752507326238653447945724764784713427734932509631403158109,211704942135725296040077695459754693578283387779211063287661124206333152881296,919034585873350961800209400640993967572219536394971757423951223588076887507888824,295010369642523277441133279,22717170333584605543291292696079175,309521022099574049157311305,309513936550057976763149174,210643466992601697094091869251068786553891260950580784764675058572,210649694049189646598835033263951334065061120949053882087988423570,14136070750362204707524023267794658554333133703980500340210215271945890779,63664417146698649713918889614927179768429991213410793508452903581026018971137189926300642,1897336621853635933392875988536847805393389322507689076420914767347556124832459775]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 63301736338991408033160897695386048149005724557388182090120292361951516010571959106054088446340851171942083732902020921702481737323651950568349723407816799359454523103602505504685616140766370231222224820862303194532514639953448021641309256953455875779435279148024887727655449752097157337787449194715038058302151398346325304347384738428904213735038389912124840646027945227145386281528048503526568953432888193062302848628119290895064482965697214144261414297615352183002409950087240411637321494721684462486379978158733279962896546756463878451479636517973839441310248151372082385252448575356604683205931339712205489421883218479905398640542930412339646174920732913264232722730689544018947192609436760201478888851204835117878241890747306574894326673310764817339202758384643462991821052456838223417977245585685174546908537488604973360624969138765860747600395975272007505510087244807755326111487487913299152925688533080656368248849252093697225064604975948953988650400162078775781447124069706758472457307179186969554204223309036644093418355405632616989812840330327520733455747510803464728213253293991114205401365626960733762186063342648067988750835165392105057205443275099265819962668603426329601375142110867651807959944413279105519321693898647563038462394639354102740318926889763546042531924791502205768102075825282595391073016898603348560124519086688241616046577432635055244427599501411198902935186884316825477516093511556148512334945965094387862039100045582951940375744243616582166827547220158474338241982366274645907025034631168799717538909944827632570664836103339858461189012392226063242412692910679381053796012610903730357222771088452192384154099355434988605863144946857584277513930916399970745263793724277036176760100990023225858707484430642087211102287598961725477537424054924268892719925777629262146086741814260716140947679527119983088311374186692254125246603233888684102445548479055325219488664780030083635801532350847227069143792925797811071118873418060238460152604310478101576367975466104548951916167824124179157190471476582828028891660232976136791208017443114986865422947212477750085706222803436756507603596001262408461750330224980306709937955551212060815008255312943009363917908271662936538279816903505394826213425151060125132418017147138793777836595078716580348036157965057829938796516109788863603003909457343697807394066230001506215614796391408071856264803147092509656643007298703762223865134391762581102593410824880336527770304901510589692124608675264915844246148631126474473426368699393059595918326789536868905567550216748609376111267125477871770134807716400483649907051408439943902144617346719187316576431928245615081836497906151680894422881490799815573667779310169961108866716273969365568864294948705455699261414497329871405425620855341802000371451604723078216440233785015110321557102719359240029952002491866803447365)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2535569610030743232707168857143,28271251710574012203849383455906642470406982981821971179089342567769336891,220742916984809592151043909076104008396951134971694228997683379117279403994237,1897251586596714037414990404373257875388783893517181063485803078165694521960197263,1739076192856931911067636771788492789201988696958187854504922680814760,18883655487323698255813883727921916101070149482562256053103864,19285561664834363250138284025732712836787162103196955338501572,18883655487325525266686796619236349617987010447102628170198523,631625224633337783838457627790428963761663]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 235387378669863902029702999627614321262363269672900315313254783833219864912008631878689972769651321307006570143422550658757338804587948264363318280995443311564903556776516716787790234004211285498242879442358050059787358197467813108154545546891141294285122414923476837852448545210875131765155176167911997274731463275608389171183508743235060134627330645359660151792251133587572634288222622004792351575115952533521523063636509244885291171143398130059083900171861888536421049660268800940029407331004891278857541058127463628003580738179966217941170044066258086885163358097377537522853257446450280639326513498473604108515878131963289338395515517630335203661756182405776533014183681029922390632624958404722800457209795966859901040404677002070068339761726298591465064127522296423346011451875269113576345187932776280963397094510753544015734925519075281158795795597271332775201234080894973903517395269393078344224272263610461701526172413979834438677316583956813898199431175763401302981128994602440995642170007889151874248719681664042267221165062952319546270784080127529877817319200733380630877512337609731262326943715980094652455734479064186627004786339728155204254151834259520646185699672247485323065619217335380415056563453110621179156829541089084655423570738757484846386628022443124306571171914897099362263895507281329696929144545461026400268562218572506688593167155631333439195856156563815266011387761812698212127201113348111663656018477883955640168752055062020860631069943221975676824696630071076906790860958701601693625386483132521466990599246910288132110224421424637584083180212067580017822088507170121175058171274617003842039064514102297943551678074907622792688022424026121220989499975339261879766663697974651818559953216201011637507239918707912942417803621445360925087870260017450824953801945125752546522955851943458838121860334970313715178573736613890163122997357210747417289976628353176369537277387958571697100539247080984204645631390760792181472547233077735865760278356480731735395847768226011178072234785090722328864627478532274297635670141231546126288192557165409158326254974593291357109811123569211965130307614114828956144289693251866944339088939331084809766929892625425194213940058486347628329527975227664358585995779547091389653503397971421469475828664408681877733674875340209532638313517157973483191075975782866411274806818565394463102843607429613995666605982134276466983123120970645791134977083770689536511273588768133431455439921057825218399603205748714360264555378172306553302670285109558062201788489268246594865852937638520976171848645757512893639366504857043646203541738282475219054860436598147779532521352511573101095656876985752425976759637951709114441902905571456894795408354271132486581765724303690719080581313462536662416312815113576400391380268689754277177349238271537)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [85080733895791564791943529023392476787,281388394345696237828419796018806344942539814062944047,205707355226815589632844309893221554016627127121245233136384765789,3089798387648713556943478523647488461512663511606635949942,205710569151964920297579745196440784302982042384805105681320538089,205707355226815591825721213982376440430441658932435835994889154551,207358684983608047198932470067398189197193876830303582583026511871]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1866059578344753459084157488865154848559468400427273841345539244815323923388332214067061608443687846159647195541416486200741393870232010019847337720386897664093705436040900903258731745853533432581448382827964367779783854474458678158442574353815003196649729761895117829056012792064616188576610042294098449001957321760389516980437398389560151908684047219545296595885293149837279004825538407338610155754215422772201828909231663828650872110174248919302899713805651023917762498433799210006814090376710295956819186518794596096222956061703425085050277789478685564008297032307436205006994810191462905004385315401432555032750336825011660650567512161216284663606643354397976485752536012046234683218377376616093993475727146755368204032083046405262583987280333055186937858490497355000119136538620717886999759072485092693747048780491353425749836579890398504534681863608251531899521614949747436029115471648630437017844986299246591811361742677328288685606478706231789696867937353183871433086361091482504829263800472494278619403866458377325562671309641268661403778478483378035859211605291714652860622087521349193578223203015348631619814646935643556202547933338243602154147608108287905128654997926659776977473352688867369985500751763407683249141851815821663698608386747313053342939347226534742024211685954678924459924122827516086261132690159977580411879510370179401881015430469557137733634789549563927074055710615479519823681593490362798994403646555103931682009190515248640064838231212675271254468626964292832151714351292348646224124782314777138606317751657291157946317099240927330470168807187891064923865327147915618042854469745245021248231344511384695724369113431539830653532997019960798077081046782167459058805307653527764265139612094512634743180375011706321730335712333515623300620757486212325710058101292686836883078329057143644944485735034383133267394717454529168782341592514509170405828179983686265822836818532626929357174244360025436675165326062161905230581508512345123609275960651501694697637647075894496139575677159244374702103483740651972666472993176911469093924786867081709152706291659613053903344579449099193135783425170308477204596008550479420397906329812259732309808603721558811770928056321744641928727529225166536679198226989361999984899267435684572042769652877387620965504971740280777484205738516361600438203399089517130067139172206822176336582541435332751128410717942818952322426048206644621034859775038452565524665760512076316763722997684365039763911679614945598768875579786421014631120004325431542347948455576169291572742326281711338554606207618129161018422406893980478167896841130475903475303374405777868955101616850235234593974301802181524980557413954686245446819342716597558848092745743892255384346094288636196730131589254972802789700318783332364617594115859934539573639921592705862849755384737739413105810664)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [274495480114227357156723864676680790016,227305209928726561501769746,421286932759027363404152460319863165375418221009414200345634173014,2354194539164351009907479194903704748338694663663050191014,227305210361142496621654441,1053669613641080220817051511005813517833211289474462154,197479430534032050583862966925429814007484629230483796198328267242,3065272470126123440185752215501448209537789616356241601015,36962664810355556315127047609614675711167144546446546391167483,20771663564492829386084070602863103]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 31147694206914462176312236575401786214519754425407704217719395933574696407574813312374267795003421068524264547394499075307635197867820105638543398247036052363945290990555613813026932249939939545340280144149368198105246528820701178135771400696206753116481584670067607963889348153392799800012533802399751859849591874885139387074204921535197517171670240254633123729900237577563429359599905450980255393160219566208112126882838656489344738139385141559741535617770195004168579526407395568808579658964137528096998827438256835901931611435833613394006339830619369024835229334715287308057322263233077792296593676250094894390975908030975041831306703025829950307761353042324119803279142922779514674626637283086752271130006399111443611300331399040620106556879827785961881384287709601829883405790887136498946580573263036117048063065219686208873168832225288664303939909897059612662198284392417865744852047746615193048520444481047318715548402959358170548858641694766077138278206466136524827313974971557790253519997709512684203019800264407904150388893609869944121330140275234304164278256844883331147259432260486993526381532572230150009514083733758213313192840560159780940579412521600399098129363158239563560039295939761370405739413309876880050092856312153960563354027219875362558043521792605995821844892225638953131116852473280064012266607496998209407838465387468784433999671759250777452226897588457248630855951451735724413497680231054743251299628286602532092111693089504784940578066093071230727851107742873404896766298708888548858437370749864186008349078425745190476878352186208889659129164072042023882814121575337249866441136114223754716924726656049563441088567240467702116127872037311119891475222450785147989224522185662362952206357087807557111996718834999705169220934860144594132181360544085218760781733948138516990194419755401984815053471051041981086258100656116521749130839386099239800156142067967091117264262669007161130879101513135145197683468322826288887380647780627710171643965945477184087838316863246037576298598979692332955628345600540679506611085978785480737573377631186499333697358061810079986241290923709928023639719345397248938901550543011684110355764750913528862415319994293243855322145428040399816217202500170031725993082922984163029428182831479150579135118983838653413968955995405983782734450568787844672508858961886978438975950447734561902873693709579443189872261788283459181260576902642259366956455150491799439716638446415914593387583950289458832520157121919575357180433821388702625508914599610840108529202393041839562011443344451942416578575998949472688612063431129101844533633908575717350732947798486449587039597451872691855413288602991248612559651015236825307419132489614234848443117350342747007955063379524608624976276717290299482288613959314905764425434230654910065614575389839170608328131031296470926458644857505275173663375702)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [36012007784290412425804,281388394345723469058161200829842300311371989037249434,2911977042621524213066278592236685623010765173176960970142404705416101,302797145839215868149050596840310905672805540350738168314979316677,196324096711578355605843780741474612378287685032457470870613736124566955258852,19797771156016109693227671639192550,205712376981784640315493924410951182882883002112392921555899937770,20320898246397168749598390041829973969371189916413233981008731972133090297,101557443125555262396724218,2297877871588480788506247721980,730410663794313753393846797327318275078567845434258429,89161457982704315599537686747330488060127325484031]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 25232493954059639305895561528428295201268722061352096451068835360245733674609089143240935860061347008564523376342496358010854582499549798220293695960448988765125464529141495828431069287643263907204623116476617995026569087878840549437305213280533873638591523113850270456045494139653554424496551411226663980709258323386205521352279708020331904718397079548989831843131924325002485115710630320969019116915472551225813294313544511306975143035771592631351900249360591614631367936366304044510625950416171540339458639008569572178550777724226628765886077082838155654015519783714054317589277185681063318617346990309526454094750062912717776025418998615675692380262923825124636324620238502383557703791887726396587429590878449080978257334284700184930341731329670240095144282055427147486719835288260439893795446216467401223698048864612644646412685895786497840989850037615238082994046261743282117084244232792869753730968433739209339335348683940360175723740942449395314355532985134991352892248079937967048764449320831416235182520027434264943325345000569717169244200671392142460761914866575166062433973562318087751176451925351036641746654942019199948646007826447810941833847688947214155602551664844675408183849246152842433624596464185421513005602417597371471976268281858456695465963285473832421660006234669208420334258411893796774063796398696741464981718777940267049273062442032205753958430362993944678253790960797630587255360011984899463064360943716312660327097205464792681032366596115449862372739672601551804024791051880742587017119147818942551046830638799637593656874437003240150437572524920329673615685015064762866279936185458267620323235179151631128209215398028749250798452794645304544743294760278527968407544737475532244987567659847376668504129953164768430098651716288673752225558840809364177045683135478241366588103736522157196105534715791015514172077742143099395931946223571824281143859644653211663547793646238134459111295360019039221375108869455973972224022349882878233964282877131236639023570560269133110879000645206123057606380814854593261934430940660973695966447807665552445439661992762352658796237940333841180337719719941580503275147531012602704728473780745497468946758905935469132836015721721923028643532572240898020996358544654976642592261586827550876557992284696820084904768136813160665748392127459744278747413101685601089946173228488275376298784294899108957095803271108791943410874080845363159138962308279483479996919704762226217892752685363339721822354557077345890245759396037334686890746831614399251371122402265311674243073177016170126313296997934169887955848668228916547722732289478016215671368069746044649869048814768520583499916176280956695061150202196771802268737680042565212014585100455653833087271621584366356986461142409494610480888746483135680546665833775911013477226907967541622443523369015053109229)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2436534405707068896059181266022,295012731402225464567690368,21156313020307692204874758334679089891334385937528942038805004502877849775703849770179052981355651154721048964643658548802763,19797771156017879625717491373470932,2270526135761755632660531070170253995210124,36962542210712287311703544574410271600676870231161825854125516,19797969240934818338162183346222547,196324096711578356007725414372396786075867963102153852210276720046086587315691,1499417637560940562466239780199819037404150105489604347547384562981967458720453559305845765625,8544913808155306495566536817913499184127430789845483686244241130086092329380107232271928721044991]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1081006425962814171823077971594951887050119812362925570021352809813610606437604147888027939682154601352942733211340975416076894927884368295913992084649287636616820975659382357885671412537299866460674354318356115689880258363530614841371673822446788118840840255294276337344765711498100445013963216744774530194064305032103396031693625179439137853985716598054863989005479192035845393339770758564450297230447500213768888701636810378487989166125188217210070909022167192303598208731054496992213615279499316935906749249426792419324102014257292366345624386880982191175397489101451145842663060530594568459590037902184837397936256994872444661559986072882089808041069170239434869618306865146575115737823671184475884701471239293677665913114149803856227347162162571196507154914521601554433792859121514292416385606537638028699830655115137448365146648808500957018251284239316979759973321380679548537458336995721506616193093171676948730081926447446377357161856433671388275529781402472203228770735975033838618425494423856640745707546481012180773438480187114478316891841276522878658855585246267812438785516857085961779968849237782918097881835521678282259805255931080457795190918810438816783908413788985199934576206525387087270834383603656472004320561909976895489095499614159103066479395768916232532199322902461612765183183799715774110822813406561876728276809989245079306211706591709038561065847029909997162666810364525782833766933590375022471777300868622040193567599803189356289531870960854665897251714932211967650113687857447595050406166303264932666640589900056878880192652073335358729699352161046189986101317243024720823974743693888705256981523219714144099450828459258532344900820842369862460995797017133283462147876983415447004662257141775882424446506839971090647290413341340752263850936338424659205993640126949828139241553836756150947315411421277231275949615857667376851353298987401448829272628232584099307569715663229060791870518978620356526516885527928089263801877015824007220822790393339299676016851314911685986929788518406127312173582641755174302244685186452668728819568960972646954122268382918532692613620899629033391543443237526027360749933004553532290030130659461703059963910364654595591582999048422297073355855305047405559481340092701720541235392502211237068336656765840261979789474010616535913316677249166393390342589574081611141237480663578916833308845831560898546575181881038140298319043478052695791710939806652385269936719219543070058994472202028956122703358278492618024126580768308175678864759383728254542729427255310329150111689136301737660188706430845747215912925088895106109173956601557229660143287809958810455764006662978289513503670956055644389486492428156688573459950412289635643599106632176228848733605702591730933782657465050763894871762764347987741309644878563898104911677274059671538587475865606254200344560)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [109424286682261258564079542936775197592093528731639071116023038984690714978905840572069417,27156273680172707116650,620380731218740044873754152834119320628604052274588785038594307704,1267796895159029499184875370108,107926853187125212709016287795289147113179917951442442914254228706015887603307096999884444,196317691837007503014414731548011890304398005636981253176284083501740457096906,36961880151683256370319185377309943563673840343470769961072555,19797771156013747356886596829607858,4512029078456089727049700648451061874438049261764527421411,9714441359603353526076078482681097849327379429577163194831055964956405478775423399935]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 23283143529021911890246029077493808903191512759355408974709780565523310890724971048973116569325405347859859767079648323603232415383595462748180551313336592546938804825961067978983254387987099176471121408772805994089349675790959940322195524878013219494653192767086181103117522901168443919289635622131611490551507421775879009341371033144314013198478894544576429317594784182599174062012662673001736188189845117548179493544870770550632729911802213979782187896806549161319576694180940840123353876955820715329144366782266247630051484211670793530165135831689272889041548799445222660252553662585490123475132568973904770814332957432098774616693094995420357682002331188474908908393413569477585940591691998094088397401942002770142971777640796745760356951143669644406291099010463721895150686835056644748847243582061154571316312613122854166811747345894007286650228162736336894628910363380743262772662881281537350496808092962829189235722620988431295596517885970304805750274255827566499096700897004343923634290963469032497171310536002827500708493423720334897527632991827141997057259943856006206918074738389587290719578123156224827757374184016609878896134981469227387012797689763423590352245925937133756826271238041580079683171070974423063472978035408293139907719974805728980174107638974563677035568859988385257889224856893106000264936643379207830642145761798150731668785588388383754122830924716110078670485265000085973394236809589250102098100127696258721727777806576096004996768968898801993763569277658616040867477609581535377864188598501804188574973496033405270852603516943415514695905684014608473010192265299499425651467986184831856779177221925421771513018899537913833343080752487136795420121989289450610887830245553752247023624694962592219520105426206046046426229108084784017529203432801226304253155131470033601723906743285466550566968754090114202512622906148362168345886225062655288864290918937414129153551945674091282017285332790496316413437526356412778062741894246943915513037386104405803066843893386770331521307800245174691197095155618973126466287365848345546326331947070049194004380978011949556224068754775860210308012235441675904405808742405588149190442216062292117206312527461246463897760330098174798627379208564415710567223077496050185865421396433739143589690620369845266520956285899821405502538746416143067744361544223778370335210220762729873321587976546880794141099755288515393286710489383668212810883167187512629410925294414392007084854972858855399503127309625417479886107165674881675533169015321904911978174846334106398974699473990925689137578800162653437755698027158210280646602978234584330949432573406643996997091497853133662559818440628940856483515890560847947909218142988430844714428654626038249274384300920254833414622531451359041446994036552498447071407446489429685670280017208303964555789778781)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [18823541949264540235793133170358545,148226447592084869775325148184008685869,294996200885657632695417134,401522598415312603244192783141341734580823907753113610689846606202,2967192755510706526023576354103504139161058393284052941226,25312241395823476282201498029189731104868356905921844412053936,3065353287878690644759421054821170005101959530423206967785,1808318738050235789952019794046035044853018650902208022817063199942404460903561726,933856880130023882113211715263417120098377415883771629728482473138899855710779903]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1895168573266109693684070575849595873960599143226446427283223295071373401483889078595721864939734846942607513929461135212120460003287069070834987749045065135177883166281236058136750794033912888134223693719234127402038474980465656496145987966743063783268192452895739101370943331706292875997915206064266270591279735047424204752409973698994039286881519701992937568013996129209632304750488240693745861050130468424122591635987978784468811307084557680602674900329468929126837766821707544160457168355813061896140690941057328225683441804543477727712410467342267866099332421485226444287984732503749779887192724663699412781186944326714028629070036379464231431299235701502268387644005442337229393085822021713796502299313327035406562509611343606159415958891048816823873286459194489306940243103634621008155808490789881836812814282726549115612517743122103231525356487513784272649390437231710787340493260742959265123992112333994731540446615301722153119236989072162942340597550749804998009325109007388377690438690206391674214872025315863976852124402677785164193493201681355367624312874153757400269872796290138447896213052987485562266362627809636087372656629898927928427974424459734215455956030743004350899868009646700138020813954281374566952897555295804694392288048433052234673041921913443340503158276397634648552236603681165485876756851997098486607586356933801824949154456881760752720844558656720465489493158379278573250190455119567811674205208035532963246996983835043723297532275671793065153236406760389117303369529271330267993766286783524795546250883582879990768164076385865980855486083599993600688419348069730370848335692134309143751235310011932448319197331172013247528824407869351481904867997241007909036654008198936882345881257740672924157091664819781580245332068637410227004779123513438826246350672346921747974232387604888931950777639578788182915132530812467885100155037285036264052800473009256895941358793141072274073629174977426110909001610255529158991771052290291825227606065734089552075413993757899506794184008675699087259792692686515927225442290930738895890025297214303617682352072592817390875200752437020259930273442306938539281096536763208913580316343050568380408781961683463225442653224744467992364912926092047161092435638915631550177514993162226678189898180877956870259045139107073796407205750986054780243721038303619250592207806266100467220538593828173445116542883428736183305584498453456421834764802319121698489835331787692993052895181012612284352733050586916819624712573064493009903818819058897120893329346004973227587994953711547050615394291876805963562149112147087386693261671802681202007862637129498333574596011413345176198702221145114867372124805239360770506236480004457643925714167228084096173080837168439159473010176285309358860931979792262082482082641115496666180757308311170619451844626413650728)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [2198842661361938574202359806519,362206146912928042727000520551637864481286056002615892,1214271058674002740981753396306890189208164,3195140411595273347248065234439807085380043653024438668171824477665973,625316843180712526906816694170067199771534722938357484479114804052,2354194539164351058908140031518843487064638133837672643503,421298180638773185159694835651609887406576301547385328915921927127,2354194539164350982680237543243380465713562744410612071388,170158709403572838093323847555265100768,421298181349857104989935443108507160892692240204859966875727199231]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 1554129296271448411816394305457818050909606379997414180348055933690360875448715257847591528364393821201658684132599562633866131283082927575524011563734002251636766126804818079653107474066664055703686560113466527283355521349978514825687775317155282670963457494655797322201509008438399532569410648666086277523172527634518120080310394886394687469434746497347708297351533546337060704321875266730333851005946794267844824328120203333795772354770265577950417846669972248955230269718914867610377453570349254993819843226556742408408359540547282915393000566024180430169893856910993900269491938584670282152805458785438778331921562458794595531151560873016146227926180460644115183124835003545480831610273283951459023009843948168543745680392161871583087362125150683350322154302192308843032916404663360712158101636162927675269174404305333500828968981861922016758782510825705322860234535842068770523445442923431784173460202686248441164751947488536922855422977743928503584042510859175662425173698319646898106066126066954894608321041971076523658226813204051464214680477168156497146240810209060746331717888305503646830580415933866674102065672621238248035521942987679850415319721837255770794718466366988046273991912496895936538658219777722176727611312095300932604027994597243480418410915255017233473597029301252835371873961964433447917632744152423791154153075937816616971420970215093703174256957041280013516883455226286483314103523474254769217281846596164973436908315597892896306030545389776574472911300833880334646132649705673234642617682299521557757696543620787596711342736171114869029011249786836465533995819190213742150537453571928761006434106172797754855830858907850389798661966903445987431153310684931396585060981309475062105523153974596482846895544799982396334134622981240498994268644491067747290089700220343768810938545359623650656150641870912319152459937065758315065622620090503583851813724573192608795822391107225425820343788674954421762832717119046241071196693156856007746541477614651330481244052219304689446976893028608808267374954869733204699616786371385349234033697325702912194665690201607222787564626510022251074425196758037874803399299644608867445305100826428417550027306537927399429319838487723782093028142652097598237745948262373829232447275753492726900228019166591715379918265370957924732965893574760613610303508232023946707487590413288882146376164627795844500143365378018381817525192670926865172248881596461829260803393665767800937181637444442571729407812513550567875340930417510538304978155679597056461523497649586277477823725828804402426981722182878793709321443471177129644158692072901968664189391196357255134229633196077361211885972459961443414186190646262236867568154838716356975860048988359590167046860649589447165146782545047780627503280108786253253006101337459506188141100)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [287377263081585813314971857116564173874902309802245379,383169562317026986359300841423486395661488481955380504,304443453816501387446559972891785496257338297192868752288794180981,281388394345707135504548995783596058330215264163102109,4583345628522448933551302769515291704425829742481284754047117465648544,51428000560267623593218287660709014056344369613424539172240877,363700300766253572532613671352330883753719789503047840023661673970,127329684596431719531775523011297491613365048571526093990614677934273423822299219059965439]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 597354417030018136610880078331050129943063834299658610332856591674711967333290773118843636405482091546141060778859595529216754959244325077210538940165248885628750396057176461068371610309878538652312386021193646357398773314236464533338063954201362699878857269314128960941799793941816011456017612508391337911646110799232371106847579392689538590551750206158113846464451941978087186522696137926627711347593480469941231083433769811640335353785078554181636286799398607317700211489788702741479400005269278959718525220631529524435401994245411260170427848352833342991356619412224027940737221321332289594923721534310071817082820369732581660841684085172162715076819247384129574943967182602537478948780900341374654680291789916485602417735245415773309837081758720416904157398922941969811440453900900839274108343612026485275776826373099959991976016441924907128894617510308152049170440974968064493224685207318263113704808033201498588678864888560209125396659061159557223878791946006431079109582545859306975527308354906723446718735700351261541626881200167881802847371461072025276321525560842692990803923319891281256197751922135894043499218611165456314449476023553540792243444160652373046057283458071083589844287263638326239623238442098916419545215214862420224906037167450646159069281654297877294257112271376476124315863329524955356357804258555915915060980519482685213075058287139971273057837017271837186373936622960055883106544946907704300519378861424885299435191801303259490579901178041963214597194119323028542117035520328341202747126389132152989243806626980445872553002319698238882706602512521632012564632991317324645966304018798849926983840636434152345408418573388881299312063393312720280682776031522250726906187664284593502449566238316441164059687908709353486170640421247899603556212175419439869164398813925442227743470350122785532412603034031572864166054213492147845559863701750401644514374434904145157870055949990790559555256975834405127739416811953112611776029022802978185645273924130249094114717975985641952862013203726669955278737395309411376332780358735429059176098283506202262394676342868955880367694778327177558402781558157610953721199121573644922372908580033255113540168375648115198381010773121054740788368116342201439853776688362693072841240208255291428759583768308084608539623230080216643477367227244175373949258677624812053964351222770551968782362519461112243597879882523612479264171732740958124593096012867379328621698998071575390124877136157043439784641143928915353363239430273898379431905117085923293478505804417216660485347228470699292885765759729206276090803461620408007944922868290585706977590229157278463591128390027885146115204145856016830782362986869423890546226373378850769508271258875782443256984453661101478612821268352519667582956142417009060207291469916562)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [34349169231652372781789525881201946388724392820545]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 322 s55 32256 (Replay.Compact.unpack 322 32256 415342033783096448698730123487686585092571520765375535399763923409715440464830089883086561237771998537438956391134164706804118200696378128710840222957464806426570154984223968243184724640695915207956212406927098193759754166129549605371364325739395187158327422675158593881773257285382457283230673306280167028423737787400073624186695147139581782854781726489532800258682803792001300804860122330209385759188724556722893362608472402844459407048304385268289420330662408419501714075291625018424526788045581783959425070667006523282734565291185720298447021161102832852684917234449391099700441571377122845353172063826540308978402100312315816121458273110837187119772710268458888806361859750266114268131253613136605807442275645349768684985387836176146452593537557415160401116351929255495532591448215944975624218082298439944703591803243354795354713021539394700114112117416218647420318310250769613353110102642315441377913899409551077526565680268863396578397308167983722907117769716594416954092987375908670329856755804685676163671724847343831888441276861723227024829418307565308613520472664149648657448319328453499268494314146881155940319489120183027582294035076880817286601452315183288946722590967657439089844773637279722646879163050711015771070708135309603809650549976480603285398557721747288369650393083107593646199772084660415700147543741761818917702588020757060120423858880279272729309766845850629444053978646972692672964334214999315018692301174909404405128285649936171464379572126108190701784378160754578249893118642603666521648301331653142846358361187769143573326242375799452255557738621251151190284507244321978962483888365592741417019589028952494216943387790828182988294853935878951474632696072478374478359619449186960013361592749076317171810165112600)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19962085365508193911858020368 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32577
  rw [show get s56 32577 = 19962085365508193911858020368 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 39 = false := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 7 = false := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (19962085365508193911858020368 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=27 ∨ i=29 ∨ i=30 ∨ i=41 ∨ i=46 ∨ i=59 ∨ i=78 ∨ i=87 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19962085365508193911858020368 : Nat) < 2^k := lt_of_lt_of_le (show (19962085365508193911858020368 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19962085365508193911858020368 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=27 ∨ i.val=29 ∨ i.val=30 ∨ i.val=41 ∨ i.val=46 ∨ i.val=59 ∨ i.val=78 ∨ i.val=87 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
