import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
def a0 : List Nat := [39464374272,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,59379265671181,59379802542094,332092513292303,340888606314512,340889143185425,393665701318674,464034445496339,464035519238164,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,389272487235613,406864673280030,371679226531871,512417789546528,406866820894753,512419937161250,406864672362531,512422084644900,512417788629029,389274098044966,420060960624679,389274097127464,525614076891177,420060423622698,384874976874539,525613539889196,420060422705197,525617834987566,525613538971695,406868431835184,420063108370481,406868430917682,543208410681395,420062571368500,420062570450997,55572860983,58794086456,63089053753,58794151994,63089119291,63089512508,239714206650430,459650896138303,486040249208896,521224621297729,459650894303298,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,208928418009161,244112790097994,459651433074763,490438295785548,525622667874381,459651431239758,490437758652495,525622130741328,455251237245009,525626425970770,490437756817491,525622128906324,490441517404245,486042933760086,552014168559703,486042931925080,490440980271193,552014705430618,490440978436187,244119232548956,512434434576477,525629111111774,543221297156191,512434433658976,525628573192289,525630184984674,521231601340515,521231599505508,525629647851621,525629646016614,31947657319,33021399144,31409672297,31408623722,33021464683,31946543212,31945494637,33020285038,33019236463,22281818224,3664450022650534889795930886257,66311590002,67385331827,65774129268,65773604981,65772556406,67385397367,66311000184,66310475897,66309427322,67384742011,67384217724,67383169149,60941766782,60940718207,56645750912,302267762492004626020765825,274910391472258,266113223659651,266113222611076,274909316681861,274909315633286,257308539654279,556419732115592,547622564827273,547622564302986,547622563254411,556418657849484,556418657325197,556418656276622,538822176313487,538822175264912,538817880297617,279308438048914,266113760596115,279307900129428,560817778692245,547623101763734,547623101239447,547623100190872,560817241297049,560817240772762,560817239724187,543220759761052,279309511921821,274910928015518,274910927491231,274910926442656,279308972953761,560818852565154,556420268658851,556420268134564,556420267085989,560818315169958,560818314645671,560818313597096,552017925607593,552013630640298,295011697808224143180173491,398064284766393,398065358508223,19797929666750622442888318721102019,468440545136841,30506893365331175986269552153202893,454574999821002989960433871,468433028944085,3723878398533656513547049144534,36011917996005155180762,345287726633184,30830778016307463190435649757548774,111413072103,102286266600,36750057930947762262252,112484978925,86176993518,468434102685940,111950074101,102285480182,3496097431895766654288593293559,32470161148251430588665,308312981921943310526550266,295005647095979992025796859,297431763849446150641553660,3723878398533872666546276143357,3723878398533872686337485443326,249909873983393047769216939650610630912,2416739461273719718727813075201,101210689794,33207976841616005435653,101211738375,11151728447728343269381988608708802159084146963,28558900489821163078034899139006740,3486193907448872443835126157590,3477198968457203991,20284875877634163164006128634532125,110875087134,85080165988320244103218655056420966691,27747505070471363116819264557584677,3763492480381300689674971222310,138852468925220766119874317671600153695302872109360,32470107067667943395634,3909597323735077171,3050483746679072898637832458548,111412285749,3773395996563080669823899799862,696982703574168056091517481936670884892986,1911606726309908463647973577020,128623295813567179870875692030694344934688121721152,2738401896146440513,36749247256602929566020,162183665868291610893845926274540933446,309521907741522755330183495,309521907741452369405120840,10385811967347694962967165753135434,2466237714718169757560147808587,2468265072334999885,3855294611787321678,28558900489820572764194748492452176,2828570663970148689,379621450422038109478523222,3369037809532735831,19797493850193754778274345730052443,2179001770663443881926211047773,295012731510465797989470558,2179001770368223919152820293984,2505885652982989905125017031011,25962752096817538851023880478265700,295005647204097169408266597,2505882022072919871009362547088,33207976830610420044179,138853539469905245913234529062049234633521312436635,30992789678531565498054730271527326,39195906466,319167042423459685991584163,29517817253581004345764,29517817271173190390181,29517817271175069602214,30108185121534821667239,30108185147923100733864,3711313577287061930,3711348761659150764,3711348765417247150,26861305980577678692783,31584104822205959606704,31584104822205691007409,32173968282603196322226,32174472690159777059251,32174472690159508328884,26566410312165588341173,33649960036470056161718,43388579648772437709240,4143711926126645690,3351060798986621372,4215751927441756606,4215778315720823232,120960507810241,129756600832450,116561923379651,129757137703364,129756062912965,402469848453574,411265941475783,398071264022984,411266478346697,411265403556298,27452034198080779260363,31289353326164871090636,33650536567599693697485,3855534333513404879,4143764709665116625,4143782303461773779,48701314078768254816725,4215848693592887767,191337842971096,186939257491929,472847183614426,481643276636635,468448598135260,481643813507549,472846644646366,481642737668575,32174977212080062009824,508035851194849,516831944217058,516832481087971,4215875087778288101,20771713134087215073809799312282088,4486062474086584809,30992789678531565876379095108882922,93547479530522019664624067250888598668719336362478,295012731618618168333963759,295012141214655424519868912,2535609513438380711120368275953,2476177509891185314930331718135,2535609505025602480425011155449,2386981745581888718978416480766,295011255230437562432754175]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 22438267469718144607087264037880999768933807367498027263065902268503849083222690035444470929175973048691027848064462785126267440582659484617423361891475424992510825795586821711921723867646883700939168076898613343066620808224629087320926899858755295730999633261529680821304900978899906908287060892840166628449731092200963091133710793588887337164206496134006068264719425026471136166897235150857405837092701538837225399979382030969873953932414001708409244502834079467681124813567784056757290607060739686288017864543639613583092976611037605763290483980718324311463658792501496378822420089760839128584222235464985840970129314069728773672378111984109763773710267840213945555669839031359129484503653845593374509395585658203491594558768049185424342673488263603221082570384892522430350286433940853886709120236883326529035291119793947696690180684085422121380566005790536044410872026361315151263630343410023314145515044412567166063580327754995662151904998063963013791147894396649380373782344171857341388109466266269527895898280360756827428138503121286873306508109425920318303628899536673800993035932873973526073630103824840724980494129443789554858196130023408371373696184799964221303518135272956801101647829597302849663711921804936623662076503504592911373459540427405625224049025594754554470541216146775519235194026077643674877542094055217166214396986341307944941501583628289086728835236821900206946342357646431010874175828973386576916078545253162808542577762842572978017338072910434831342404953753455317841594843414517807674868023603847981930741127539502783126476262000829920831496456242579922917108092597743630687994220087278094007720059287133546933465565907313404232226490724637631537358142159532665954578502814304223377116815417374913578531975566171494056120979208986809343137258377859462142519413793746346031295467154354975705744624922046948620068985016851479227793073471888275490022153622281878385293282913372748181951767000919468072115027633463685125968148323659534750926090051701719535998088187590608224556733164365123217375960448733795534710046773722257822638047894412449204355379690933218829772463454381312277564392407697413746612686999021787213468982436043424601057754174505934738647171426140044980804281156724130600645381123648439620824977975805376504982158997475391010526791369085197898371497243501005521734511041252518204759310881488401269944840052230458229566146459076177222238900368359526821611215223771160874639561160593787435074103382818971308020537653180366091950592970901279931464561169995855004615669433256091328251362272472885468651891535503841219534286546422463238278450612278242839537079739205602827164327896685960156760036591016938456320817477315397453995861258206889748325177789183474155498798210586944507801699126271699023347574544542504480152507376678795314902608281336720207367090800600680416519945874587534058120040252332800761467667150112971145425716819841601687078944148307480209862589113780540932465642459208380282844645846062893828186427076278820339314660759675321165622424900497204916302243888353795909628488788334371923017729963478814061806027517120442534551681204867994695698895904663387212550709418347839849422531275953003076168701188177449615663535991379860490764565970312622020037355849609569435265506862474509454053212344497922491893071819431951830675006667928804253692385671085234092621128079126900709638034757207521194040757040239918659274557673070123394222881843522042307775303220878626268806275110472837526545439518184874579314265654861318582234565858585324330087287687811822909663087505910743448952863890622907918387449648297186928326219197233920040264989809543764997557791229207396288170098783381108137484215886680804197016188313362390312792055581630124677359195828490637809717580914586238547998834960311026228928773477918953899256094666687916586730787533785733656671893998386453724778778397151664395719901195017188845803454249466454127898327177506821940480617167366913258730310873473963951431614416439066254451255898779929267426878820354)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [27747505066844585657975389919941128,2416732202847186065095292228108,101211411068,401547308104056527483254398257075869583623388062014794423483142801,111411237527,102284432024,5709469946223156043013043959928746906203984540,401551526389979493926618490229699327352429080831466905642744779468,2179000561737624267297036571342,8544962708960446317239275292283310783046055655030562665350853624137282701785799694372061594850023,19798018802064361204413032713818858,2149321438326321377866848047854,10883961592393190390954299728041028269090018079,37635699906033354150689,92082574115,1897363773877926153129784774308131723180761551236193077132894044662643257835819833,730407739898835033814234972511647387161502064994325492,165508683494016832111194725208808362997,2466271571725857736330663039991,1137511580746470614783996993217667969980851711389373436,2416692306082340262381890442237,2466271571725911845520245134334,1328608593145873718737613368515815637423103]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 372273881054393253786720007950348935730139142394267384783422962398558183246622368848056214680411411570406627188490349695259268131899633034931636959759388922507249070129319411034313204808563858261466628413698537169523718566733521992774375505461422297269455760077153516735394473432139347600503487053379951524300928151585252728817806907539854760965035270366557311124250318629825687311671246981301368285984925569459766009810570120342093618755534386887073708858461284016198555238941118275688192983168971928490886830080463466340111923802823210582426949309310069573914172411287090696160109069169621462276495090350065735259106768758885807893245149562223780664778043776042146674514797837848762703127515165325621190409133202348564350142346326883748649803945359036480788558890535362310671294265171657905661772429540353361775124711421735949325499381364607778173623812879885231591350933370525179064294613541507259782918967755286753318347954877525674414820166023513988110065579275572613749162213885290826850114163284931469824137610645126621955966828753092111772764753050354129139314725376966519831443655937859311959050658301697833052817758473600724409526452977311461237804359915012993974669718531938733406262784991197104771702193179560188247996370427758933421084430676271908378732953352663196963690763878464489133770007541604597731248705714838843547790699423757993272211577899577057764108864988987151594667816405755529669229709639227824565760850889632208837949176341257670866669264987252446773966791894391651018533929655977998994365957789606923954126083622433711946752402684992405613138359885958371164218867195774830922674043270593651116303243360494041527311546749362978159791483707066378818580908111525712292804850424216305534261756128196532410975516779440073369505999207298181743664701321681026179478950684010366120152454067572237978565944177543763616776862140854689362239769129031390687435008780367149856501065702778334500153594364032905402470394960010798924025425719655526621263757120097821060379624115667967407538886469470553344456729432021593823274691109809908741862305010566221986467919701617306856733697973050093714181886594580629322286494427612082284338256086729566632543593665535332125439573205256713507917756450435883101633093146110332432400613464338902425376015207605701880663280257215896904963942523965538453897610346602264727151863491570683850698546940956792123744002966034087211043963861895953500825197020577123058287435933602772730158407760672146314391002567871028529183523408227838352504596262373436710115897791725009263469804758221688193559071557977756933018803485201223038126562681674858076245128400702796371162173685453067432401412703389200302377455032432812673284241794552121324778473135529838162602226223926489149773003780306837677327277845814404136429320980470639287078349388133492856457228202036396812802379018673357377168904425162)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3050424501049752422387882792051,2466271564641623431916009690228,301058098604371898172445826,233964330370480523301738883669832733832,301058541002038669656855720,459410703171527897864082607,3763492480381300654490598872240,2069121502376488532259658396730630276781233,3169357424292756897252252849400,10385851615283155049269660640613712,393640733709650,3224852227480261972,730407739898835033814234972466916098746024068641101308,547623098324477,4060598090105047969224826230270,3981650504696468991]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 52127577214690521172968811200486375145346319986645387561407458800603974830897746156798437473778586240454200239019592630804571183668918334583516759510336337779307237151207965308440362447061079493987686917039448791391796084547421191316765270158256696481387060785729194205537649630752889331481672035146765023425159830685450958432370770052678484283142267529445524742455772081031109640987256963475113843460548547628159852314761013800200424564708566999157902768803114555149949883507777860354387856023713060018598817317150512292440601772111282092069248979698065304655254404326739452334185694675036957915787964389595863227960879446353833759299131518424058788775384354335835039086573468908768780957942646848708393097140814845817439757801543126300947672679684953298681756378930574258174230610494158126670336132542235264810722414591993152776173265173346987506457549676069395995738047646530410907604114079051519490448859840672977444548649396693917915312532581938032388542356098952769362259929084629455162787817540923384247801016490097173894580882097008442017329739059901919890424597797408695010011301502863532228184110659250259444496786975129531430091751551341466412223017735514782227962980895727381522976448354680371657924771724557201880364158162585391971027771117067806958633558413280559368630415887982511282643903694073557589807632534562548603942929450480492699847853657237438404347447527023595842644009091744671167745060594490337435492023299842262863397255264765906247453085203452994685942145705067643319121641773359067357988642585913360112956870041817322250113821800026990162042981720546792436565288769038997046241411885989363658266807916604093264349385985715637024266837168371578770373623118821224746255220877420535268226758212241157694889059216287238732492871740443081117423077964542763488307507388743587273363990896789029206812721307774107360757559034978803673226517896382574778100340688406625315697530826361393634447481964362630840284960428400218845644999428238575468939509358926054022719315615109004305847046810351643286967704052092371639996392971778581903118544174890258921204121002091536651473597150466284543762787460118272669457285755623089425898757158190699861534833725679327539192148252696589869933687315840123198299484120980701337377988788646069698214603363460708356029507611937297494118554000547259576537894007461596059227245155867162734449856261221039294587626078389696871727790392862787154371477479148379819098145547787356881669859977987389774567994005698838489562695195634621682333411011296772361401078695081586695548351543728829090286275217895405525128497162362566437247846969459480506826637443478428640230458953213279797364749579342297450554869137573046084291541818656775017247986901966459718304815418819879112255336097466943594288950129502126582432211186743013557037269099841305881267677608718035009648471967592)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [275160580959274943604685319674409391617,295005647258146966304593410,2476113429001218344078231377412,251482546378110312668206597,113023686150,3496097431305398786334775842311,2416716486811801317281138251275,2846466286233032204,36750256177291491481101,102821303823,3793203032468739777818262509072,696982703330798930958641585321491863442962,9087618921352024811394728581338646,102823269912,696982703574227489305465317472948042208794,3723878398533872666537954481691,309522645683396082896180764,4630230433353635357,297428516934245611226207776,295010370129103360006690338,3733781915305984529824146789923,309521907705489559727773221,110339331622,110874170919,20690533973234595540424794495194664,4110115682525797128192438310441,2535609509748563508814213518891,696979375635865440794415236090391373354540,102284236333,112487011887,115168024112,114632463922,309517775202462680950511155,2535609512109710710468713059893,37783526058004213339703,28558900489821458225909292165797432,112486946361,3733781919438559667069225145915,3486308759976618446889656784444,3387146614605051960193750603325,20771693319789193640304440762832448,25962752021863400147132920974054978,2535592584787088904005767173699,261155133526665655663466052,2535592583753909079911220319813,113021457990,102284039751,309522350427347328489657928,3783299521305122741461758973513,3783298311640982981925326919242,2416724951801295813707712206413,2900663432448317007,77831965416836973018736117566436910860849243395664,2466273990020326953752115189330,30992789678531565876407676505527891,268413411711560619584591447,302259202013680962824377944,308312096280054001072412251,2139403405146746744934171711069,301051014243997462827767390,31732021037371931006566,36750112053307322603112,295011697808224134318659177,2179001774795568617424694122090,37767629745695075657368617030536486616972474386787807296657009,308312834257920928134239859,30506001942105612290022095569294964,301051014243997454774670965,110876399222,82955900535,92084541049,113022506618,91545835131,3909566521305732733,3441099793833662078,3909566521306519167,94768895616,3333000191993845379,86177912452,115169990277,91546621574,111948764807,101211346568,309521021829358088429115017,2900667845796959882,279293744178296237845059218,111947716245,116243076758,3441099793833465496,543216461878937,268413411711560621195204251,413470488450011326327756447,538817878431392,2139414284149948771611616122532,309522645665377284733540005,538809288496806,102283253416,4053725690921359017,101210298026,2139419128709628192471013136046,3733769825604958437173826885295,2466237717226872897385677887157,2828601454055200439,2079929089491877701312470161082,278081423725371495029708477,3060342529211794655077980968638,393664624465599,372358007887384040822150849,2047372673909416101696358834950747172673220,3477168178373072581,4630195248981481158,1916638458125018507984374061391177277511370,308313424607778891958720205,115170383566,3981650504697386703,3723869932510838033847187838673,84567299794,4053699299419363027,110873253588,305885389230775280165590742,309521760131528172884661976,547622561388249,305894982708713084797327066,30505942512520507606339600282031835,4053730104537192161,2525703575124884535462131930850,36601799413621196592868,295009779743183624014010085,3377255188124370147898277369575,309521021829358072054552298,30993433484724132335303426693502699,4269795122701571821,308309292032646041167402735,393664624662256,20771713123204816301605542233118449,4110115690790947402684741457651,268405146561409287078221556,327668424644342,30507289520649676335466994892281593,111409927930,2535602258555117275268959966971,30505982130228542017157719531493118,3783299521305176830838654834431,2535602259293131199588933605120,309522350427347330101253889,116242683650,2466237715898202841750119159556,113020540677,162181475298689872972451217160874792725,301058836167914263832041238,301051014117890070554482455,229719520333741153487623960,77050189593,18256308063624137442074996703794982,35274264416836689205031,115168155432,3763492480381408725489834432299,2535602259293131225977212671788,2466273990020489103136084236077,308313423688925805147920176,3733733552221550857218802980657,696978715159736631650144885105955707688754,295010370147111160102131507,35569466286038946715446,2188929472002876404135522211640,3050362845242548135563302147897,28558900526089675608296515823441722,28558890615315806407566541582210875,2228558066273594718585722771261,37783417958417406105407,4159633288820155353187686029120,301054408534926234663262019,20771544739177414800245473228101446,25962752096817538851017276697515848,2466248598445738116050577987402,4630248034129549131,3242734684593887059,18256308055159443653868521228506967,3723878398533872664338930374488,22717170371062338806881139238246233,4017683700299798362,2139420337929748923379275765597,658865094681134689894542967947734140196706,115708172138,261158970269176840963725163,2060181287704392399250813884270,25962752096817538833002884093712239,3763492480381354750471275681648,2535573240645719407059767662449,305894982168248144163706739,229723652836803212342007668,2228553230421985696149980944249,696981374102783336584288512231770889918331,2505848169197843091267099694973,538817876072318,4630261234711533439,3405119383649785728,3050435380791725033106872866689,15659604969511309263837104999995269,696978712888096815043700384670390925531014,3387150241382492785279350118279,4486062470865819528,551988664080266,3387186512698874105117072889741,305886717450398385488664463,20771713137713254212412011548120983,3405132584231770008,4630248025539614617,3367340786149004507199608330138,2047364698541441415170712255066095569475483,205376111140952779020607747143664015265,35274390528624593082274,85080409565408419409273415886410094502,3723878398533872664343494793127,3723869935315049426208776001454,28558900489821458297999871284516783,85080409565408419114035370538346452912,673538885071745976042430540937029080466568558887311298,3763604910925408868345191471043,3773395996563116707419159271364,696981374102783342633197795423546388780997,276875892503038181134440390,11062394778565036960462012813493161023825811406,298640689741153570307315663,272040188053505202720511956,261158970233148043407824853,464033369692118,4129922732009881355036944898007,32470161110855148247000,3367343204000643734258934487002,3783299521305050677263940032475,305894982708768070848747484,253902021312825652406753246,3763492480380868238557358757856,464033369757665,227301668694507496554764258,301058098532389076026005476,252578308395567444243251493329087109094,459410703171492704633395175,305890112173789270858405864,253902021276796855387789289,3367337155829698736959615801322,25962742186043669650287302456285163,2228553227175755047148752345069,20528215254728656816774550814496754,261159413819881673613481972,2268139497825436967144715753465,18779497901542586930397511755606577739268233215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4617255256331560138590133211814563142295812043828802747779743266343030562799530874006584313096912510610833183021185103173242464400539997733168830497763814213649827663620883460396504966540030900587787907074364466113736029073920425962039462554882086521537939080139067701921302260953661243765063470017852206928176148004934314043320845608499660913626183265418115640273800653380434301479925103395999195124505065566725224127970415334346532915874282704273348093115541684876879635070678038537696302954271080775090956238131595880318550479929799180399141263631680443464490510691652332325517507930600458458537334550715648619781504422328236438976395882773275502627576738208928928088611244087105102365873023490163303721037060088354377199939710912006182948316104455338486507216531170587395361421843386648264765451455644189949033316111571530595273484053294692733351121772314212741840374428499373768308321150918991539224897488349826886512188479159008834528464302225051049062545655894750637163416619356500924478872531446106373305911772594456208364526441607249749087857509751401245207854581663554258757685154472093784369232154846696668854256676301068109067790919943059946695707300309824410947256113508061023496951343969175524337613352122940972198390159983007139170068676852964816836524275702770180936484369109099608802059819632338207604978144330464775287082545385349158763503029670377337009996447920488110255498568863757991584232752957100024864867217306729885082263458054993921283162373241524181455933054329221224434967302206610986743030835035221750775419906495886834636441990648340890113056304736051423788716385439926281359522700025140269018439801231255658494025066863291686067031543738861342069977907351868549497355250826856826562381167062203911352037645180466096399281180436536655368428277773539040394859477531521753188612438237304652705957253384388708007484891226560824690574596167912989014532660341032666788899339981842283354444134230808848997514927212821236756069035037040802396950738301119025250171015431011814254676791108450345058883161567573194164317456049818318816756279459211383377796844037917765930986012842819142599645445518189225905761423139363313280001675828023300856970935460508576205566086312247851476541963230409257660469570261620564833780635292369784915042285171916458064599350849271695319923454417390086838699294643516234676600347795714537772441422248274613516444898696007973515526507830918483733466237584921457558631354983146627564943585318978586652090428429255825980458821785110330881702728539543063656289816740472802017987854406277946302871414489685771775122455398231177892857713992988884849291103144697838909896801705689383403560242138130267034668230447859109645582773026385968450834390681075200062932057068804551308343367410392167139572591218087139358975420332651856654136631040849165566574499346501133866196132402116641667397405726006208764587446924311197669891689429604377056784948250676130137365220699567104496981934640392714674465004424020734779671944576589522846624247822470947641726628746183782509971660564412547415535188294921612632194398275616604148242469146323713681852135646084416554638501391341810254027893486884190743800766486084626436057927980597900420928255401609613034940778525833838173930442782430226498494738118122909667850165335421499993079360560687053606514977959550192595355702917066483795889598083141220166405794828151218519058503162413339174272211822342808237852426657140159780979059640468362603235519730209523715417861022380445143707588152999759064759719635388769504005013033215240415048058148948139463174254528052083595268513048942090143193557337044680835755185459467852990873915998876569241621782361908870419298475286837919182424515684005125863482292928079750573338997662658615879622725106991021921511436342522374968484623365837549814698365638)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [213350911158652800849216742856032131074,92083492868,4630248007016650757,4485992089236019206,301058098586432271553435659,165507141783267514213567019254441711632,165506411458017094789034281427580098579,30992789678532008598214867998971925,29517763210385475901462,36749247195020614604825,301050276302176912354678811,80427705743796209186721612236208445468,3179184782133857213492353767453,4630230441943570485,15745023091536398202709564798879574753651923005,2525669720921750189614031706174,3981527350535788609,268414002115584923433703490,696962762638974782829834699979537490384965,5709649634588562268607797672161985380414724170,102823139403,168167706273830821572112055185643935825,508976661703661302822213715,80757600544266084901756893431337685036722810919003,628619994813569410913279514215174440094128969337673822,3377240671421092814961251063906,2846404714655750243,276875892503018377040205925,2069121502376488532259658396730630276257894,189425375231147869802389764286326642796,2900654636356606062,105505986673,3723878398533908695342758238322,308313424697861878548535411,309522645521213707139389557,308311653612204229507717255,2535607095586705494855033198729,1388512246455685037051962309169720999024864,309521317409670403855227105,2069142770024421090913625362110526580725986,275160580959274943605189786606227822820,3367456857047807555323187468523,85080734133502650473727616095751117038,27666474501114692461457323891497206,14273865431993353348070682093730044500532697340,2179001774795568617424693631230,20528274693987530789730627412203778,295011108088938316237150468,309518217924320462598314246,208701534226686264848368706165713475850,170161711527160271948743985524848072973,3909592909584800014,4558164052885903631,4125765703511382288,85080409446555291025315261403993479442,24989127030200700483504968248891668,32470161148255189768470,3783433712218764044866279119127,37783490024808610928921,4594166460012501274,33208156686498232375581,4053593749522487582,4486128434318416160,3763492480381300687475947510050,57368935176660060382219151862659620795112986417445,30830530399284500837685474016794918,30830500685096632955806379701868840,295011108088938300935805230,25475914766627096899847910121707823,25477232093217512236695174521985333,33798488866542830000443,500530266653338143456893245,85080734133506275479650433580506323267,30992789678531565876357098164427076,2387020436816935488611519830342,257530865419563517665384787,291385068013400438760282452,16770857370669050256147540917086097514274003285,10304702164991478401066422056655192,1388479008453439567994210603085241280010613,93179248945156726300742221269030194962366489598339,69792279033161854610878747357520046960989287389640,2535609509748473419240485951946,3367337155829698741366789118411,2535609509748473419229479868877,37635573774458804378063,162184477164676966329528653120705010129,114741616421123457884338242606159006992944555530707,169492229374474406633063186388715608545,251480184870609704674925026,37635663831053085710819,20771713134087215055784415351216614,227318677565578017557153854616320645609,302259497341747723753036266,2900667843649477099,4558172851126016492,3050424500902124420003460684269,301058541002001273374513646,35274444571820121528815,37340191303813672114675,82955770356,58490900147502390790198005455852804598,3367453216250228667713392876023,23041728506161468258095874416712184,151276704844134460650383278303428033528684333373951]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 375694979162837748832184875986534294002724453786581001114986887140342300847040385672857067079851011292551173369527617306557545828649627677856320904018842531689325881522089552875861892028359471920851870340006254430374771280149554081427401885810049852846930522777556801655621385037130650719746955894858344201095855604441135319852842331276574891822602140516253666885177048383978762534500661477114221666533012745104717431343724232858802488134843334863282329132063775002401652439909244575563992378547318888457822529451408163679463549171940539090284546075477003432529320388325378355441175451021092505601374843846467481842705481429673438181938318814390728127586771649058510723309307498398227834411400924416968362493481342981375228490179521115496480021215312981519660452041932256967254632885903898697063891120133945606219371097789399383250679569940295514865384177841966831924998134366037494586290950286775388731005076841535739692137040295306128180813594347084996731794679037377771708710288678390547872018444389520362756542008828836892225484268012722049252539752182231258821696237464097248634190766012030598917253335971108146070075211014827480592960249657138457848251317280824784247564879785702460942983378771702364241127228951484266782124756195559086688885497875393672252343091339513329640980393892043422162091799977125642329633866463937222457916299124091198556000195830242720944189356781612212774690696187118082855333595292726243178193934052404120501434221851366477062094500873868137420985254499699002443729034825878519789838928086200399387753125979676065373628162583282441623822771935493949110172795658044917090877136208805288192268325870140429596047103355423167445977994891548032774892027803556578969455782320560884225767103219480271594190359329955147949416816739733341607004090838870513367530631034639620880374132324413396918010114617802049707702617391227147100539702587898919770887102702926361858315372960445113615889535003327983298046298912455512942103860400464855168283370463137744695837893352852964150304019712332008325692788330748284185101649045948904275952820300900867889895864452290059522754699723642527013391837749295028455581549506137984757357485486648651719840599376022048157904345291817832257744370965581608373455598869320087189994230080768762378359824627914896646716769116932187280014548139697586275978975406377787645235434666448140053778132490384258969899099930706325216545141285996341538303589983855024596225537853184603128750338878680149038267644293149658288110324924892581483870865054143199196987520169093059307685730771323838612587128525677332379166803047556610242598978358706006892466456373961775049008731082284105817027518582772073762637491077694693916239963415249699595771726270098537663839306048271069303082015608001446356628776206576295854830153684484318543192130890514041635134379515138155041977852706867562379273304042861684600451017187624305555257770142324730909570847236387151488361713913015706186974278294916598532417084946408328596743565063455751105934472790146895257254732749564600837610323187956364253987132777199734993221383872110542009795836199066192450055369686605842137685910229725)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [18466394634293757363995945712143341366406683136,696975387951878086046353748768245974440449,102822353410,696982703330798934589699265315005591984644,3367308141019678125708655860229,2436534410725430145578361461254,30993433484724132335303425351326215,3486192702064917774345849051657,18733644194633106411679046253890978254909217296,3729330174547204625,472846642584082,225993748123297664182642430146966592021,4269801720039971351,4558164054496516632,20771653705711036570010122649639452,170161387157184811581522937942889994781,4486062439458413086,15165900697084577683212991300057834766845221411,302259497341730127272024612,2476109802223759482598521215525,20771653708129330787032541903133224,22717170354137377332263135310551593,22717170354137377278219939782105642,186110175648617515027247286822346824238,186110175490105579411574844420644280881,1393964741804221002479084519859043618003510,696978715322035523773821349377396588550714,115706862139,3387157494051966750919270111804,691534195341860557127450378257168260012607,302259497341747719458069056,4558164021478562369,58441194949686898072130,512428528081477,696982702843813091484814840602585442425425,472846644157010,163513948826715592325604758328233826902,23041728512206245416510369722669657,2535609513438380744113234319963,35274372424054317783644,4558172851126016606,33588581533914097254983533853284960,233954513109726622583165178580992694882,30992789678531565876357098969733731,85080409446566175637804836508893452900,4594223630059444838,4269832506096917095,2535607095586705378276464007784,128622001972838703565266767997045593858055806622324,27747218134252147841654,3387150244924393752633693903480,265991427100954327112653434,308311653612226236653705851,9500972318324632266921794295307588650710506110,3723995678507222218809292888708,2079954478262363281442927647365,3723877190198438995841274092166,261155133526670056931203719,3733781919438559667073520114312,2535609513438380717723344640649,25475964356764217491943253638814348,538817877645965,3773392363734387113647961414286,538817877645967,2179007819424666690570567654032,2228558065830872860816693533329,5397411971243194900738650048891019547103500957,69794999740409628959107060961391291217817891150495,4110191854149645906175587261088,3050424501049698372588841573026,3050428136091370625695794993827,85080409278156758284847949072724269733,85080409446555289696609179166680160934,2525689064472805861821340195496,2864621454982060713,2535609509748563508813944887978,126951659389628234818737558537022479019,105019397459156566454308576113694743212,1388501613280131897312077593726989168679599,379625583609616523757001392,538817877646001,4100197654363700845700882995891,85080409327713050205361769213288127158,2535609513438380735317409569466,77102688326059419759988004473973381822,11374757678449827597987998877273241634593217330,3837508939080604502,265995560126508718927518552,1388520224176756049167741869214823433804637,20690563683795981453724519863491427,1225144804480041928744989557814811765414769,80425352617808407616936885752469166962,1388520224176756054018793054992414407302050,1388520224176756049182942202581308032064459,1856657694175027646035717114083580578274258,5397281291516832851861497251232790671056608226,295012731618618159744031715,827643819040266311442262920089213434731497,11374757676455985554875236502984420756748409855]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 145758572137284441416515313461637466568400601823097668796913571114372036280942561327928465257543531879991719846411116578225573847905243938491229004600435126608579342157701340943387578549738549989536700308893780485956599382470482341645156392844842339279241336178228117379084727510109449094161770841975766342743315434972228351905134673606251506848713699809195794807777331087182404825665252883486770583718645680783387111195836205199560595061419140537361418273245058548784096902294085137170424549568441217547443870946444938936658437784590446277224806857978668203701002616081723986958655231388639243011413877668836588611571267095366298443079646928389847135460632234862858099163333113097330553419456427467516012811547659144488590830837602242239384591511354115327946267255474431081176940816133346308022681543628162994745085066499730765266929390866942090528434369743265014683696974530100153804972723523999887870081113763924227522429408392210316940504601313661678575776036523062248058345483781924460591768958963474205248538725835749146301998598534020220389922852366308899731661846950276432860065308119974628831326150631788914731578144175019643915577571398245026400549077026598878047079086473570231792095222347890356997006623675971721051333545264566721132912904735667430523951821575401622682125224871973634511877764090239937099613358309221798282510759060300584677463413789763734317723934003306877493905049201624285680896734847894065662509135936994404148413816159057730901935365745782557198553624675727127066714817977118669095362305275149177774037997870019906626456345834150011885956355979860235407027871928115418512161192778777308890299677458051241789551997523412534112879944120541295560065594948542939456650988117484136727560873331219815473551058508357542091638398590361781863926398563975649631415988321601542774181577344928100191090953707510790216279455532768336057613685974156874954132736546562323564303147104983200741633860822303893526372463113881705507534362993170923901738372010082176248473096861173158594493497614569683348902391127951214722378729446418297192838406516007876830869082510250896698049994831389044845416894636731963623008884671980199983176171621440151972244464413325513404932020048485637214573739633079295553705760437862787155321560174148338191341171785800296836400958027183077506685807290457930967489006975816284479713633640374286170568118495256116298768152245031965396907189985827245686602799605169249853316065163898318991229676207428982632724540193369586465155232724263043771084142342811774505095773270826614656151730691007592066004175136383550813179117059796522209841414030166640058494445997380387937138604494882922104242068156348264787223447038607241881164620578756955714931490595874846500758455769605572239760932862468921941568067126856136384772511839005084714708617545110942036064924708459878549203317055065892942742926478159651133983865110027620591680285324789524164274668093203438065437953661149042377474078979434984683690725402618941527236740579109578630321172618046335344556328118613140481904773725588283261114222816951188359054781457156400047070686841198060481288712188293903573138554660)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20771713134086034446171294494170137,19473341764272217500552294321593370,278086736225526344729140251,2535609513881156660471224081440,2505862679702257599573681904679,560817236548684,631625224633337783838457141342288332070017,2416730996873926539914798472334,3723878398533872664346716019855,309520579431803472500268177,37635916076618324090013,169497097677846010301360746454853229744,309522645683349901532929214,37635916048028336594112,2416681425749423072234569637246,37635663806857926155660,37635807867068273139085,6277865081356184566142751337950961747344009166211897367966,1393966071762452872272037522319671197081009,20771713134083672740419935598288307,169497097489648884506509942576294305236,36011359356102146694621,2228553225847157128276899798494,2594172349196967391,295005647204103766479609312,261158970827684766871887331,25475914770253874358691797645827557,2228553225847193157073919122919,3260969004758605288,2416681425749423157999965937133,2416681425749963750508109897199,93547479530522018366381437159627305576939253603839]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 17533506643568420660371875625266032874849693369019060671413823682910961767392917318869722805941150993528518043565782935243882042470045119017987561359763880783645846275226337012751589516000470406816699328574047802493844081981719329823481514821190936376129604147285567549289094946289175200772205667384637492028056117181097731497627084880607388313530777046349842250245140027591034107213521738668929230029346709199657012679657930885683614675474713709001512486422239001215966869082385095690806768222978125024692059600679226160661153713489640471420272401740661838652248420884927562440855176478533922590363144130636119360851546385456044075431727143298683600476582292206879529851760031796586055709372686095408447053157311551267177334516713783583096929353147277752433838442105101998944112487363152549840095764032992165039475394553526482172742410075880555131951065938966136291368202968024594920526312483559422175416064330141236805967209842233304997796523609304894753685696852091046882893148452445220148964267270903065477348822661150278665619737285674511151265548416285155361471831114944923940311972662947688448368617115319691315360916308215835903972892989651386610587018824727244497636037629326200756974124237949882009576234657760430897746897130625877194560428154471217968394256969903634455753858461120028380087618537442240174645872478614524978619701290888179507762049854298699865387607009289509033994920751185297089077071631491068729675488886257857801215650826867244509158667130476764968585569980244568181654883783484365969920595191113479312251783642106180781518191896425147354630201720154291108653918789502483335614911985266596845024801467538407202570675687545008955871148193988688189619140205925952956346051258574184135995967159043023130027819266023166361232310927706857515260817437894420722766013857679801233670556607240918735865590823027359496843187369443470042818374517816529568527575155980092648606076381848160611616309772261438863125083501474161968244254184911989181289419157772822932128510233809364724280374479194641028244265964415797603300951197074598851742700293626819912936226100363712236778577055378793946351672844127157572878269534467282878208295437555451289084191529806203069415761654558862529147966511615783188086315428613227806417193362154023829317650689682424298656952343261404410483421333654067306958460115198209946187120878252581376358538466007833580789314269805948036747358946269333006124630037865668824347746400802275878816392909741389563123532306322872918234219711858430463689427821436259126156010460693562155707932401808242947949061158910313374124138871889966137084090827930635444656457835444413019742724179477690853338746647516818121652407873892521004843467829841477143611188685446941531454844639828084628206820070679742845334282653621254118619968373499162495557880359512651572591324579525293950815821211424582094425413642339281414011541822343486085302206239064264907346504108708268711909289893)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3451292826074526781696164641248536668131281746662586879942788200701469,152007589652457156501589629229416287683902421376552,252570844993723508733944868938359676459,1388501613280131897320932553352704697343538,15543018744741609674927407212812648766518621822706117342918100470040237008295442161234,16772022499487229543104469770582475816322145877,2535592584787088904004961869398,11374605215990840502853080362509074617657335387,3451292822257975366803503291808456364548312240777658197359596684090981,83086567334034467470276515978724122216,20771713135295107641551540827725420,1529994602086104729265390968916284338380403,5608090207160797723924309727503687739593891820512463246679048278810255,49017127980445708872144521994391058717422170508669275441897107,14719695152566210996334826238598640420344504101,1128513115656149547521669260328633063972963357056573230,1897368296564417099020448951253208067564028299025303012149539403079552413399949105,275160580959274943604685319674408869704,137392573279148135108542838493700581355850187939669,231612340633084996300088773546150737052306206870018495132266598664609697537901,6277865072216803399581873743095860003256461486316508028796,169494825839859850747184156176257064834,1897368296564417099014221257195014279443832468954774076008559046946921836064448442,8544987143942413525496184420477018325151307139961292150267073506642855506173974509485510330064866,625360031945800685372474664073332945936215929379339034940406538218,7847143510185664860471518124028915652704592867533188505588,559522977759956526754149413464623114749983872730413671362857836543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 297353668459797121829514656987832027088655714447509471866163251730896432248328826034354990793473213572093567737551450178497291400431323863848196383676816584400924226156563442677902837626774504600303040344624199239546592804532812163373890835319980633214920828697090658626617288822653217562635894331167757739923188695581486236319687540811824441971758919164578043716664045558420978944073914744762631956434624354495406741495357904398485153680387918200824284652066830717707724401472554128541867332656497562886805035071796593625000485642985774913078982193412969828783192368315547687319581338042923364105872621292421195732869492932896352259332827308944051758829053478657963415527253859690935409454103619877532688962602608614091043549685686389043740829831987178973931606309936218603184139333453500501604189502736406641204764603567512187532043180828250169962252218786329141264111169946523857978418914697742063167258109742426662544542517160008723277942112694124998488338067959564902768165513852165827035309602363422127802102670721395256214627423207450904370564745424506281355622225853903005134752774090674712509671572945561551321075978985814808218336001682706867829430404464280051737128522603354021035739276351523904495437382712165804050673298540321145998519026409436800194544868776923831039687802704675899096092266934813782536843547355507576403564244405922564242250972739894162434887092459987669808672215278771704140818324061797053516356459529423477555866930660640369427462508705330467951359483303296321403555471443580544506348565790910797807944770768186316950672766690872660613935795865860927864458931184501326805941280364376632394481628484593634032914706896447355671549507128703699333915266667061224067310300756397374504110958425754915142351390080640464817340556144753566423890318827589200864421828609503990539154117945765618376923028476672926157008252220653011194573189089614013826772064859166780720845279103484299822963544907396733644174092448587456900320675403801701646802457368626179446360265049856518855760684901973940827973576414906116365833850168330051300236245702261999352164185018895301201684174180566418016251432156523559393438328027668547025827356256608712705146132114204516734486529970371441496215761305856379147772795827641259457186534090530576482637913465658553086712317249999705319090626771865945017116550486148310468147347895085774058745100758368196012221216055073823162752313397831122370018327372894027640015617477016752149694758146838957329220918766364381313371790165794519936642667240787182252701239255061782712318555270507099090530118042708406699136214040639505504378455828266313008487030034119238909644352349334124487295858349860523587299826547512620963047790597752314402625847433588662161005002652168679024885602904402430456165738177228565190414777954936724271128557399651117256783023144836753580046193031060)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421300393807925632531270097762796594738632969870608087671139377253,11419370043255929390374747372162514315795669101,20771713103860527412232169717473394,20771713129248412454085742837112948,2525686645587860659281306329240,2525686645587860679074663112857,3451292822257828244204077829776105311065076174308138670306616341340330,308311358410295443220341076,170161873994446093104884662605880500569,3451292826074526796670710773777184181802009318623413345882592808182115,35569538438201992585572,51428270749465576946971334227541936480376344862984091667440113,3333000207026233843,11419370043260716663063341616960096795090919928,2535609513290770745133011083769,170161873934985070762307389257678889469,2535573241236033216411201970687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3701139416101596425851184895799182479149349148714624471512344898351479991149036065069591336247246399242519103203628662962860215068897442521329018741147297194048828105312099268932134602261812248447953339652054669000584080891953979061494509166371442901760926337874278941876717597069314660001063894188706215532918821476394445570278463682911061820989685390801668126528552746253415718290152408247329912470451068401466627721528944631442884871320235755682032958417050389094354920943789140668146455371545572346206607030760718072361175059409269589457228395711750622437773989831148225469420914499519911361717881836524305771119499651795382046206802139104382019285685538503656140925669425791880515467454886153515452643500488245430662182882486506113487160720040176181226065679615508146887950520622120310206187799045518551272617604065084766857717286315158068289827184745517000073667221110291792533940804140313141736105164598377219298909689201651465776004060024272648510078700944761215709285087771529338512929104828457640196836294968854978166434955541280130331635342008230965108353281967449179898971082891307658846245045528406159754236244984298211381692755590914710549939988618794132037559614903279722776382824807630592465650111381389879638360145490355681661215010483457229045188142153890456588402534535937246185760900480733584633714620919379319780879522828751992992439419537546168553806767890442259845513294915187925769805619080733715161340616210242749764098970740776097591650673000027173566025416521997009706256594894264897816774111326054686262115828333541875184733464624379351252425029690414534126857001531216495555622351763340985980768038904207034379135468985929047721349073984118589502743212253732917905406492810120312837512144661868518361280410582844747544371013066061061685337317640245548439843484752401430707311359477373926958499451221191442566409395883529666912955882898959435748881879710062978100089855547261903497200082804471187460701554522227448161492801626189287724364137507541818920907071075361236184435015298435466977051803083678245530458465084282045475990549935862099538399011012683421662032570675165161355200103156378863290320428911099858091492514034201078859980281374624196205871435285972133520151028320346706113812663856118962179748859613913980919659998538603251238815251466343316685839342581092116917126639345708618123193115769913286630174276341392060768739483382792787024225733374560591719537757117212080755365839969846259109758666230238778783967000939426728552730930502411196345939447832122567220035618606127631152372475063738797844976443577492281540720559364614523012442231255254272229456689444427902809780991425703567024102941675605405096909412896204907481544617683871772677279854388049984951575047248438289953565889754820877074030396020288562753581522386465752917800896402384269810827344087180381181)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3763492480381300689676313403907,4594197233455866408,20771713134087657903736380098126411,309522645683371894986711712,696981371668616879535610481117577068815017,421300393807925632531269705749533316898237345725412047077400552113,11419370059213399892184681947863272733923812030,295011108016880720856883907,2476175089826243235139169100485,295010370147117771401077452,2535609512847940792173610345167,2535609511667114938090986906321,250569863037253999955964889059222495973,3773381483992360453135567299385,421300393807925632531270075984725111798571308214633212037973844958,51428270728506547252193360210954744991903811229119389811254268,11419370059878419667037950283540862679872349183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2090873375460997608160633079444485286166300868928672942081361186876165401709528393467570671184721595597802022760289854409413640050105366800030060692526183116754950553424620468608158871047076776032437167552967418847493598582480146221203054402404240696018508364918136402603261675570533298150451555999753464814656654565910785706512110929322323856145677983068023508994209251471474963689776858217031436460976539201320015141673984459686869441153976781872778076713365723892401588111288008972905337488018756597603076594867529794733393170086931942930444196934345182155722469835968312952678545968487754004144378006009087471467823360914491752384974635019875539786757581388093027348563275089546725488446819695672555425656514623190666273665672854848594639868739969563211560224386598991483806933549882113397106021426077342046329069539451305339498271149466450347971597985004894522906732324526517484464813885364791533765223380474147265301021772235867309643655663401153892580690301481421918228908401817257753880176903751029125469571525186177532455267241631213755533741294074622240225954185950412990109502681437947977015845956157423911854414982188050598118907778499020955879197650918357730205561090331442617906504409317674715852008829756298824630911481083690127790789834279995742203509711792016923509986652935686625604370057520367454114639711982041731561820155555048895619072232910849876236792879959882825358034607589467332395756990358489007215008890426195292922013761971032695168510268761665081697584546732952824368702927263067141169275143844262025902937725633026006482849617365115405429585075595646474758789491871041254270023172553786501889744322139833026157202597177061735485431716234956774150338818238654888216468692386371966560546639868591279029705987805457844571428503807120278772717840102225513556383512058578310523035527711011800040463771178674601514205905841051799070209275443263208846248376338666577414992260990873876456829424893094566374020643313525158775410255404848057033608736392874981785703865028445347379451122837533122388974124440498500689656799755873117250144785914393213354586239649583057895358446199044937233007855519353714724483346482513504045708320537694975972077942975029139402685905829951221660265889593130826440799516630871359833872353638353228535973822884865718743878646362078418701896041107280199515658980178571337960437087624235081756853654992417192434337862434773919799052719209275070997680635767041872628337172912281074460868978254751261858894639989725259204212578962684319659402711144414296986906539640413249482759246446546133161872388674762576663122182204250324260276320600637121330299574789267762323764404516999825755216966062840493252339334162185886262955421169367748079577589242932892928207003604084597789859122231905842610007411203351441802932336699417304130797417518852018327834704359162050783614974)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1361274370817997264504687130654354963309590,309520136169443359844508700,170161873717110042143558576968635262162,170161873717110042143486514976281896156,3333061792829809955,51428270728506546939852259002628420250887266218469498892494241,37635699906023689299363,3387244546008696476932430701988,51428270671633305778852510891872681786073618702794282439714214,22717160465124173262914251028997627,6277865079528772252568435620051095649855788268721396950526,309521760077484977357628927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 183583593955079736295865652418183569253340144839643625534741427474554595427685838331454769667325908857601873239456221690186602497035519716951757316334940416101520630985729024938021960484074627089323339634406886711751104994149236827428347362219105793480812503733477627233594739735456876135670964323640597129173446927464990382672751226938691857813082159031149600121296460154354215458790741378999347634461438798304091852334627816096060263837285981553551251119419675141677243458438460847758383300886266516906340214887992677779480634136336167241641759918996461261901518845091729287770132287674801844665993943349763745647938718090374574149461871536316888333279304499822642467155664063470706141834715644814065126427407371302292821574425865968631158338190207755810766929029722778137340413363716433454623045593191869404890692767647667990801096284848968859794339253399214320084427719379342250663758465620936110502124865903554858122555784508583499026496428123393401156710316629274539502272792702151495580146702429790885620687227353269225971550218548245810696336718618876177964622937038322046666428154064499134125991862381833826114706480280344208144294649603648648218762912245417739105218999067457773322997879102999173024406360058563632179759306673339631883960619050015375958060451593162524045177715428132079834431154868094287686530098732347692039606779772030365220753084541640655670369178867966040569790193848985181428413377093049912864903413085419603481868839458145942234207532670182699857491802017576945596372097369090845090349977483888967986144042192076175550810710360593795639520506025253137380814158496209642928000711310357626168846831676353493268609161999652716180063474620131108449413089046160256459152720119986569759054817991625685144952488806682070970374515440070659917536537082035031736653657666278911259332022917966198975774759267501143850212717794978331833268480552332126019214214307085505629988632924482729969004852672796704436201376425695045780455666814507369606968437613596355150323986498044288239215431651691810123155705975664068101321210308558510105485006505922463904217856646100509135816494577772688800866409743552576216149491195996541012462131193686684234562335004091288072667845015312732929556950377432550109020086350220816060061238214551124041672648945069201640598997232338405635667367278287150577635129252099841972380154506806638132738256496691858901855603306562869338728486797754000894122210951962816090352283591748125576903039944580810685336392779532485884708099370411410938912413066199824255128915061449938082006564941962396206710843435928180281208940413966387801174623389718953201873009433436710198966553895211467491911354834321634848063587819207320883934315306077491294188469017728973999487781069539182303370523899528211273401808536906058691809778483796)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309521760077484973330572800,6277865072220862521786722556263286556132184054931428648457,149556000185673378618320566381085599249,2525669720331399946787579733525,673538885071468251790473236818424190048103786871170583,295012141214655439283824152,295012731618552189046367769,3621195402294601244,327668424517150,14273865442630990773737380889439085324204418596,261151591571659518334740005,538787542869543,3050424501049752422387882272298,85080734133488141592878647091749594668,2047343430893508856515712272018072604026416,34831632655246777525810,204710523310068134973398582521862104627,332092512806452,2525669720921750205012561241658,37192869922289237239356,37192617700917553014334,272040188702045547884979775,10385792154261403776670171677894209,763336834181757950933133055620140029828610467394135619,3723878398533872701730648794693,25477232093217512236695173716682341,6253255345617897765342564277861657689165966622008470316649,33208084960996975355512,3437789811860597550020850246670929586253841868523142470166407253763735,35569466310229545756312,20771713130459698934467073844192923,3773352469772257303688146200346,696981371668339547112164735785372838668060,419648862644433228085607915580566262947114077458363803496870225883,6277865076971010457507698964560765734226365482271391524832,573444381025829781552142124894382607536011913132785560787172412980839136604090265449370251842563653150719]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2250643177895858623749587596424173655285564878068855181899241594950249221069505883095460775871223989460601886870060625948869791446462696183505550342333180001670642152531630325356369376865890501630480037064989225362164981228983101022725564671285278314282785234208002464967440923732167999743069334442099209413627520457755489322650217006855399087100807469585294228122297251819866705529861413004095910130374288219556813814257749989692945498181357345933727909698331528766677553492951682067010128476220914865150993279637209526493347606563170670858332205240977119354285814536538052701728380895957847454076386402911193327350858851403434007197542595883099401482658369243696498410998576757050664170438805083417191086882788753479524298421615632392919747479957837659252182329621327733107074851828064031090380791115892535492918898903915249209019408532096910880482045122325518622326649197994902329760859409472681139567164899644382796205014106582305265810371447593749810731539445596106436616310480285465478742270985929590728127716681932057410700808489827085428721705288547930124192948554250749785237083144195232035614625848384995720663799306760930757953521061721389011064351529844048745181595175599344118747947543877620447181745811019962523129252148710163629750947168273679448797805817765579666716097364993761784116192318650006087064286871631318083251559821361041226693227977271160295182139354671503935860504485459943929351148864344966998222580977386143799284722311066496935989877600844794356277470848026757716764626475435985781964056977604557272975254913915895136264576901518791293059728519061423010639828543812591877667478143099116134566095340954994501242990172532526021321940711500422643516265059226546076020218185047006588034479791688441079718681412720172980953130142591062424143807470087911942001602008512007181632432838297723277330553383540834264000650604986083442138916003102689596131805477834074858813790912613123354156244479878042268155322169870144274166610015791819159250923034655067690579891310478336322848811355735969142587641649337321206281805020413557183852629039479846120186511453002529561129953836416649856626868503868277696981951193912856388558588937621537774538998033924258227179016740092615775426487046470854293561600212687969265316945202806879306532579830138450853788863264309930533719419411227011500629008458556162397114615101881919984926775908458606301135253821261908111735297080070746815775951302746620394638947722411501809354096322003874400023043722441250192280773559450108136210372519012451326788682072248736350054004635895945135133410882329446901976937409691924634624803040735646148410480837208118072096066711431037370691542252567403144077893066867887372350481387564016700975210700219651821137693833762812138780676430114550130887261467342873928049496695848008916317342973838852262988949417221058826995486520196917333747593453128914467074870184)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6253255345617897814351202997549524938450729841597478250645,169492229374514297495761654409570429084,460792502717740967343929578834423710598982524636965611489490020536,30506893262560675186564740404750522,2476177490852416044204969437372,35434113213,2416732202847023942105776171199,464029343230144,464016995133633,36011575443127452575940,295006827147071980487452870,3909313615108516041,3909335605877942476,3909313611885717711,295010368921859365391837394,3909388382436468949,3909388382434502872,3909388385120889051,481642735675612,3909335605878335711,4017487970317314273,4017421996933458148,2720464469087758567,543190959204585,3909313615106943211,3909335605876369646,3549128999011887344,3693384937729829105,3549129003306854643,30108635455094245337333,3549129003307247863,3693384928871459065,327677014583547,48599925352684613137680439686238412417377302391038,538792912627968,538787543918850,464029343164675,309521022117658833593444612,538793987549445,4197618765568026888,2416732202847744535641564784907,4197618765567109390,3332927621004273935,3333035391398324497,3909388381899204882,3909388382436075796,3909388378676406550,32469800785501563267351,295010370038993982719666456,295010370147111172987037977,261158675986180504375535898,309521317409705596817254683,538793986894109,3549056431244454176,538792913152290,4269929250501568804,4269685155698977063,4197601170159839530,19797929617176841428231210399312173,4197618762345883952,253900693057180352771139889,3404994012745967924,551988125051190,309521021829217316309444921,309521021829358071515523386,393660598135099,2792522055609624893,2792522055609690432,3404848875600488771,3404994012746754373,26861179837974454249800,26861179837989486635340,26861179837989486831951,340889142700368,2792563859868559697,3296967015183100243,2720464469087955285,2720363298985617752,297428516934245598341310809,3404994014356580700,4629973125887437151,3404994014357367138,4629964329794414949,4629973128034920807,2900529283439929706,2900529283439536493,2900529283439995248,4630107279459363185,2900458905568946548,2900458905568553334,2900458905031944569,3332927624225499515,3332804475701963132,2436561009454662877050690349438,3404862069740022145,3333066162691516803,2416674169685748197033971165574,3333066177724295560,3333066162690599306,3332927624226417037,3441027209422121358,4629977526081431953,20284846014734398791044142944168340,3404862071350634903,3404994014357563802,3404862071351421341,2900529274313124256,2900384138241255843,2900458905568815525,2900529274312993192,4017487970315479467,2792522048093432238,3441091004450417071,4017551756753840560,2720464454055373235,2792359320372521398,1862040760768021310176846817722,3441027207811508667,3440890868369664446,4629977527156746689,4629977527157008835,4629977526083004870,4629977526082480585,4629977527155173836,4629977527156222415,4629977523933948369,4629977523934996947,4017487967631124949,543192569817558,543192570931671,551988661922265,543220756851162,3441027209423038941,222465965343991384744143326,261155133346521670568651231,261155133526670053709982176,295005647204031185825704417,295005647204097173703240162,27747218096864454388195,295005056800169633320151524,37783111678449780795877,309521317409705588227320294,20771604159083880686265386021038569,309517479982482315373717994,309521907705524752689801707,309521907705524744099867116,309517775202462693835418093,309517775202445088764471790,309517775130387494726543855,37783219778036588030448,309521317301597208548682225,309521907741557939702278642,20771663611648759644268030440974836,309521907741557948292213237,309513052187373504032680438,309513052259448690256652791,309513052259448694551620088,309513052259431098070608377,309512757039468324679854586,4269898481625082363,3981597727599241724,4630186451814722045,3404994011135355391]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10645326262664118571950069836665032841856429843377559100689991943324077206576635293718760448740314025027744674978051691086682172207949594146852922209624094893970660674061415916980741498077114062015634055616371029131459665075478483200268459130395899583317911044247572079347720435900622071888060405248353965320573950776007565535795420755698679809308077498122901526509983413423206895710442411632736495658219309203217733734763804267417948942554877687906358053926465473241621025150853266665593101504833357333776394843741799623669350304841738232972272355991106226856427523131221755192630147143717747064556542918552108406720806559981369282338998326034244966372956836545460230329006598050093064938142575169475473282908852717010822151734725610971877748023482694786420281638944006573290600545485752432018833006388795957418925478958339861409454052480341702529231982054729046537956237098204813346907234690716850253490070141481787146741937384058644683603777135325142084731035805214738262776040048174431714832789726151244438233059667310270254798770678415108401750260750800470305630723855427177508491351746265955257061565852907858790111671602974305460280234459087697113509759875014498570461648934188194351194046388395423278349816335689520632404973605801881712121955818842697316474022801060331305979955604119702962596790754638464565125417058386847651915194891358264753972795129104791023020528175759668463381081394966494304800514820045095235379130008314587212968304362064794055241543189399258241572132845746130870844308745779529476179825707060053270236115783458328576269391670805350307927284238731789275062874892158338301880578865719882032951510724351922478467666755387793439091183179221965066329395142494595954464075160074661558968587209053347023246214253518037950061820845311631913222603745684019125296621200634015770193152421935070657178811350095681082776708340407212183896537617478215259555269857456555060232600815287531916061133420708189742730597076501448242259433704746460436964688643235904154836123836263494462508982252243932350938120302548771261714325298003138516451075812971811471365675464522562919843936394222231195014372740385483077543894789039465632274446197376180956891933822712108079251481498490472384903024409658545383115273914228117118928803142132324344543919174317501465658488166732923115285559648761612843521158709615319827474643802064257776967800571601436454457097744597947426207667143064885099915214457989533636079271685915489264238242010358295227461895098026283694004062162872685953237618604314961068974030944081895870146391360591478413683819567356739505594619051438034288337058925577099770764997602394714847044258984570771083100855398562340730708607392514253860714139953328401555155802511617008461062968159458146090161944072107446642312770744177867635744501987522849269232424088896282076749480463538510745402487128212433525939212621756886367661741532612190787527139602583997357384900291188288320545117904655734322284000195177751187500906574954704295875229461881247568760857641761334786937767317135743466359090089641897086802023050828146546176189729974252401008070821547500261262723444669763828482451433622139896966996146148645003213549218538508848158492501438242870511655326868619030632351896202560316687144552270826553942961217276400215327644080325698905712826163232993578510820725707377692991179895282846933084668602718210537988825601881277875565352786444579973367148)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3405128185109555712,228505427822304283288054277,3405128180814588422,3441165776610732551,3441165772315765256,265987294922175630145366537,265991427100947726281353738,212794558642941571084331531,265991427100947728428837388,251482546378114711788464653,268409573888082164520528398,268409573888073368427506191,262354761052225871796808212,34831632582670418061845,19797929663126354065530604550760983,267204780931709796950387226,267204780931648221076171293,552017923549726,552013628582431,552013628647968,552013626419745,552017923615266,552017921387043,4522104459341277732,4522139643713366565,4269929250501962278,4269929247280343592,516831403190825,4305958048057797163,295012584026615990944999980,4630221644776745517,4269863279804295727,4269845698623711792,4269863276582677042,4269911669321378355,4269924866682530356,4630226047117830709,4305962459794516534,2540322667446676023,3693261792425290296,3188794843963337274,2179001769039697793960267754045,2468265085219908159,3765255598414244418,3765220414042155588,2900529273775860294,2900529274312731209,3765255604856695372,2139341748600321390945778543184,3693261764239567442,2900384138240993877,2900458905031682648,24794892168196845513307,24794892297952102754909,24794892297952102492767,24795396701105000196705,223678138114639618760288868,223678138114762767283825255,223678138114762767284742762,280502669871779273676958315,309520136601859309996354156,251482546053851139497536109,251482546378114710714722926,280502669871783671723469423,3693261792425683568,30107626648766975486578,3981522957050456691,30107626648766975093365,223678138114762764062599800,26861179736819384494715,27303361114260523231871,280502669871783687829596800,280501489100014571170835073,268413411711666180753926786,297427631382417280946875011,297428516934219210062244484,297428516826132819005352581,481642737183366,3981663682461051528,3981663689977637514,3981663682459216524,3981663689977244302,3981663679237991056,3981663689975409298,3945494130235157140,3945494157615639190,3945494157615573656,481642735610521,3945494137751349915,3945494157616556701,4017692487531309727,4017692479480081057,4017692487533472419,4017692479478246053,4017692487533144743,4017692476793891497,2535564777426914143719394912938,268409573888082166668012203,302259497161586142177209004,4143764709392558765,33945342142012089969327,3134881389465742001,230931693140413786476227252,230931693140550127529601719,3711348761387051704,288967807336567059718843065,3711403721937431227,269622632606906276981484222,269622632606972250363505345,269622632606972247679150788,309520136673969689182350021,309520136673916904034282182,302267762383909433500445383,3711348761386592968,2576369085911149257,4017551754606357194,3441091002302933707,3152834207538490061,3729294959841913550,3441082206209911503,2416695927988831702742238636752,233959137509047581510133877564958714578,267204780931709796948552405,228505427822304281140046554,228496573277049315358845663,194651372802356177241942756,228505427822291087000513257,228505427714204695943621358,2416732202846951884514156227312,262354761052225875018033909,262351219097215336421567226,538793986370299,3981454772028713725,3981632903649831679,4629973128036494082,3981454775249939203,3981454775251774214,538793985321735,262354761052225875019606796,32174922995128408386319,262354761052221473750297364,262354760872077488655477529,538792911579931,538783247903516,4630239227298982685,4414004872534043422,327677015370528,327677014453026,327661982067492,30830738376838321070445464707148581,340888605829926,3981659298641619751,3981632903651666729,3981393199377558315,267204779508510738827094831,3981632892912413489,3981659301863238450,3981632903652059956,3981632896133638966,4017696910007610167,4017696894975224632,3981632896135473978,3981659311526521659,3909584125302156092,3909309213839207231,3909584115639266112,3909335605341072195,3909562118963473220,3909388385120824135,3909388385120430922,3909388381897632589,3981659314748140366,4629946733313403729,4629973121592470355,4629977519638981462,4629964329795464025,4629964325499448156,4629973125888486239,4629973128035969888,3909335605339499362,3909335602118273892,3909388385118858087,4630177648204589928,3765255604858530667,3765464512067808109,3765460114021297007,4017688098882202480,3765460118317050738,32173914188804359433077,26861684241140236856184,4197726519855426426,4197862859297270652,4197862857149393790,4197726517707549568,4197854075283450753,4197832090420259714,4197832096861137795,4197814485347740548,4197862857148476294,4197726519854115720,4630212839019916169,4269924875272465290,4197788104585784203,4450068853925096332,543207871753101,543207871949710,4450033669553007503,543220755540880,543220756654993,194651372189866627919555478,194651372802360576362458011,194651372802360576362195872,3981536154948086689,28188912916191249410983,3909531332636322728,4630177654647827369,3909531339078773674,3332995813542210475,249909873458461736281574923807824292781,3333017807532862382,3441165780369025967,3333035391397407665,3333066177723902899,3333035376365022133,3333035391398718391,3333035376365939641,3405128181887937466,4630116081994836923,3909531336394419132,4630107283754331069,4630120480041348030,265991427100934532141820863,265991426992848141084928960,2476107382894164710101504371652,3333017803774766021,3405110588628544454,2900529273776122823,2900529283439799240,3333052994590616521,2900379739120741324,2900529272702118863,2900384137167252434,2900458903957941205,3441156977833552854,3044734649991179223,3296967015181069273,3296967002833038299,3296966987800652765,2468265085220170718,2468130931916418017,3333066177722985443,3909456565845634020,3693384924576099302,393660597939175,402469307427816,402469307624425,309520136673969680592415722,287759176700890805498817515,309519841453954130643528684,4089701713528892397,508035310169070,3765460118314429424,302267467199971058545208305,37783183744840985619442,2972668251002776564,3044796222643252213,3044796222644825078,3044796213784882168,4215745300034661370,4215751927169199099,3333066159469374461,3333035373143796734,4341859313269091327]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 93699446507487244950252140992247114069819681399153528952000118455312724699425167632842246716707797099694295293939180055171580523982541768323986760649749241728357273367048704523060479650136355068621676381830427628754812537105875831942164497958636113185590862002193744397894341803592636521240476427409518081695327104532287891848491300976232116828396509959275228780953165017300074569521737934654260806810373823317614169770800204938036106449863565373157330064162370863323656080740674046441795276828152581824819562067941310854699820815303146343309610950470742576021370154661518936699721616761448656467156054784112090797940767829143708769446325781107925509798659144824047548391306056997683157569299240261827398737496108321410741277620423130576231316093330445428881073613831995322862476660284555393220258155614504785347885723285690842226991461005184668632710488160433290657227875760311108477627789954100264009144648650842443912972258461076106866525925085516035189228710955163289085033680716874579247178311245926676472681984361088110668699644835987795686166358010136498863097990834636001287700672267658766897131791078970494064726958695805601938422478782069125206716716184341774409208998377765402178999382057765594612573138996382177826394417104993310930429290244219437573118740090236245212702323003650177936509165398137969547948948829370640959105918795483983118570946226653752135295242374232001652919342797026385567083772051736759377692291183999970238768663931256606628870302047110935771887787737953652346672704489885809947115294569108958423014024068721276414821697457650536700858106125577278585387403200940140578469779796260413699359181146719664754171186187831078233871914100261587433582477081706616138469567465985889911391661355398608279868043975081544817196320617175015276851306212541115541015253311725146175935613948071406348885904760265468619298828018505047210167245540054163547504582402840761705320268300522225262429395590401074258404134093983397302457309420412825285400779361157398496969170284584816956822958824573749604617067131222252855709427878757476653786948154912018567648051234784426694325934111261034458105898118017483058666496897806566618344929154690254037113403706834388082197395050252795491919636590529914867986683260702868658339613284620063980419180055311905359750963948481170248754015798129127279395913248177845658597478888236543778028556791151663408865564332279683963114639384617328708713774865898464640953603684513332223380350086209987086906874102462919320480955078906824335724724153568390073826212841464396084420795751685170900184476028722356986571307215182550754840000208697105207074062430719865483075778589039875346597623390907163315626471789931364446804927736674123568306611285563572657425643309259365845979426712408111785854246125841376564489951585634946938098869661826314479389439399950526041021893288352492365079792124492329299304898780631941404932586082865950265091043216528717645543033147615935497881179054811663874950035224419740673305503688574026360822629306824845816848629928089728245769128354404059006161837097240810284191153882199028548867755176890412342409563519068538716375585510808193746016539860967721252045378915391623601428212872899019467008174963254287659884245338316324157238566472251461323616036851528992568035960909317562863440769700657526183919553436118179694563876951108639488866828380205282136733602764298621994042975255838508535225902842732636412978205932910239789571641920500324468466164897874084072521887317798863083719908660661764122050465944311697232433990889056966240157307855717455619151337281081287794076437157510490077579110946669007432480529641333873686033942375794187806152395922558570773631471496659059555171999247331635753575678619535458473331473929459228215107463078869989516864696902568963495552659644308183759274253667477290656721769077409922163860883912479148643079762037564950313534200908355070)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3188920201175378944,3044734620731452418,3188920188288904196,3765464516362775558,3765464505623522312,3765464516363561994,4197814496086469643,4305900887143361548,3765464516360940558,4269872090124397583,4630226039601638416,4305953672291429393,4017688111767104530,4305962468384451603,4017666091199179797,4017666091201014807,4017630921591041048,4017666099254078490,4017666099254406172,4017666088514825246,4017666099252243488,4017630922664782881,4630226043360193570,3585298547746286627,3188933395314912293,3441156982128520230,3188933382428437544,3441165778221542441,3441152570391604267,3441152570391800877,3441152553748605999,3441152570390686769,3441152553747688499,3441152552137075765,3729418120178445367,4161763684406012985,35274102256442300443706,3441134978205756476,3441134978204642366,3441134961561644096,4305931677227494465,3441134961562561603,3441134959951031365,4233768524702362694,4305949251964775496,4305958061211135049,4305826106662464586,3729365358919298123,4305896488559979596,4305896475406642254,2139414284150363155545570815056,215211524550189711525489748,2079920626715704056644019039318,2436561007091750084027724606554,33945288105411482233948,278081128469113808173673567,297427630913880183925648481,288960574339203587943443557,1916636463795692325614072309806430837288038,309521021829217317921041513,2139411874859382312565744086123,2535586537648440792181857594478,2188929472002606168336065113200,279293744088092273029688434,34388009956585591942260,162177823979665749057713384890320956534,222468621639056402794032249,227299897410698060177747069,227304324917506126621846656,1881862307326966142293371595913,628617437096413976125208966921281306320816194844503179,253896560878381844193488014,253896560878381844193553553,261153657138559822728277141,297429992673582371053251736,20770930606057578788956996522093724,215210638998255837792578720,222468621639056406016044195,2139341748600753815682359766183,261155132806010540784626859,261148049256180663871876271,1584749446704686358186202901683,27303343091059478244533,143569605772624238988365413941470866617,280502668286327467560152253,166828499292906827820227497280958901438,12982267469818657986979681966959808,143567333845580147722294597092966444231,2139339328387931393361793920204,24352170440183073254606,2060181287704068120257170517200,17526062023222714032383129681833170,1277700417096770157043178679509,261158970233207414619778264,2139414284445511014554293710044,19797810703602904683453160223714526,227305210361248067991776481,261149820359863701973773541,261156904197888751336828136,2179035627817570763241108286699,2535596211121753634608466636014,538787543919855,538787543919856,538787543919857,295009779653006064391695603,143566847107383088137523667474357595382,2188940354106518711008780496122,4269685155698978043,267204928253599367701540094,11017771450274985278399935019940020696666254593,51427118040398589714932668124116292084716548461016251502308635,2139310312545325496947902655774,69792323650986470628474864302194222360875791461663,32470161141624292912417,295010370038774063212277028,261158969818808070590868773,170159033932141251440337205470414122280,28041321078955369508140,162183503628755323419111549355014139186,287757109908769475543444789,20771623968550035493797628031806775,2535598631334360073257549311289,2535603468218824695829374119226,20771663611648611601989458031815996,4610297368436098816440732274333162637112740997869219523907,295010368723722972020092230,32468071220708540951882,170161468177813165923924059079623650638,288967954964510066754923855,1393954106114065040293544507804626042170707,15165900695090572202071140444275536405828611414,2367204931050850553443844566359,35273904049691459267928,2416681420877915364313713782105,876647803271389440741655637952982110088539,25476598186909184560250470242626909,295010370146974803480030559,3723985993964836054261940628833,9220546866848326504032018803593122535940049342799601610102,32910720952708175342967,2139382852079269301783479725435,126951740568793924174657135591415557503,2476109802223452991498623004034,309517774391616823043763589,2079954477524385385892320914824,2535603467922793871796862070153,20771663609228546569633141534502283,2535603468218752640433017269644,6277850110828690433699075037393116337434977442547296251281,34536322565486465265043,34536232504485276036501,297429992673586770173767064,4269685155698978202,4269685155698978204,4269685155698978206,4269685155698978208,18733469952116583471795121380267018381922282913,2178967919116730649118830898597,148219307371725046228176305033757535655,4522067079435595176,34684058707055683251628,2535552680641041085551484874160,2179035627816958242905461042612,2535552680641041085551486447032,1214212565989171578701220236793348524649914,227316080436573298571631918611824422332,265991427100947724402306493,19960030464274294592935722260114883,186104982232517322365671068917446618565,208701371739604289151116393565360369095,1465838286044301806773513760210,2535567196014765604528758205910,263305840324865873680411635058270443768544736991519268509434949082,1393962748205616195613820747478534190673374,4449939106989616607,265990098719082874792455652,20771623995146403237001125813038567,20771663582629964478425108410543593,309521021757291681923476970,2535603467923100116571523132909,35124870803259837328881,2198842661361722366229431201269,20771604179638571621174652308565496,163513948826649093879038051512513998331,152007588950047889452217253181082104753582970285565,18466220345254336047934232628509693877485710846,2535534550739288561905228000767]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 50307668735698882595448321426471283156488649263275783564947239654571321447247221496132017418884150930062218170856493783266072300322800010743486092193795412555048807537090084260698173637233948579693114238474754978885947776293564204412940946632892851310468020519475234690273829146885368283805172511403631599958883473989875082291852896004484556704552945272252930935973838286127374437074861859099932945132095890103189695166711388244437175219223204301622159382514783092270185385705534443972267530839122584118165954165356239370045794607506356177883790803009712831785374457834881719225223750218687845917746350235247024334275851714442244395249301034077365348181275065225115315051530918846517978366852907963303096222958177150254659140304573268086289999458470968981851799398760305381537422415334446194069465998838406327622003801889479596004705609791240973229770340166794561479614669948865204216070853785906728859639555815548264295166337860507520655805443262177720005703857556931211825115248851841157307357310756502092193535430387531302049353178693590957813904095449309586567855982606456107477610233255659173290626795052196468454242846087875866513587766935746887000902797623201295085979535230049735673701447955453882521678089896290111861074469749492000639324851356461401705050906837796817195318664383911746452409880377929976011060643429926942035076881508047977108943822305881485760512438100384535532797177989398281555850302454935495725044277144168531659567898478807322334852970154051026709044502024826096226512883263732809772000011276289544639503973590268891665495227681550392335863751535848384233821475170018461049593006646108599594105945770089050713971611604539952258341908825781455758538598245515847516930254660970858223634021772282653393266787260038996660142057785400263454756190587890910420385077438896693813015119080457655446263621446209518912813829569157919749027451906708004334356300529729983649799414084618378140438760267144444533012010175090780693522494116214385381034089293981392473552078141329100554356537036935311342444017569205936204696082309130024594653452122576897314382295342273273587755120604638068967689857056250316341972128343697284660047369207257607596793568307251927103620394870217097330326427057851751352284859720330861527812363855328641492534076376247593936536333762963692712503444364062007452023152788977553224813960255635070894129257283847282677212397167886622234868650176275326781096338942153091791009981645026293935758791820126800689002717652407315254343960878343888346695463004760695513973294223427004340661702184261732059130441029396962696275129071837529698190804616385632346916217394067469467870137170500282129303906318148451237074334684938631822682116987570399698425149761478962498096221479512385196456336654551954174106425251978333808219410430196709694783672327452686305998717185563932637996244787477074763813231920710907611230393666468752100593206728345227928405085160151087433271887267927697021473912921524684871407164318799306693884678724881358077150207632070205380305780173066041960542709777305001576117546656133692691747367710773244571381526961535978437986349677494571421697907516463758663419216210184332393629470399050278409354544770877215082782744143490637044816002569043797723479181572566941522751831613885304761410234858359382876382609841791601849749508480940984295042189580996063900416696205446368931154292262206283134759251215978937857260214715836215796580771137411241086974496022998280691409649593623934618620085258441829530736637)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535523666421370264075031686658,295012729672812405223927305,309521907543375366842166794,309517479982480116350463499,40926506370013943599285686644836671580847764581900,4269801719767412237,30993413601521029019040276230549006,35273453658931121892880,2535588959633141468272687066645,309516888839801699788664344,6277748302985281048061417749747586322911205166308800245275,646562482809313896656526867714832270247283441518685726,2972668251002777119,14273816436651943170311017570728058301887458848,34683860315545277476387,32617572777710674947622,261155133094205713235586601,646567598600284225628326539919906808849721844765732396,25476598186909184560250469437320750,33945288105411483807280,126951497169917125697488933090860084786,646567598600284225629543524110207166207327476614868720,77099207280637220042652293924205931300667986980593,332092513103602,287123064924724094276169424281807761141,281706577618392367849549625,10385831768338971542009828029902652,156865780270063804130955979597775646589,2535598631332954807236491751342,16877005108871725987103547402497967,35274372424055123095473,28558890615315806407566541313322930,3723878399419406515654096596957,46807490056940041001691788594302720950925171027787542939742186,2297877871589615669211180838891,309521317193497604560924652,232514868293700522504665689248781997268594999831134360721741097538907594829818,18466302084807199612810847313458456046847307774,4139811735620833014500070895615]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 64247507093051070543359147663947392594012362505616704950770875373231087452421713521529921745031163767342464393065241181802168028822114151323925018827363439789771708634649706117057692253258205003965476947176773872941157446016952204602359329064469180261760676806057291481288732191057259889756906236863584185337450059406607205977121518861586836443646900782862775100296558719926874406805375226704140020069714633272545725505711060319198587021089097487293580532885090273145851712326588667828707786921510840156936914408105608804757693085999763486791338084145266288936320771041083607205332050058325130712752793754125423059712857458613587946450538281041917042213228715248299029271642745432545790923237488805846873557621896962225608530170940187644241709123338565848827101492363394716072241670369397437799494297123046993602838276819811791010172691235471117247953252530465645388806823616813327891276300498434977009843539673485262403998240839034880460989746856390397584828252731976213420605771540912324466273545207502156502525414117676998562422800892789089967120706693331309938323379879144532551456002456180854069974988430091685252329697172431335344911587121559730842208247297049502456145077776323507523185399956614036403929603113724336900826375954000766791873099684120719588469713827175935360476887929436400404695515543264545580415914795244263447993528062097672301229226514818639023635932722699090466771082289850958057217056671631360487298456880622674880317532882091704094303337360579732100399178199549552020130742165820117163159304841392173938244804016248513575575029611258797653290549138047876637586595546228281387279791297872784024928462161572256194078217776687470216218598170750928334334909430158440193943874773130586295179141095489388991682884471284319898054131320467740642072018329746244465204626964295006584811064943887425702890015906316639908203282032199602011331086731480841937362423824933685695354848514249552767219625418262413883292537817916115636835143769604169714138562972618451235547289698458048606384237373695500364171627135519941732905364506940761364517035880868633651917994206969732213324915203634581101882122397737324073939324650584799365778676360758611365605711757066635204084046572989383906675787569487044432950834697739435502600966147141354127671175168713356164004306010366830631162408291541838820666055600193282732080044074266998192064618760925220290028196851831951188165845773244808762303395902520115918825479677892611651813761125088163205466469250183868890281185353206938973086582021804554040808167596541981551119527985731606130035635285823421105698982109450994056554493648126518783786212817835023676233874679146560245294770141106118429486698947066244490907746231067378750361403991197606940492783587123435879570164673173632588929280836514704165305047621818520143269107666381194156700351025314770796048577539566429049783378914394362716153426479631320638633669172989)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24407338781228873671429813041810481116395631736703936393516054156306460724,3367337155829680722555200909366,2060125674460034647933258838071,2060145021258005555851467173944,36454964027177931059258,11419114137624941900703133083550569778146455616,2179025955967427240128372191300,30254461931863394758727,3783433712218764044866278076488,28558900489821163078004112544542794,69792412859413776463745675897662757893395793227893,28558900489821163078019504096718966,28558900489821163078004110933930103,8631781203356565153937626084931049159615101482900321513597,309517479045548845933932671,3723878398829110705291095978112,421287335915909808588854786222809348220221947103651354393508098185,3397021115976288838954561253517,1257898213499792208667982180494,1393962748367885433997987246779476648931472,1862040760769246302469631127698,3783299521305050677263134077075,8385842514888769350011391796464587887539433639,295012730825764712262676649,20771663611646397596335467165921450,233957190387823319561273713459530182830,114634502320,215211524946524076824801457,4364990335613596728830167833987964686400248217827969642682,2535528504485831964019036926140,128623563362609897829503705203651732124660272771265,12008493906012563448923536118919363,2179001770810855669714056523972,2179001769039679858728206479557,267203747914057069894873287,2265004514635143648297930482963120938234060,85080734153315734698247934338394599638,178940502614072778361286872,227304325025605710206939354,11419184925000570179506708031067646754269442271,215211524946524076824604897,3763492480381300654491941318883,2831084039182522455194362991921686900746061863691591926016923045166148997781827814,20771663611646398244932978344472807,85080896402660028639841881043818787050,20771663611648758941677901268857067,1366659066207492733503746379583384257016045,113022578926,297427631382437072156176624,30505962323187913631267886192144627,1214212565989171578701367990889923564482805,143571390723706983691033610798794289400,166173459780890634394043350048433975547,303463109778391991545770237,309521907561303985727090942,20365975771641299059039754670256385,170160980676984584779034500592588042501,2535598632218290407782499496199,295012731618618142563152136,2281419161134938358446809888973286359970058,261155131941134673973358861,696982703249649489134168797501668012830991,696982703249649489134168797521465664581904,250273620558495683493507346,18986494603093320319665847245746451,20771524928510009045533165497102612,29731394652157122271240154400572045499338397159661844669313302,227297536119247087384539416,282921259344760264836657433,1624356273226525499034433761562,263307447483625409515562038925353832008036954843067670325570744609,1465880602580131108274844872996,84416120135610191061536125089752264997,85080734133473633745173506402570383656,2139414284444898456829077336375,13805123954671089712795924657619204723710249106728727409123838344154231120,4995911432091107407918998422002013817545339217,335269941387546923820774488437419279383557651174961490,3089870229954528898176172409048206936000191495274035065171,28558900489821163023960917016097108,1862077030608663110708699836758,295009779274655323624321367,309516889110017677432467800,261155132914114527249051993,222460947289092198444577114,696982703574168036743981425088598362337629,3163444984616396346147897526386936975879096725509262192993,170158709047117440191325819968521384292,3783299521305122719465619829093,28558900489821163060016111441391976,28558900489821163078034907997385065,27155877354625513435501,696981373615817339210677008224256149926256,233955243335930953367348563525986169205,33913100087572523981766689873867127,85080733846266708632088552369308709248,28558900526089675608296515554816385,17850540996659252407963183596745091,146231631844632595875175642670782001541,282921554708838226303332742,19229903306032594525466783772094856,149923331716555035783344524,1023675710514405512932405553099498145329563,36453720791757076967838,27748544975168081707646068865151392,6277811187746981303486732624976489637457873956025502577151]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 34600373973391070168570887955275295816660104129947861162468746162921230191231514137497853723020252009125332951166114701262839975810494036183009081696087819577171147423252642169274729704224222555840113358429240468433678191775995068542747649453362659639023891062609041212284752747352404623915851698196404234332029583934197476937760080844874726469553154633386765075511794487453298954173222726532412536876883657067035603657174222293048157088681100986614368852131341162130186592528900974992939708619343120066775095900310561735197091429508694929475078746744459383721369050767115087941663817527080186219963299209874742500362388162173513797231383042356286055328173699512762525739579060422034932793379272874219755515878949595679877329594369242500948456305093829819198796018057186564965644047602687849953240325441666679255096968136917945179703414304995579189368402545690005798097823887416875601206282196152162413323663461011793026277793521730875494283377362240653673113586768743772466345612769273617897459753619862782797137978826432184054892694733392459440866529479693876601680219274818968951406613983694425007717794772852603011961983541148933209350884742553769508205683468021567482033632081806321636089133130059052750909256463255381978920863492514918365577918458446703950558403607605089450553731444378682868412183036961967153418100151114810716481680287379419013300887114854072082561615177692194953645776663343511246268070008438641106028387933261233783800431269792668913587536430358959606976898367611813633766630400743661394222916675074223230816817232837057209705623985203947223663033542811022956826554174715004446022484884102977061943247050169544229400861363531202121724937701130097184515046534074130202552894623147973900184862448196031564965804466923830444163018406434992139322185771499304659934329181325727272177163098175890159364257853922151104597665723488755291556345447090241801366153964927381531483789066363982943681761199686366604539485839340021631764926459738490111718608014427221906729917292704715120850476399816137734728676683720767199715019968887451963540815836047237208149664989675133673312183596045715941102818930947745112598954639050764335287209947300914972313079177973908197990145170624375674026825358079078708747603630856059407697856587881153424478051408145964076019424255008101167414847943087341915231033275001493102128125361440758230325699803027228597394832033931492392220804499635139488023282105840408499433476191627589452312253532564616593143111092367304641195303823512386561146289147424451922395031649601728793947217844240188734239063963388137310517420009482418529629274900482073268240598719883001726270983089357337549171503578988046049470130258584103167295630806920312677673197209207836215657716451647726374270702905810530087837804765039994838296747224337488873485400750171933147986573620053070491386894946582908783039246244221304584339141382372453010739298315125414938921761278877101010752361659832850620324013245475640694352057955153934275498382590392317191359935185691229247209456566085826949452188938121046999552782762196635499190647454489738115468591587317267695171854216347026851989540030009137376474498681804334450196843610370612604)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [27747218061667197399553,2535494646298489207807038861859,27155408857102856106533,4995911440068341651532254238135991194928853631,20771505126306263556753721259864725,18012364437589522808855196717822658,309521317247553995839910596,1393963412008169172878099115097922611327688,658863765047480833564429114803056401855217,2070073923553399467178153259766,421299389349075267984132935474863579123764506285719335492242912005,309521907597321788165468966,47209273371380900669013376512655070836852208048469216739603294,199128551020765798882272547101819865832503044364224574576524702600,1677034467512700373543152785162905922909066,27586226269962689858565979925820353,67599937363292345676968962969742933156915273413575,207356073807371829093047393014606618357416723692392473893267747812,29075095441968912053221,162184964378315542895138662998074635238,1393950782881340830642710631274303458817003,28272680745730271893215175821994684628566549486827860606993158086989591539,1393485798184172448825360554814382775306847895315879164697300898276678984055981661409661039615]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 43173265816270377934816439330966099423548382047506903817365595917045685403673333987514554513450028079853967644203889477533656539474112236040109313140550201996353132135318029249748683002326473927175362336864044872676040754778913012421791790413317884661758686876885436915196387163922926494047093773666714800474174155161751789793037635546891181105636314542517288526976111866375281602325808796242881747048138115327553986823824172068195320266717956783674812400454582237977206652147286971489544829461593898530665436675745047904334291426143120001358613929955252851432236121259353533641109916015097787813901750469099179235215509182812101892255057579018907754686362595052750707540903291831257150270307285573775085733748075690290483865842816156966389919934278253311062633969258348259855805880127422817654065810104065879769704101264892343803849269343718237048778637891389273450842197633813035262387418579729598132914362680459698001966745834840014874202553327816387274533508923073481140868650722105929652093421550307657410002896696749203083379322912453949289500936861264842453652618936297007048116739201446141181563771497963213802047373468452612458763470514516365425653274695391847832559383206875674525526704820295858810575496412688364742792634701837548172147365756371999657414830978805446147181003912851304177179855345118171479046436638135699373285308686316933843291105826230124105969720274704086737244644454126806208052400991383157906201506353578336008796224013851332451012973815403419727026756780858182146896614225312773815388255632760158227226733665896078134436212245696599960722382795695659822523027504525833482152452669898484366157590479513613492318603768479098803741544197491644971735448434669092294550620794042253236038722501439066338651889486150180186611532709906632957918436851543748775194384728102746026775498395399735201983245889871432943430965906130448081117103380323443784415439621653273150280258333772107372698869687863338738128984412561186039901725741016698371386308028967568872994372098261101395982815369358334153776040427366334435360157804683289566822637751761564693397085937872411155298096206517394665289795151906930726203623633410724101103410528068840104485576502142916430635038925330083834218361717503919133957659000768886054704451754086781745020105149325121791791001065898329906820058151850754358403219451304700314973376241868075822976450775044695179389026678485755143144720671028845851062504980191376659048947915616882121329219417054445110337590452290317090131131586024061305259941737728734999781472989712659852330200589830231031589639433593553657323380359569447008194402175787758973612162492012173182198692899306097280760146619356028329365496648956398444911948574992050048550798260892536058055092237091817960272199276066080059972800600870985559901492144013100920684710600247545407851670030981204604460039160418991348683555008440377656223366963807164338004602180)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [46605739850488088163911457632454577244855824226584004597265435,22499584899867781521276012380454729592004622561411111343010885,227305210901653616742773831,309521317193286483294434414,28558900489821163023976308568274031,84772670804908591281489503530548495017270800299126,1263250444722801724452028678094396886660227,8251972704830270848738650541472343243308708997,84775302320069925134263799067751684794426485159049,2535596206102581891103826195623,24106817195243239460493535981349691203501870850126762821989574,83086567383558113670627663942276396239,85080896432399607344208680686349726937,309521906696472116562375926,20771663597138697861373962836718870,34536322565486463104283,170161468227340440968850270882579363101,22499584887892601766744852334934299332808212215447596283901216,411048357058066169668941090,30830530401702795198805484865238308,11195671072365865904995880461569725013209101628,178940502614059584221754695,263306242059376936600746661961988229005718447299842464842330322351,27155408857102856107441,10142423081118832404282480452548018,20771663611641675229852597520709043,8656079630473521679771842427056182313504640133285105022401,2608731556228710259645387854905601871064748849572624562918146429929316987844474326,3195112441032377090959294149211881747269919367818250175812033132934640,6277832133989072081537961047934792472574125996755506738687]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 601742923586241432849041252983124948084626653360645291171229723471576556562069768846554437419770677559070032602070822052448091942911636099060069966863559054881396705129040746464040615048672459771983689083491551689195476020227888806980599222041597283630757701220516203572329060671795396741339422492779135492604318383486729770478540313531681143621670526256974649515726563302551237963302986004534621168613916622774223725381582077399112652788757734484857295060861544383603746810135029110507888405074589668986634131312979061878899788239743377046612575200954790723546811408427291616488103855991354631589592046945783449472782552300201152539914147557833697667104684809248198196017840235161116674924197622731207432388732382755697218049961743884876404902826673549457970988161214084508564752549855870532960740164377505978024827313760335370719145065970850972206734884694991609143709298307737245684876490861392887413663344144956873853812758734291082691576682494027480744992396773741639954489407180726393675852830050809629446829574959222938781074655144328549573133423651765287092841509459228725726982544970039063530724229547303047161912733078780532830753545070246080832945323964683012900327214587617684586627949395351563728985879585029844768774408617132728925822968030708974364049225957390640910823739055240879610789482770775953373913686739047416830104537947700065046039291148205073231861501275671060593082753143507205434038288779271840094290026066968756210382045629265479625105146017011157131730866940226124042338171890396388845506364805825073026514664000672800008786540537639053296157310139811022793106610995039182599085113468699515586148732535146086545631969344121673533185163579290025571509622784666690583006538035358221910102116573986413048586463453720329152940438280754759369216812718302290064274239901991691468341073750911419510062156531596138335415815167943050356410021534453329566205075173942835140275111545069729632419583572297154905036996909159080305737358411292393620905762593424435891916379833780951558728954399948842805229186830498224640791468696825185131720499362296540403442573229971646309742939414720279384063884244527851625998802332295076537192186151279474061715734387973922478436680198050676489494978327537291485138613665988544403976225875932558701900676382031926329897824001663774965649033112839116044041022037881161650986971246216788125476346107330618987153780507782418387527630592646121990238771529077147457629901614690038458073372833677692384570913789102352710520490008431877048957267494458286500818638622140124137196878649108255920213980196038607649144069887262194508521649370840540394029721596677602641386368886573860848279085771639838120133732715423212751558105332360610804753266503077587242665084682900693938711131843084991660674972627845442914729070832158022384113922958238213669727025082331441883050150531600800828455025844343081656357723137104019982381)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2746531358385327364104596232252165668825943384870292469334,3050424500902124420003460167255,2746531360212204410768224880006771709721297159440208148061,2535598632220308038011507193438,1143432118660357444349727765742275932859284320897414751,3387157494051966757516339885675,4215745322583242438,209001578364660102021745465770178552401867042612913517350483310350,93545918293216596827508197420268712624887538693904,6277748300793028592057752212767532362521371870614023354137,265987294922151439010510645,268409573888082134455531348,36454765969963087640406,295012731618341065364518756,170160332115212391907878313500628924314,209003185596988408034800063317424943431637152816889917538828728236,2476148492572930182280358279085,2535567196015630330859840878510,2179035620733156281831045216175,390010092973109799288337772615564297497015304964203262450906609620,309519841453954113461598165,29074789135630457386966,1140438597842485982512474215918283443395719188227471334,30507051718885703751330304679917546,2178967913803419855137935210475,17850105160760309445463618707535853,285338961932618752630601712,127328105762894607212401722150944986217275121344327906067730527275800418664896622957737983]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1289345875677220626400216689821334837094539697557473261268848147778269858111691513385097539016267659662809603744441684484424007949465306594124986730525113397362736742431811231008077410002438570352487456886527186780082291724896399096059985688227012891553090683175358368577280897763606066812440311592527379102285680206642804713885514249741883675981667571434382319513732782965255858453900292681512158048647812550687416622055139509503293535005051425291818319318440800755617680221423389034046480407768745295319095587532749534971923221269983120727679445877944987883346865172356934900200833665526243888760830293874057471062719997662206909359803254404684873249048929400035754909623666294699715220185520368810496146681909817389956474792281659995711809333997297568358869615231728450444100380804597680660645663642631485067843159011631354192730609398941519558261798323552982046192579276615766593230246055579967814587300048583506227044372952876727006096791628818123088298806279694709540783327806740509515350738784583093302672022114959696018384174225857212144478869907180533414485237845477417013806960830989501461124590528974306275816615905768575634361749543932051690032333285696374029658880199731252650031135539587077078702688780808538915936513243261804498700811764451962325190552404225198682473795937770554814096810385604834797501509880448559706633137873240379465149250604517379847866713812227638410406033802676739804267555579031111679414800866451705115948249768736797998955728489413922469669653952858255639783968158355061626130931116150976312958181347201499066244860721913348271941141891871461522112134698527625429704529862161882316517002712403991976449658224323811443917913242761625193048912464032537039335670756152022868071747162251290318175828398113568825584398728078695604359268316366837663459244907956368572749214004391427282467380869283000607155518409547648964018542977929415520589072831685061564100778941145027362306340210677318140537144755609538641055610530555373380638281669140263667785767653481352859379571154621857347956465544282246810719759708904680866724829195704994740736566925651831600748080577565804608616743796846809035332386972557774494750507272972383981590938846682657255323289796001079088758718294702195971141363305801872773151630663848024333910299897816518692468166997669343241481732529774788150644540096887666030783381302743375257246589921361995840107084557378912914006669152247208890962602169911888752142694239753237871246592980246117922635215417740038677495000000427526701620292891483091629595024895734787350089375344326401318658554175649893274384816942701438729057580763905274210698085384135625159902405268909025634489786460623713863705677015570518187552894257816913985111473250619969447690553317394891541304419083881531213059005191453365545439961694359834637710033797589902839999885793370761442612784765733608497048842533656859573364249545810004393315265470524697576777520)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393962748367875472442148667154574142257198,9679155044045136116434819746128889754409285818,170161224363048968507995225404590799131,284130922385447976535472414,34388009956583444461880,9946818448224076266951494919852163209087465856,10142403245063541571758180453595592,2535598628086219735279078095308,28558900518836120690575755157486029,265995560072326957819902414,3486193907448872413047189715407,19482031696802539780560,4512002142250029046374938556478572675106456201049351305681,17526081796417994928203347501464020,2416724948111604731999782222294,1366659066207492733503746379576787187251671,44195406298979098023337267412148158046426056207039624317942233,696981373615817339214071695524770775611866,20771604173594680392864454817102302,2535586541190810320817108826591,275162771528850082796306746579377600992,2816208364499538223740325801127269824240977870499103746408320001346321032235366881,208698694233674632574857093867522308578,335269940183197784102156228704765849290413955933977060,1285044473919315515213890987942162798754281,1257898213499503969488221256171,2535569614457565370476894108140,46408252830416907549367883729223946505039462808057,658570182937877378986816580942228696264553105737726462,44798400426347992025487492436647073239077083461101883671591423]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1745483464565056958186541587813614062096444816523336296469319784948725091795617075709563073246893365386717610648433407949388974277121970275518863196928118433050114482724605184193434532834735400076091770385550634997336863606085065828232977651697435218918981183132653313123714965421128579733063905906868050439002556570271459995569747122341518755820834883771529427777064579725725996847264913875411611155081829104072086545437873969674736393309539529726880087771896674107682572298070691005807490618241874718461185888376293191629681867246398680518811922005604612182699048909866786464704777481001411688227247626141501420550717962665720075341356006206559317960246568077648399217465992078504810067063315713120611309289200641048284217477603967629345266192168301250094736030428102565057172442446337155370029501326556873232439556313504980160000774572673228945675411754129795379109941656301109064973922976280870656855986397804173114313385934171669440853314809801012850497794259182552814478612872435810682804805147273183183850119505539106723907097036299935711538090602303476775527546341238452042834056463114130518816114166382424699255454450919661212235405049039988441967254695703186723489489729077646038081683044624461642735708485405883481180948592226219281502268108305007168006261088404595414324415013250376274910681017781171892454186458807057722925414614438006496057738222192966518367177480483487438767264765475614294564260113077028868584890724323879771642240613733504158929454954847789493688938112800405052286463538593936636249916338875427788288682315374303314348928547029211487323473511447603464929682735380655214836226974343777960356167535114436703567702685382837186692610741812392997051696565232399342250437701307704310171089359018080081483943412228329531605314143193442116940610355459545607802731309392540593700054199151426901725386406135130789099394299013806231564967149531764443868419296165833730724861674934669831461119121833887291766455441489173877375692793000264581489405524314275970274383052491389987422284855926667982173778913132923911627331909790182971545688836749664373119148901006879117961728315479444242806784543617609942903370143522599450509203371863474240595875680236361161470791812696179166138979671026216685093113388875333667621502901561264742066724960132736924039756201621246503964422495466552458933267397502880009682875056302453943490068643041636436207552723980365275018892898903081068686979936120203333355777746821504435960757647691533541773781487688402767535915987514672483936496783672794939651284359326136212693155661260114644639042463046911649294902452501639663472900249313070814938432913149601868288630056899198990344412660691465087793715001909557892890832809071041911021009711676198566689888319163549769056567085523154955872277117640910812889469279099234320735149534589465194656787154902850381271452864931530961435062581656281455095980425980866168632780260562798770102435965964409524234289)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3763624253295746788246847109643,1584742191379025358923307432557,362212724250218872731758671139257342196261764949523060,25111374188183779599370723555156005633183790428690546455657166,24307684450774516405057208805890137930279158759927781611977423,20771524916418241695876078283930322,156864157677276160919544403385244990166,3733781919733707576651456395991,2060145019929353439854069300006,1393934830117289168279579051821067371821875,3065326351671960914500796453947950147513568442439149468582,24307684450774517118708283065703683765192609012084869708561319,170158709324451071824948981446293863340,359219568896959735714336800124149298318769856109263793,3783443383182509027734415424436,7670220970939005715025654682565827765601258794039099903793327524063887334795094718180645271067901369218677706,2823644389938900328763048672260440635338371896135655971900188557684972932492082172,5634847730651760910395947310169456525146070601511229661167901892590591]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 24059176108225661795741544790436789050057584768558040935801273148458767262168221075868271785245614865429994124279973104775437390044075321031263106860032639963864214200633765103274064990422104226268268080653151356351007380391955439398463965535028559739987080072919410444689198692581930334194661857444781233756836472723439102906417953097953738351664142958281906732618896783964190481128239317027050524947533021047067856790595401380072592790904117963066453376965418866726688281429714762686112144254076597946827818722009154068569305014816462571588151866131559028633566497917469481408808128414282070927070082798539868332921029403509534721259593633961087139630826276938369279810537231262738864751787263978671365294425808145581144049557684875097823990880966096165322070889679554709571979888189227431964342593238907215450439263941704266667593146665421387355599408189473860192922305466193271083572959560202042547427703264925539661768803384216718105207714686463164733497533327364895274102293615694743344113176891658689324606343237679627203738739157360866230428200123800770750004088032018749671617147200661654108361705021834737648216351413899295264915240683187678086028112614261385942417470123394640775347915675922643736835667260835460991135704719484015404649255833816431642405336554228263076684987535060542001712522807069849807267978102614520554582909719276670277454644480278916071474200801025708534272786461574693674149803827254053429000135478141969714776956766918750806544240340975187859187901016143410765524057460379453202168389748435572057406291930435041790990183918405036048703376433679556321869902592681782327307403627261890536495136698446425870473250396529216660609480359955906155808504119535866149812975832442633014447905460551122719074232120971129212593654086448477123197795455225538425447646429258778895963773823251526671581917984789121768173408673998243846395031834209324632526204459809813642913820307335994724936395365889338803393916263433686385045518880458869300236085410821084254098038232976255085187989235234569493577976449584722065602419067328125722227667661833418725115816844236622176797051316698757607194632110529356340115415892480159334194431184297308194848219962756970508473117082029054933658238052181564593612323992328723728834149980571357281152559248537354629849500270650472620622792233340036954732521352836000293013595966220116497508982601727943743839508239053929263147227860016490312965889001280929224984311828782025151044745186660407255664804006435593371735200081649873892282691310571206750433156789800592136341158318064703431036926338382598597832549411960421100772053605704280635666117703638874626126924187494617537725258432136949196324781592933730416624326771881400267382755206972306399686779410156183769682834979971615732801557192496680198589487752373930837689139223992691471908651060089646454480455803402495933)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3367337155829680722554127006758,2535598632220019807639113579562,19960030355466986186761991059455022,1247988647228101380632052513966,1871978128940227150820040260794,295012731672595384574819625,34388009956585592339755,30830520495764186554687263879347500,3783299521305050683860203846958,374185345663081166320897974918130265269380939736595760,10660888785588778901054776067967741510870908215,116710520058437399289785226970012876358966353444113609876344927705114215890264,2367161403964789185943174790489,3451230286053315031204413055474696390146017820546452652175603708476802,2416681425307079708164027465091,37782931523471180512645,25476598186909184902532839894859183,1039986664816476110624374850135957003091390,357100403880018681821849231661388290553565776394804331636951793144,1339510256959229231974047556741453926678010,1393960087964564628497744230891551770066431]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1125619711932869940646831855687406500841271300242610163274549403662194418655227473408642265914459350356491055893442692270012183958117982842113661466225323500555728729805278051604503399042037292962419167468451111686284718401262707159896362378172479704737408789399638089641443491153962535143503566716648335357292940111845533620059880159893774941328040285362676717915511847074092409299526277693126419998013651131389459631321099272305239990174843434846641622275991145734082481197351221681814465107159174655808269707764518928451833589836168403057772226704463549617144582631502293485065933995031687948543947359611216643300247658925482985558256157609230692673667938856497476496221299570930613939361758956669905937360359055538768137162025788759536731034263184314745878024023025076247208797238424089341605758075806600724442396614999362239835515635324192734542898889851071450082702794951495737493269816142296221800880676533589896942322786745401025240617071726317331897154810565599614750313520230305007135848702364881372533528167252150877301117377574560758172640662150136481271580384361774539744593302986869122569506217479379013423378419817532079739136700642440639140978843491231704385109939056224857672809119302232182103001712079395338542311039507727948864648922686344332230359278664700037888762334595235755458712832061474912070728793172209233646440782389009212538868474908771352293404898457724323831095465116521846300567819252865793068268996691294940365226778339219142836920901599478354494421736821190165691962174760746538404936022209430224398489801150118683236261335773202383681400221287921338940409461674210993990967068724645127563928417706250449889875105360404280473728195982288208801557428219106725618415632943602833004812737768971822411975474445086324808282367825740038734567074075896804782065308977949554761303252807110117023055897988911662671699084834693403131330993846716770184574839583162091697418689636084917254454041070701495228240625524630165739739335444850027192327790187842027896610665004542835996911948405048767526868427705226077811912923217048569827899843672518056221736687586268388157111528466816595553897230568475651355475340361735687254193164315121544733708260593616271766092738136767696442035861480833831348678769030320088958591436561818539398214525337232728892150407665944080613697052795217497864112711426570745166776328092738117016198305028785942928091846333700669321868065801987022524916609774179622988987555836737737073579122958453818008090037959115960959541257616061892720516520394350079609199301838166190669408516961069169112241904490833891124548571009530184910589977971713707797320260137054022421554430969553842345894065044146611231055759050481973003638460685118317572665869678777296240262530861913124294560182099166225813464323802869208212697322826165223926829115422792536476302536904093775725045137860157445543125538969553676070897)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3163444984981771755480623174808219769599149844400836099721,1685195795247935729018501012409651696471227125398337562389737812442772,28188894899585663483565,704301061907682333139933391865247484371621017557426505162166812336,37783219707650662973205,696981374021416008849682349984063517507368,5580914672477532039028780902492753830307115212389441831090389185380144,28558900489821163078034898870517553,1822441188097977417226865098546,37163507599840822082822374181843333133473457799654130303025010,41965098347139791544191103027815999257991971883933088365124158984427061112,43591259803819567251956852709174051155653581161176727571316607,3451175971345252223670222957549762928142072241663172408561701109546882,62172751098060227632594028346191886390477947307599969721043882220463913505038448974020505,43591259803819567252005853370010666294392307104646902193766312,684572081108208568359117673877405845119886013754942778170982318021,1137488924705483752611241654656858932316970925922631624,357099600312889894927896732922362643357979110430695903343482945507,5709671415983845592686252402344676504438947823,357099600312889894927227683338500134457248452026233818507028905972,11171294812184549688725382785017682530214515504564125767801348862234161516016346513407]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 787128193513915860691334010960134779048088140990365405897650824767101493436760749032875322026511591115384868271184390762754660212366602034576121031075599700690043677763801874518053782296049449231852271247483254206049805293632347608729770279647290563244465160776226583481209046865407259551449775103313552695288575129488057780423866162118293327202958108622443445139055722680151193309853029267998874220862495358892421455119839097467742150362065856085140611966898465359216235053537627103121939844009672161847134204669156777697640911262840641235294366140528113279059192452277252617817232457573212025877751922809899239550856365071116704116192090862111808680681530923873782368069140251116957491322508195017267644882905878113519591788352760011268093605928384369669459246840625348479882482319564101591620641433096898841031401159654461707383364979390545444907064667784498762691887462194776998619992782697223247593185735549432100163562324295209164827486802244754250279881661322709577168889356821459781193992489728763459519633048252805463760411402137936557946965034098926687038735926020468002215329283913727909414200791933300838346494202384427794612260403107068403664387437327590690927640799477459339873649064865225670542278113283792251270390695784533604156676697571624210608321949236847855976815833355989299568901790803755551233026102721658391570760338614007417863769328681189487731814837607474087421107148250776263193960121488532335084438772177847340948162810177504118593893320871104073995918263360022770903119350499513548103812130459855611774576115001404136802659582986992276728739422255868512241428562656607403058389389189072640641795657336109915083175280835597104535070542154474218385776960828832995829050657328155860026658748522322354741877431951340995266851700042035691092722969466810775587157095372856108823214483667011187209109364591118935373705722270512691834232377681665562644927124869200915834746960298544317194464384868069797384016687027026036114491468222977879025513493084316920324747883327975051603031669273915489045614566679776847535854980023081885680688089969656684627255097585111280713468454898858307759771931478308170360350827407902117751518277462579023225929250044478085086512236685623217913410204201682995931371367284127047993820149581333448157756084921812573043039171408198566038293498711731027789292402115540660581119722515088862090789556968623274563949833934278469979202311098607171234274449597456167581472875281982376696172305245103499249998412822221061794314527549316479348293531572277786055284014946242324025104197346311998928667887418349099209172215812160791898261012158988631620726052246053051012788876381590942735471650966839969888406280812925306361359481422319844490497890867545970482308124712260163807619424029237350718420374690159802978124316585576037435563002833843284663973472107190121407770322716607174775485366316488)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [5321198706520943268049175789035855100134334528435347963940,31877649283167964250151,18824235340775347997534425465765934,265995558306801545015476285,19797771170528532677318195191365747,19797771156016109621097509833818229,696981374021534855929305049270319038742658,2139382853850444941256790130863,17525824338735171113240961443446970,3065353294456027930131615256630700977550898288646536216806,696981374021416008845697781199944704377066,20431326187945818211591980134750606660512083277431467620214529866206724351,11151712112845340789462122867077162191831744770,31877523182378397876486,19797771156017880778713777266508116,85080409327713050205361769213288432099,4536569970525570968063442481139763944534112826345493479909,3065353294456027804907704229725346423029042753755834401270,261155132445660990427251193,166464933402596702011096080883951275318983733293777630595301751667987426230783]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 158575164037152401151902901166357061117196108763270246282229568699416950640762974175257676571704067274903194445586225257784577269417417773942716181079233030560528501185260760214207617520502625915398319782650053852629167099415544603582064649881001434172461863095761529951358094273189562765074111992626191503648039664689534245966570837933212042433000681427610654059051073421331779206171432081688550315419783770731817353935306300530457509545915987431449879366485450672841042979526490290815849458872035311385539397432741942063048735562914370123505389015063586922008913408667933215138433090950159959812760704852702391402511748572470505838910919826741409458538435784844713733996995746625435446675175025917077294477069832046534675268220677225123712404499674757197091457886325706488388393724612435291324234793136643740512688097028181165522580683481205644383783022035365134125411334662003904802330580911163064086369715021331973546904912813814426633891850515190781311736370503001105449919623206099628073630704163576906257491042001099406462721731961985612372532346144954831258776092953031226117357677855201998369631987076872942476715362643213917381907512097479471154738806738004298925998952246027313647306327332071775298802927872726522290106697400400140026108478186781211983537590867274612922747377761762008777345568210320182774310923042529432546964781197908332679829519407838382814853752983481588605236325252811802638684079578168421586277235714399026861538554261476474966494011326073011570543061090533162905441667955845939261057679455433714863958696741367170946222346753264923732964230089176838749911157640617071527029681444605342910385471735209626511958804836037247871233856415074692383116013256802407692018849325055201391181945806819836032023239232345376526052630459293784196126158303528565930382911214277959012853845151518311352186160441020203835924338258983917112243126363109806985735547698260838720995379895118320428529160598624731033097352248808147339777278933692977237691493079980492632541661617990989788759810891821438292193664645125666193564309524171342645734653318368898675193500308501526118679091249473524330397462580000453298237759139784705532373847214872983623210334572969360225754244048532539490116390980334558896787148667681197797015011279805061276806560596657364519527507786682792776096085242885698139395473175858341789574814605768004430137949428406145451351423020745496533121797898479149670048968847924770551193929753087018078904351126252682379212728451143692916664740090899477016006423964928937335435188358381266557513708866188158167976713159343269528406709894224586942177877268884351029627653919735948364087485143806905386428413280676693938095227472538794273834147364680076569154241218775885656465510586965781440873469374919893794381453943762747890683951828155378910586938359529186538740359425466646266067884101003333274688871125674613616552217454064)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [295005647204031174551421443,295005056259517751550951940,261158970233154638063092241,3486291835015143842081210909315,374188634577151828994910769981614610072296213881209532,1137492579976027754698009832174031612296468997478990528,374185345663211838073514711185975861935908953849774791,374185345663228171627126916232222103917065678723924834,3828519785420766795700731480064314332561709941150983749800012007523189,2139382853850444818098602656664,84416119897896688413538558281400730528,5321198703232029279057593556361920722660254671000694080445,2535598632220019807642335724478,295012141034357510748783552,2139382852079053137811956057084,261145687928841642823140349,43390392545294038114244084717538054246689116181541803744740351]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1403558141877837713834022475629453429016002043688731059056300087989651349313873219983008853445319399052980877159346365001071667959329297438567173735910508844976841643386670354287728456553104374369642173544208141873336377527952800653683047112528100419654326362274743612369188102536648750410215768799468773193056705056906052032474527068555399245708857062538658387909746587885250049309131344622047199191065168094429941361463062017847526126578677455416706804145243450596644181817980551981127944329274051519664004860727783641616353154455583729729512948910908140622863129335604870388729706689532077455860043375681785287593788471697884728815535023363489362055443444087431144078847610642060352742331364140525363159679657020158900610319978696235700500742570774595002656192632993013976987037509690967364317476555515432300236462195101225630191031235535796042725199256660229643752610780952069291672675033358757674457169476533959494215574507886925228824497834708642361896069491305101745603676392196699408963965123497382419283583511618017145821331692089861720278188309917415412545935978011119220836858643040967210235413634814449253875161301063827716810957171579445942987575957140886209294329021869018846986889265577994659810019526903075194581145706780887483418010517386980072926643308344565160321002758702295424288486278602381270312096640788583511575391033882724404523008986204873922885772096782436606245623534355497660693497246057769358513650204201204353237977527471843507115765585260950901022886591044207680790831047989735808450956777467757215458524223976258550500800939297848386280070877310105214437196275937124058809036515698204000279274461714504731869604363817503405185609680645196477262711061690771258736932403478067128520388842477517214368890442067951972679245275907011750381739623172799447937845614957055402853276261319390864960538090463165539864433028782976143210447414538236794179395215242752916205760879316047902672196355021677840066585779248152661938161699742025214982279235485293630231633516213689533591183313598535993735539458084575993194151073456381340612562108656616084478417783276604605915652252041923874350279992170582288354373081784206956531407334235386199970406169531017139965617388378765736643874338339098147731120543126156820998010843409698355568155213126138280482054225054240117293578563515645683672849008196375399127226022783106811948518460543029035350432698948980221285928496701292307491997141301390548664404730348976253453915078973305488690510716998519105112736804121200017177970668512995563744065354828399174060334291284136810847636333496784054859695708081773058277886376759397021680199798865607560098627673086460875331934960733169275578347456553576220918564328739112229867725679741638872508189134523623081098167871643185820056971608794425060858159947305015872769437933061916486888480258886145628414940972131361751896058545505177)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3763491271455481050865130685454,252563461552855428174528744739916137488,84416119897896687970060042993045980303,45676922078012837685656491078873323397138811896997,2178926812096728680776285045929,2535567191292615268062612571310,43591308852659629934134063679651017549445450432714403824321728,3549230175824266433,345591312190401812983254852932299560837855074867922025613905318521222782698707,49017397430244399458362390012383888445695937871324066058224865,2178926812096728680776285046053,70711110351969757193464474875387720846989822945612117498938765,1686784164753140757981933073674463176950482138671882789928102169438338066679844544128603309463,18596551996449538065820,2535528505667036179848013301168,357111451480966304981178876674188861438418061126595179833322816973,23965343838508097235757311701138463064352605929587689929992074787146876403,222460651780793490417141237,5787361702529609628125507641965208412874089254384640116217,2446464530358539135082982163967]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 12848078376671484167909239276387900900267482894095514207709212444551245528632238221754209964806329077358693396640412292771041373098254604174208519438701947184708296765404420734996196655263828639258283673607923748187090976553466375727987972967600080692639102007919781199119931150665822756041636954140315703345447513301148610055002422370442337183215464609617607368467351053565097518828948343003171494206313250765423465881709572866315785650771582099137230818482316891409583382905027085292145243268801578878712185514498270922792387691915923580707425864156463803137201445583845848897936951118759419668101601549719186571762400586911201979843216083592178573551254407842404239463568936124034088981689427505326709782008590131092787094052410249127885045737838786461159273125229247231090437833876237871970725632986711548826621975113768568246567136909127675771805427946919517518852367250218200812941155603578357646279470433827288338159515141667002889149376639595157838576570140218962606365705417839593271963477951663497777678898357532616404677343476501744898523967869398454129093246534883084148952314174415537917113077161730382368221416716997700211125191914823063290516845381100317457538352384185825148381271708201488588918117362798807408896786772411966356923000883540705306060334233440220258148507154121876646458310757655078370403666289690981146016557182719767792995934196963205283122530719069101013574034518959792838892688162034844270989851890952705325350034964061624769902051518850602047030563270032554718652638004708676306375842105599270420758969498847766940882618379370267128056328210308145084059599278564406599895437913746613645974496277443237975180607680716507511101765838897102787257246562569681720095683377145346819217692296879423842365436536505448459068680855175015035595377530216317997612859160918941554161484499383996697235384416286513628055929751146314399186510047650228850675817881848620050118936427703789029580315250004961893439619784456450803898402961910287486222786174514487176373430251194405437660066791188416898498401661442808896025137369656272193460886845521980259116371624319787993607117653345782496156432794691293921167561188709766296949640432523766879248906524971709811906076246577659714881921649820515029929347652153373668169877244215588890902970080522637957063191670288599727980552328391304965504864896799979194284281382015975075864290992612728054144981667308741306437352852667359414812101224607576076881700491909960042575488759222625967289219793364505039283675552525199657866684465150567758064152447390884228323287915342847399354827495295504483302849263005110010484036202612009211817973887506526346873522998174993213844937488697723847343790186183311980952003347917899438002780568907417800416071168909651521835066762552217785152079233315799253838144193200025973511079203196463019434718006809817244721112767266518133358432325814294768375335773855615728)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2535603466890064579184571401742,8519570752193504854072879817168342402715797023,3451235209911001258293718538525666755310092153240369278857436707047036,127328166619533075058707637442683683796800611535515569753455892866576386780560918776825508,93546631873488192781522524812170694339798318925515,17038967250566775238913589023623702496122783506,43592706479610144650962919738577390831707121338843352812406554,43592706479610144651022809435155476001276675269751344017622908,766339124857012430684505214255170513142162781765420993,194646502501632747462117332,43592706494579210331280246899793882622668887470885527911581690,5394719573789316246674111179072547622257057547073752582143]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 49874313192489117806715317828360598337674538472257387722569202196036238085177439065009706381363948928654818343165137375283512940804346836604746887090471381623981034000634074931882851171358398621959076770141033058517684169269763990858702112718234359930705722327602171006554504820803208060864177660138776246972910080658222646892619000973333957303643943259642499418515233323461711385019182237673953631265675082027164620657388021226572394769372637870620607803089823722805890878797180528110050130815178824035464946768724215563440812646017645063143728800680866333618202869177554901105888247698598118516680689450617686832561570373340978864349373925948189507061412212820041681311264947471390155242879608412757041366678965894908334369559302334146030990579848511757615622959551004685828825414919916241739106826959425538466433918470986458344885331363432968273501861819309414557442753709263265701660548473388047258405234318870756289104931165766606291249045192576799403806939259827174838193986370673538490203599293440023608155205443614614147277057423352503620330303537975869398826363155271765494248114506791475887248166097598498554968207889447956605768169138012494094449508824834739071199914311857059817286722012064221005388359879935391525672804129513267885389008399005166519254541183654888972556629702211287982796545175142063073045261489860537210291348774417501560219438546801517502170519471599198824532747151353338168365134541470975182233114868806772428397655439428653220408608553587669154092352155365447457847424642383763028662673750794102216373253695020528813613636430207228041263520765977045136251073687887678977120703067667351905929698521869292536633660608159675617658339210491839892349228360214213982614980743193798974093866733828968185661230269482954359612719694398146600227018697582519759575531996090328825691277067050116357331564761755250877522981731999675509962913617582426331818995592171512157742971879501888937330920845712094337741831805535394050581004310464261560053687839249434204810341756731592453399250920500577107608090589293387936026625339810665734292067390203071668798278205449117779107386173530087584094379355724886141409819471172352763158528145805276403147000771230286579268955219444850209759497599922825963435616477820424826391842893510749615140474162302420893695079293367738225668038683795984621255411205714816728983823310643241582703547069870913607518191591326556050419945322269061409501688892324736002319024326210161995688399567794590386009724328605764066140160625845321335598569297443620884634357872965171446503311435479525176555514625694462139496525204523388709159598021511488625176320663194756881561898652334118867509296028544934741049089273202796720164302649509047139427961450519321793727033647914796753162149160133746689008244687029680079962932161497914682065707526103045087022396614544912769042558906106590853462306857998116657001414820)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2979431218976640441250374834928653007805211126989970791681366625273860,2535596196657632726184479246341,85080896363045947382709650666073933875,15542714820349518033871635707274167848382425572263824856800078013244305270707361073232,1862084285050087471287615637605,5321375302686785235710588176681561874044165594076380842091,3451263204983699850995014887080543077734403873389006201460559975336054,2535567194687464722361937250424,170160332353003264922148853514408216698,10883950697375274071157171193791246886573721744,691534195747578101651962115835123359926479,166836206648173924227845689636334356820,9813003087995609515713410331308085792603654505,86598967923278119395359666394929247947504923101584,1393921536620168840063261458843944339655057,19481311094466365245842,1465890276201089980684429838739,5321186730610616182629795851684356191867006613217417284017,79291995068871826147704504557019827004949887109561,1125519956778724709700121685324317683093903344702081474,357099801180145427301681175667624185973590237838098106936004626940,3733767402735228284333158156799]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 5570764510837512621163355935098676306261872897445719006406671052148785348093774843978647924196273748858379971192350429267220880244548057245158719325077588796407399053433377225388126140293739547607633851887701268569298932338508899261030641901138277130326444283900166847883933168915986121166985642758896517324091075918914628253358239330789166526494649357561156110967312471219819559979908805886776177939156930346105841139401195879952053098799158737117261570913895148445317837534234674140308408046535638884055103059421649006432601352479387784424268354022732467093634648628007685949613198291032765333987360109965761788724846160384298081509187774361307520716214971604639952347445439637754653906156973884220273031087297172032697213269820273257705600310737341691540704067569754441194481151723332708178118357021202783319482062709647136227153565739895752214890035370878593130004302482182744889818510493547314487795064245029139792763483083282329249282660062320975687808696296916909842322284085099832082377172434590768020449853876191634020331462655875647166736040826333986180988610213281440623377027188084940786502119651760388664271544077373438339217052291466709930717851126165509674065849892291762086309215543551960605256056915436034724660849161719405874484526209324427247779580158949020452300060831231069304109570517217998145888557854604244405023119888598718093136196532389705476039208769770723000235702134350219117627067408867547982976751177552336163006177551179825101067810471975612947971406316898526850286379170363537325658759479083041082158291195713804046275096585611723648772438619168637738939499858747685137665748231905596502702316365821280183589961199228233624002917861893638416304053102635053330548215370583350441774727094078511337184245268375695268020758283892077718220198724863853800730763220082922765928974565258137488547011562219501013589041582429572832928009673560777137247318590425946855795354132153060516608945215871738527141548005871450559832783955139067842132015034762932853720126209249155129345892637987171135910664066735581284597549586422787027994735714072369930617841328336006666275044817075795424485287372436706992774310118461220273799920156165710394004380773372988946032876037762576680498492985813555594137785548048389677361324979257915861810246582764249714886712662948632494750262017769681728325167129573465011648393779523345265028033377671914511399687300637786420718144512207676353493474480933385076143110194270406978923533438462082027634495540958660717692653596069403572192978924395637513872375253343483125674869813460062144947440064054594735576735866347088665374759556133864938132347668487627992959571945363263563566897532874863030491343617759584323702885721429561639245305148580643502642855259896272799437704296422158788430901037071926590924834274918400117898384387178218007469968909674642003602361527994574978790584729996614330474288175774635022003337877742850935852275442387036394)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [144231542205185259356485363483082869253,58588696765509108255239,37045277922313553988213,20771604178434959040322799882226297,84415795379338193840325076679113231027,649558927076491233231176251422685791503788399898577786,261155132878006552507337602,36454045292853947485059,377178501016334855497379151169721080865657745190603657,312671177911757583298645187622833010668422612183139572929633110934,25312241443716153383813468816374102693070032339461083729677257,32470160864543335271371,19797969265108021131307258585828303,1862084279737208899713297304528,20771534832029731627527569276619730,36009593854889336523731,421299389471537190296171262326344596256317878140922338294385527765,1600880829789015911181941369170242514713291825605056867342416078852787882640722943]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 697219159687477367137283313849430603499590320816927729953359647608202663603639199549980412239661214280846341513005592128969721556258867360872868790419178425771771426662572621411832157145323017464557733066192771243101434708937350367029371594586899592617231589268208398223497528253990921996875544063227931183379095986547025710342035355085749785145433489246505944808785230727998739718663044484711121899002436575713828206675427036330501146562201227396205802959731901799239885921299768641824098001324683229793138199398395361191059862542622162930484029726426649055938998343762003772791221306425436368087503990852037640015524387225533567564696382965819939697984898224023063951931827496971725336142634590045475741625024536190213471920039946244637162089553037526443930215652333443695323188669373094816784554702603743602651106878684813714707419804601704280968909200157844489196063855867068922785175023744078147141163569914726830719063421345402942368108601214466410807486681011535688182112017066470534854395232938929982374697893273256503693317976147802960945785546356925392368732059183494415407406668360735017845837631843511351775833652209391704433194146338847513334649868567134447323209299955433715626476046916428726769155029691368956110983826449476274990905468591977243896520038093853512022787661392675470999620118590661414884335501513854111454680811565346096579187304183538162494646039303123271163906752229969607624556105622003074806163557355468567080130058691335881228576161800453086779041859203744090140604706817833696464588333462016732855797205203575156189139386594909637682905092993907135859017212001721690955923989612792981203579760814285677619696749610238439516412153304828876387937791862452330644296848993102539429800608269117805324649626731764953913061154185288904127659875191009947242426740512865415620912664550697812267234241939625714061183155430586613909392850303272170091094131815152083682286783206509290739373144210793598903084145542672575544491023294639346659916634780377704778946068492056813352935073097438792794745274398286525993859504605181028223574359514185649937337026740651094903382076827438947071621388193276768455722734554775981708519001437043545069878264662628398065055104256889365088104620401085139815002169818042091927224914725378844057794686630527049471061690984402261654051672847345716907490256116735691465112041872939886242504885064515306102209943201319302545876351324643318764725517604328702259921518438421471948165676424715518310102902791395732662419875908311189468151209199406718161097647633847626016382189359568332721999890644483313719646879351032959654827040838290963596162629084069602656288807056041314815186298778802183730492887562109901366461997474410568566913663370592065434661556731960121138234330720456584722897977753498469649425729282202810641790554735344251508137737181243775649357)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [170161468306633891232992272972762729483,377181789930405518171391916519017557696551563729226831,2139382853850444941243904969810,2030448966096610019133438315604,2535603467922793871796862078079,309521021829408666232441984,2416697142818636353835506486401,20771534851374907582130056791608561,170160169955086836293912956040779615485,11419310148911515955226479741719239709822766336,170160413363811540364402269794306051340,251482546378110280455736619,1128483881385618805554069287878209042692444519894797622,2967246637056544027565862000791703345335187382096573681069,2967246637057213077149724753081346830298459197602200473031,261151591103100416586173902,24307684450777074835776592939933032781002399503535064322854367,309521022099644417903316449,17525824338742845138919611322617315,208890088090917205175753896628981797792653101012695595115964699510765395348595249999433215]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 784175750350058743964623730144145803753064874359448970761725095580829963587415878238978684163789651207948298756034174382308218418132909378428697005456836024079200872146460232475141888821466543589502193876707187741285200249964556614779983071421171159770314777382642465183335653544966254242394035992895026199909106404833194147002913822862909260639665606301910587504223280803618011434154602028787421173656540623677876456125142958255903190368801546946967487940608646162609465022314757321230437437182452124263672099013061515013599244798934345690872779404107437757350350031567404666892901747927139779444098838627878348810731231236150680286264050126337312783958111688886450991071626144539628871166935847869201453109670378452255684777620070603286170265756679824218585565013074352981085144771884275686103762794147433790960961937227984084900342693382924994723546165106393753556897765410186701164368221160534116927033395838283342231904917068487854146807020703135855396741663478355545686027647758705065060148831416438954043716607030946778550540423201733474740915899937044435807326124042910482080409111647607438431436065789394277650725923528552075865056381494065425884500014167078492339177440044276740377241364084108915945387517516095538169564379139387321535275732587956537016487034601988225217928733552314502523612633900583763715856152069107400848672164505965491422541009716611394685464952881011394875782374713056441287311807631895663203537218970281068260521273415303643342602314253060751968470207594003008660549586635900880482181285997990985007206770362100257384731282584138286997568405010272893775827739550289308878606151077585229829052037106184492434744390685591736577709744331990772366336386859497109234113251161195624760568437140007777815536161054819201422054616459661842618124253079729250519845035196128425416769298057796440332216167266500396402462466531187688855768819218415563301430884901326204432300000082812790753281416366495382987908921571144472336462047985917546085337847588977411772974506924881883859505546568396388392480699983770945972385117159766961540681365616949087394973683914414117611341294866545828046988881154372895662338996810770076184442753099304561898180658322572707667590964349280772477612459490795608568692385599222651198857860483606885770521506649548765229857267577149005626796799875580255490222704431787991354730591396021845850196812090761794262583548520371249706280952579165855821716308206282762618369161956375096241050389192887477242212747266361506648723360420319367752152570197565395271819286352370190220648481944133264664648091763682402593164141333602690238280585045196338528929503147105992025669627393613889904630813697917648841425302954767802886102878842617294096709143475939626205852602697529973846983176395617706910312342098457832581569919215074228100974076327424372137890601860446637471685530955240)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [646566867849465552201499374227849313614778718625386107,44215420440681934767452806246157040377482879356582,309521022099644417903709864,170160981271278016495393566037111688878,2060182498991701489093278453428,33503214829785167580908,34536322565478410047425,79291459736623604804341242231347832849225260388349,646565406347828211328965553964074664808778136067428351]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1429315911164137815459880225770915969972891856591437234440168450186598751114346552493160830569736085451113223778051439344734932930257576629715049899331221337178428177561550353535360275968726721493200208677687752708283755107830202318958413762976363762382626777059621988141600082029683693368208747669357200226274665260150471222343505159342762267405711589819198664050666259663181713736820470319580400074227406978126425330551957453335902159550555329272142404483327257240279226535557275445249474933243039862701324865633989112588884728376202729228366199635017832572153634748911967656829591445051632480156669702978582115609588837122787865430645516266602245638181443581572840484818058301919401831043609023720952354655167123173380584605827906699315234257076985384380182360690768374069534495613077502744852557207605655062583995594703559298510791477071531438081618896538298301593257792586839826968352665936299910049591162702507720290629964350661583603227771667630765766317307279899971048611441380784457593941721321268184870315646088878410745251862784747873383676486515948139885567128156277488312976406142674589588810151518193855420927506772321777770947723556170805058178991059723794441785365832429123386229656946336667753770595719767977531764178684514306000072943789148235833800911479372546946903099116689682001422186188923089633936322430646121619001946138726994596505368367844360958303932752002869253573051856837934650540245538704055684858093542547195586523784730493703837531276581869456529466665732365074543771231727191634610762235411231996470486025377516010425552240629055875974796575002051332381256060543459949292107264449799561757833148416098179148789042300123624175587148533652433164184174886113675478501203821085994118728151013367413379067436043087257006349122607361770551354326145730331371145296531898716105649350053417672759086527177669094506297350347081005005916548754497914017183437877708715991865522367295266986970574700185327301583443148451827873983192139143174026878053109556442461819071479992736977590007926510183628191778239366432435919590224605486587731462227580988446235257981315476639658576608754875302354931512439196354784407660950481161528715302335026725583716109555211823357511146641096362023466171442183741682684365926031600385260194115635147339208938071951283602157456806413575037505183797958319176997696301540587993673265944632486864502567523373885969172954333600693149208227854198084765975740624330766279948522122731676631562332464032877446254656951619373741557621596916220769033548766564666830643977320348250398699609895983356317281681714534778955899622692364311361197131134110406712555901437780175418583789054385596257823493581845585029323869137052625962276348000634384244880274692197419767964187012667631987321487052056372222397956672304561453479996155568746636218630679038972277004955017480387943979890356)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [4995911422121491791340056489479032890919931905,9679204061322215352511293220667277058555826190,5709649634588562486488870773011447163252232208,268409573888073338362646589,2416721324433108794108999127143,454574999820965605759799400,357098796623152488221661191594029634713848830911325294349416583336,213351479155282400882130539420792574131,769327164731489900754506882359928206101093369373151428,11463922540972390140964912866163382660772057289,6302358065398380747788847981462787703270875671105916293338,309521022117447692461953339,421293562653592014404426274382962227595982166839506079544090054979,3451261556866789049636490432635594596666775479995490690220347337232718,957874756465781101858724820616612526772784206997016914,14005837207231804223877458999441037937976758614,5394764478792677206423040512561021379181613810704658125164,526605855327645865962447237628963317529129122246933107184084373874,2786704914823286552090420160168941067577953312898828021735890179049018979659862395,85080896155065975563353879781588357501,14814599436834262427639946374809491829618654503288965948622078175074114498494831645058,357106630666833528009683135863852461753314317179792502913036112350,280501931785632422989287906,93547256446837478030520227552928802510721870942700,28272869511441917978290598187580450916849927391522347451731055475730207225,3783299521305050712449117704698,9244761460768392471436571192260436480445366779928268919295]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 12513225687131443388457837100029018626923284913224100481516607329873441373092896222805860037547043785272515248301255864342030400300013929640395443417014028354118988733672267299976569946883579109024435657167645505633195735777786267506813267613022425710386897751154313957884826115852255022878299956688341052087618979956713706163116809714914723199305576343048663585303550088827680341895140362961821100097670033309340162863046476924840314504238926270685350355769732082036259384978466824170459896059840773380611716809950229799970692493433339560493509284620245522632237676466408568847697288281521693739693285723300907776835030570907692226331240275137764968324533298625909979862587937198320073047688348353776733314786857956210703673434121548099260007715527338020727723473743217935290276347683307458104058190623413558798111517242290400029111356281522481653213523035126766241116015487257773915649498171658256927354579836908024428743879959935550942516418451727299697082960904386795714854097989189373248882870822400025370811158447380358216111219797676692524546550780534339082222942455253973413899267793712395667733019528330165133134641164076831067399797150152069769740789903065263838144474025160145663101124265966751169312527650441069887984262121654724221542556000205229673368767468337968983391498303165321783094004153507381841410589011842656939923130726777356654242777491380395593578042908922784144535474626486360809971084781782641090404653921064684110375527855783103781909264282523882328796955273540090551306661343147164154679282203642564014546101239987971088246799905154069374440715028159067581261093716048282205388250859268408349565590532030480360838516548478188286667031856490812587579575355285302046488449081721550852642545000030944001040814996540011801961445282966988558907280274966831726201193738777079017857093770193875901686033661101954336963740574188305486905442841168367617091788131549189324104567404678482689310362672717681767321827213052491822319561642744285291423107230616067878087347509459713077994853191346830102211829561540884896804394193330004632392794589859380243830639498079857747604358854249294047741069307372763354561014407968017978624362208704549365067165926422788118875127209687885177639619962084200993273453917225554301612761315140029974325914538056322497242029328737015681517491490170749327013280917396444548162412070942799305980056910331634680554398401036611771812741067467106693109134079068536336668648964126547194291917244079369622773913216623234056344516929661930242088839045615089964876326555276942251022260498558583668276736753439957179629769996942681461208236864352875009277221087086729990864011434151567997905109514174819726488053033705531179848688515029178527983341161627817580422414359917520912636784802067363102705543062210912802795928713391403188000085044888438809262605766329731088197286191335815832)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [38167917482194754195760593172831039399492420928338731956064771,3451274723917335329127915110715831652610092462187740134182574868583059,421293561427583607262889794046339829600401280715092932006366958257,696978713618273499355357021874203723977394,5321186730610616182624478371734321667653910823841844089567,210649694490587276677341715960683799880695101472247491178499855080,85080896432359708217188662077546975980,2367151726802740031521340150522,309520136673969663410492176,85080896363042316620249683705732289337,116930033214322419607451976279376686899348718506816,28041825482103433352026,5321159787826549270445481612622885096315813308383694869415,2535603468218554270909085995959,2535603468216824822681478058936,5321159787827753581467593041819298257230262279833366483906,2925359925562326763721706131935016810278789095327765298582258075489239,5321159787827218363582828306863901399991718719157222953961,15701118573208193702105767635496302538034009068,11748971784330633888027217474834110013601988578892652326977043621100881024988601724703240285082623]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 885287921517618498385366917722136633964112852729015775588064534356723514207765860589792189643630981373815452278440624335297901780785872794260142432041696362759212182139910247344759687649137506951597225374027182369083889561954012308654910876243478089815162374909968140037433091989238336449670383051700544435827570890554216317861062241253158030660625578272307544267436000097616469779784228665455905469493003917248837066639521679714387092730773118869757944597861705908230859007092862804204684192135138641911315140100575351273052245392945392239260964815528198615122734438493325536094518749077922958585253241705582614701303810279490324218082752246570423583382694080113640860556058680645392459346338642145602930507608706288602265230592940165630017179970739573378334541138026798316142155382211653016231338021780350534548364536965912315371063603536150127211206397882122048815138842761270595199765594571686257387764619142167887126803334836009756236276234262274908187583444608618169115478906841279872307570613236352090387604218336699276803544985032995096886035909269647528710993850106158291049782329222713120957066144841507704266228351307346883377366476815788077374510173441530966512013595274946218811419563249847368344026477572151427328091566836138919498830019342201983156438803379329692638814964129467962974075265060604219883950926385718599515137286128575411812830031344413100444052660087018259125905073488020321922209490217211119169679464908551979858335258925480533156414449884048505143898003806988329052546346007744806968469138379841067766565179974798171634063874218491987797864035399145178734365153681177945220821122859913484428667407167524050493356231695715864167898600452819851759792116606386862122594931749919341078477399897456591178374293734070218551431306273538508043287434354635846371738393951945446059783988893167367828043837637853547676677266889607541273405271291118361227998140432212636840856817088820231485882456254500838126598920173692873285438255489526579501791379978895774358171457232077720956058023885261193073953262489207315523581868559482520733321736657033322097581138054409856859314077874831352673646130626384999169389825683005459108492715440738051219657742460710266052619467710674956496339733210974710266871928454123071500161558256596226481512862166974525416406365358197162083054533632322478823458074836839709203532022442518985177642090598304801340443106120796965737282085172632536252314241528231823591315914017236718922871667044287750127622590578444701425121812767421982444690213124525861262341938112910368966483908749309732682970609955636543329118110098231388203727442520772095451821450451806758579587566078861825460873390387348517169660259112956969668255699123376750620772987071233664497487404642581113643006228102608706209297249515218321618209240387507451349541649522108017976060996120325804946149673706712)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [261146425456324419234223145,16815458861066192632015828911533701126926521391,261146278386880553826669616,265995560090341356329391276,261146278008532001342772399,309521021829217316310242489,2535562346144171509243148293309,2297877862733449157974850950408,2139339323665582940298316535106,14005837207231804223877463574611881584445314371,261146278368855160199468454,17525230079161642781551471453066666,40926506370013943274737422425467113694288767538650,5321435168717478135724475213656876001390784892018858186219,93546720629981966760006938847089824081539987690995,85080409565402373894641550811883787765,3387157494051966750932156601847,288960574339203587943060985,170161468306616960515737064056525116922,11419342834629717435670828586998769538481214975]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 651835179486958016758528436805289777243794959792614415070466546788843748689335061468829313377839582874417489225803851570775909872270530464957130008826755939008566755902446062750134047420379990324542882594656822850800345392713981902924311000341815657077514760756522831960225592183241518318693910525244020819369478252218361738371964998648613394232336359067451949246068375256264862907380035522524336547208732673864721304435605135779233195180070534446053598332208055325429819684563946124249406566906428995187681659202230887050943865808801632284727838729769688302664429511361161812669907798328249288729951069271958270575671571635811125737889689247461638539067699225735354831864642093953128984528152920355820776950493688531488696174597761989427362555068854127933472612054752187979240890381893302495719831211375266587190318020199322782937037197554808208408014711898051703236254366126024930107539424294398818443175241483217571033793337684113792302928966577279096568612448348059530220681642693117763206660519555557659615909461774458780006981183162819753172360081368901280088612760300097867208408139109326458664690822461324619866573796496609314321602514486979980428953894051293183918261982322814412819379160311531680540019844874567555922431195939924993390566305111451629923908836984816516158637631041587359452069377455742820426468163968981739403237950165445814871979133713191008611358956466486613743072404200588598977259957251416131984837513488476804481125843654778337153365878731895298446836778325945858555880593174524872144737080599909341809569750258836212867582254803807533719641304463906628654835704727505766898938682533475791743735823623220048500504086526897187435276935724751787067703255150001292268609449714477795165981641333333618113384263150292378690254513175692272327166779059665174622629531061745950547803437333388512351677743609787106962709921201846590586309652225794202712337642353867445871121923931107724327801035089337101926826984505781467043022459108807466292981286067171224678843823297272245773222030242833231313675506729473282238301295417874486868190997896356355767149673217379815394390758552149078123317328803427481005451624297875702526043358308253886139667066799031197453121455350879799617282867847339747302387406099254783321637475128848922083708747849820068293715040314810295920680411319214625616367458666174390505898797786763228425338783466943082348220869934259960405336955097682487682991347411106895053880453314187956365861534680453944045049661349324392865971468824838265754009031666342443180493053331772682139738694346437589013382463803469751150116819273460582817689242203517456221614201188215037444427369720330310684508478323871270677262624508891522041907652873995512840561657462425441032705797402319152281027503626678768156124009573949885371668300802576717920894535790233451029405222610780)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [40926506370017266912664065388002881753817337484800,40926506370017267156122308900948031029237707625985,45676922078012837442267575835053278309771796469250,40926506370017266912703683096185136815273113212419,4995911422120842684904470510921256534754645508,4995911422120842724522178545512273617634121221,4305953665045812742,386162717491803916603834689454473575869973291615049223,2972677039846905352,386162717893282684995193179406956077102123055181125129,37783165745836175873546,265994672646913230212191755,28927161102461859157516,27156814112127991043597,261147016094469927641077265,34241048387993196058130,4634640700924110988838639238127608520028332032427047704083,4634601785518631078237154537204428089075870407001729586708,265983899748374183834048021,4634640700924110988838639238087990811846076970971271976470,36012007788691680155159,37783183533699854128664,37782895303323702416921,295006827147074182463673882,261158970233192013135500829,454574852319145377717311006,411052636774753270959330847,76332696027356539128768414875714570794763369474447273070351904,413470488450011326329345569,273246162682239038474311202,302267466641313578116732451,297431761831604795537118756,265991426614281858456245797,261150114426746624975328806,253896560373899528607061543,227304325025471571130570280,261149819783396355015104041,413471373767621662277948970,309521315283707463119885867,222464193916022786269402668,222465965307826231103477293,2535603467923406563660082730542,625317445856122728936715021585118842002793452823008579905609193007,4995911422120842684904470510921256534754645552,2436527156283483226676721899057,3109852877228238113106425730610,3763488853161210035821708498483,2812711000025158366473415710260,17850105135370505888174375017666106,1267801729533547841065360971323,2139310312397661472357356459580,2139414281789306021509197715005,9817835173803248191738478056166974,23123214749892437849155330336511551,28558890586300848794992708804335168,27748544975167638985794910595896897,20771386279225018552927245278467652,26043852017422370636793523790075461,85080409565396324542186070927821395526,84415389731118311823644582324145378887,148219307371725046228104183661603018312,85080733846231645060448787113307690569,249922448552422044208484159472370603594,166828499292906827820281540474875926091,85080734083962077540762162490191435340,1176138825676867330785133067982715604194901,1181524187789909565274829165110598243505750,40980083576583485679035969725174660944311329261451618726368855,3089846280327019496263284122693492773946654616149570279001,2416686253778369719493290153566,34536322565486464947808,4278468282136083506145896519265,111947929186,31878153758902320125539,265982719535091023790265957,32765308862096431928935,37780733498543997507177,303472260372298475667936875,261155133040171328833476205,222456519457936985014425199,222464193483615634893592177,286547592640418585009411699,363697689491931661174291715360767166606488262158223812852216944245,2535582907033158461037272192631,1267796893830773849479407359609,249919852403992775761147759165726054010,10142353727461674522191672728606332,2179022315465374623822734874237,19229903342308632714966078421948030,10385792160306032874743317551568512,14136461715668630893013797580901604054715223337952865977705045966788679297,1203382021391119100291639982768276772771463,1393932835057796240167780424645532648494729,2535598632218290407786259175050,34805872744225563285568462200428171,309520136601859292814431884,10304424831359697510227923646305933,295005056259649692946290319,27666464563740175296339029747750544,1339513579948089040129841248959328083924630,2416681417779997295628741400222,295010369642650810051090082,155538499742175933069696183466681718436,223678138060719571755390629,9946829341247988720058309941968798556655376041,35130401237668093864627041675007658,2139311517338515957516159866539,84416120086069619604328332739973502638,33832327020620519832999479015528113,295010370146974807775401650,84416120086069619604310258960319698611,696982702843496172789981111226475985131192,85080896402647935396644543494500570810,525619979146940,20771663611648759716404789316114109,34536322565475725694655,10304702164987346168193954175964864,3763491271455138766296455206593,28640030157249989430477396732696261,302259497341694917129950918,23123214749892438353622262155466443,295010369642523277441128141,2535569610030743232707168851662,15255103678543313638742456420062008920461072079,85080733895791564791943529023392470737,377178501016481870773223679348566984064293159104337618,2535528496811518125377856493269,28558900518836120690606541483464406,93547256457698592356981539955834224057236826642138,10142403245063246333712832389961435,2198811229291168968606778939100,295005056475738919154767582,10304702164988674459927425531795168,36012007784290412418786,355465947585683172593623090400489479661485876160956610051312113386,36962542264593834085841833704465791295219098025063788627547919,1685195795247935755957264656305162487498217394468606681729434407851818,2297877871588480788506247714615,261158969836807070031828793,302797949921290095536961237530649452663660445635162236763515574138,2436534405707068896059181258640,295012731402225464567682980,3289501876661840998760729555011176793111267017294031601805223693047728,1608287004126227872947280558777268385712984175345504855724108469233424495066666960,93547256446830831565884090349000608301585867429845,14136286439810377184498991447789245971371876789931212206947324287408068574,19797771156017879625717491373463522,2416724952244666249195367847915,121359984062693912999589482034871838204906833535824774531860280206895279462996160830429169,9813509470033381282972939413027971864158033914,766339125169326318614402728619400271481029925976791039]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 4895766894890253743002545753766446061502327005120802696405226538061174052544118544622374104830200348795640420344986747148269685249397814914393470401762203092115566999513293284952255033946650315784293979381917922392746133095610743627508302475985299584758520349722086264689919329146100361550591546346147877607426506633595414789736868979201426229122454627580020883483573332322831065028385805559273015119116339134009159511801567368448167374389092612489963670248031620308773147650440005512534662787088849542218774300221222196940978948194843967478358162443916785567544169136749316184815147064830967135305307244542668840873206793379682769851242034337891208359037708468744546835226846837773808639146469214500959411166376575010871532449735274672393314281357168927335101702687217332244693795419528927689738741737933369869821053297567989427152119580258171097781644456275064104123165268219443241727470883622141590529156798619295872606366012283170217413053985983307713634323910380485496137083768212109288449061632693119644508429239596935083812766107137019681080676876473732882807121789718526569927839931117117300844251380521501652683219533045954445174160805985821265567998386738137624118564072584607636291558658847743214948691787875649439185593483474033266481187279505771757599164399150460022674336686999795314358081816309230721315983301536447587007377857335275555381481960455878404194064053632534332412311316399998695059633896963499030691347062065114544949797237521844233097543624672252476937988937432516132828759473406447631137419680915829620427813509537331354759320514643969851695073696123829945701675745581140253190602364947137733449352950716665066304173341539781843322277260737801438645108680635047334093714444805733296884669536859729139631137285211156927033684915101768010776866529860989600773725515137541309600417302873436287617024624123374069267612248955846726601007059537858162385424211081753447164876949790018681902903191187066309282005499488000596946760274876333447099770508289312218059516757585870320077470864324897064925234808639554837478001492775183534295963143424217415877903955062669710548741516997238280940895142807700218407831848700682356368514412824852925919542834895197075775008072166992302544133256304023943723669442213241966648561304837133651517060052363191963945953613145392129934945285642404526399062573155332487214978191873156893115198490118853472606560344678555823976107952729888602428267954178390591272174299366374453276722396891193442880368857911515785806267789143770771432278070778191867997535453042829573676347616624105148236893874991909804485007471638333209050828559929984914993647108694841164223634547462963224820242089755978046182210625933088347509403137868053182579077260891479397094239332110849660396575467125525442551199059778436541975198179711735619726771690525521991532719048269254117666313241233923987304054904819883720176480110105139172812792989708736029057760146905499359240913608875636534403500688202973318315994759342386256173109403211699841738950563751236765344018782178723131341269906216624007426053957541888713673305069870523607858960383683849733002397629926296977202343822388017439880427478087879651537040715019085613973081302217471170677500998359258302667572937129962751271951409155928207337189055156360294205714940867292577947405479433296886236278927545559137279492092568477582354531048975991871238704380084689843027702627510467990242175118356426024125428956527481667590)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2198845085706867772596064835641,253896265442083553451726950,5345955096275116910142360772721727248643017370496037574770,44394753354860471217683311658100324820899112896486989123049587,148219307381624932238080345750983694512,4512029085033426947087679752333972275940505638722964215992,2198847497065253061516075751609,36962640344308448298352406330947012731081112456854331927746748,362036314925668831390243966295944393245456821568899873669864937676,3733773452087251357071215024381,13174664695693995907708037790272491993909147038564110695954589597773109658576031766790,23964561991825418981046333796547224373242481748238716175777405295372196131,25475914766627096899830317935679829,7771616840095481396494811384258750106476471346523186026319796187081058616181535463832,4512029085033427012421894201154157260908430265622460815774,36962321549307853442947945144252565981014119734408755353672102,2480514221928879599961444731763342139012032215436714859359016543771054,20320426440746667725930946870976989169661655207371108850974645769342474689,22728766788543378643394,67235677029334495049397498529520000852065581554117,44580974212432735145850534246291185533078223870411,1822429098544362923278727666124,2925457010532075970400336146684802396908588168129233731328610574719476,84416120135587221175743495349910624761,50222846492012465722466140481996044690674988839914563361593855]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 39129137935096465226219624798427934039809914125125392263856375322090057389066542637812279500012661827921239724666910756614711931315909644575073036389259992445336721665773386406534517999655518361704158042756202020674843297275855270930262321219139403445766592662225994709110239711353345573264274127958455203918756212444520894196418759062955700241674828730089201444597809276067680832149517566680491215530740009306273654249281406754079102376312855735679582824128020902399600787035906932582840855331149369599269615203564244797852934479585181931391094684994416069521707862600410135842125746995826556344214082662985086119756751262540157299979748233925835757841069190244281375694990682124193265444292721817097524549262135863287228994528428866486919605033051656513572149153539948278240968661242624938887653933586952285175671791260127576838666678381335515540988263256701799031876645244499893080654265681617730747261571297376740548452723563222878381428023041217397946530005994273702666511929084575642409446892316872291830547292909271957854044643105271379480980859563966046643158182375936794370846957665107032085006954932011667961487866159653629004280892351551558835155945071508762020195275153621399487226982277490722004417695841016799186256911286042672296970426761278710270671815822060286094102301970445219887666615555453284308157351977187741466470144929577677305465478731818203326409420026571903920045350109800412050882647413795158039077095560584593475637421792030927373016547894439741930922528758678317704428473515640838915072315087195619824718533208016168542144896711032200489142732120788366080892946469934307701581696508910195854391407031569589438239583919627368556365648533573074828841797292048840631659750329154221106639574550737503397382999966476947245618908260760846989785305383907247103670474328803530644853466233186230397510101921469590625806798208618199844698222653345579172707800885538090736516262916023192690780114040978502662061769715195595341554624277819126012466832260456837825530874261506875017675899734812209772417622473269206926125514746269776593531532505937898795409898716953213536722441712967697224236634812820173908993769438924494416317907181070898745367265058685737901319651526060939037593158167917554431631289943516094008984088372696641204208795940636222441228914661341024127827316463584490258572659213177819812504613630734263971991631088634297764094987958549854407865062782990000880363616548118159704593262257524170942426624257724968108202767128813403319528749372551806066268955622115320073448830465231245747293655739183228387883957275244565777411077428750687723603422422968404021074154225141419628055805085022265505587219050788653503494963790454797768953228091147686320470156155554815147276306525624283744603607382257622674486714441577102436541793996108795645931614556054719814393346325895845129683532112071174379933483524492798102036154819114503774674177384541366252)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [19797771156013747356886596829600396,550784800419119490406649309252802541345607489518230221,12008543421196725100011542805437202,14136407779317036750033947784529379844620983362663165250496545530432641836,14136461714022322572350494598784476404971206663320204178433704516794112864,295010368525626168585640801,178940502578043981342202743,2198811232538048215144958811002,298640689741153552856931226,14136407779317036529354589899841384241019011453018642809398111935993928659,49014356881259415965345095344647921138769789028219847874894806,1802643815333760995982570380248,2416686261009979848927722757081,13174672109101915592608296036672712409862182180636913537928037702211177346184222530550,162182854661047605707257373314069060600,4327477919277814694430185219472127052893503928845667518351158249741311]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 451123046487747950420569410798743737775058663618316365319030615011996556497987341534398860340362864272495166367365577524287177525000441407374172927960239998056853038999864524906592897268286674918292305811231574806783396783055009740027732412247594355484202744713813271375678888306018832752981076344720860420004422464556634834895112279747967079350096347539202999709151003225546928669413501024947799217109755370038584416709041955904569415926122190046001090614737915251866915111814157823553290829022795371462504841407436949494692838943291835724042971168569322695837815217712453846726878290539459848308158850254248536789877038347913160550472788341836114434648950748432057802814551249316156754497271508947387018152118273470683890429725405547307661577788921876547956722835712945891682347253520225566987187096292684490630570294021282561886443027188871967763501361914589451442329789386137343643540145409850465111017317470301202498892395467877935778789226955488381776776733186429943435796889613034949727580588269350302146252615465148361684485566343504527975688614859789131579394205754228018184291096125649856364543344149527415673959901025614489493447735357634773268753847917778674064275650833965930711018496263000248724432435461264532121141037043354605219496048337493458979503189258424832996068372194841509847855533417242589073674748996458814973077074410823025103208990738965688110555501911227588720867252694417018170181616474178832891466505491948110474973858005366271785051578951230347640392618199501211829072406470396669776590007520646134457178948823171447529964985405732975082013348834842429676261462865779914835147542131193870291246358221695798186316578618406092950995010273571968663219864251831538060759027417923570540409518781146276490744634586299238383582236394510917252829989759342725861144600344202477755168470577437787728807348337626328287236194146720931964865083433660280670674403503812943402529314866823712953456192765711246044073051594607002766333580882622571265380260264941683959125572689689102955815276694642164821248778130733054028063730488242397547660306876184852664611429332977651833381607063012801724440897632945940611370514941933635475648859149713631309190803125547648405818317641798777317571474934464442194592598953672254312057632512082090846183207830411198507371745084996840772836249201519429760820560648183430674327380521022485376784788905002938188646512998968656353821132788965404866824905888297259512259037117524477303789072172826935746592854795604145090413372379971859881584050291731973273396187400248803085515874757611217728610986513005959368008595796025972499933204172324169011127268842221106557880449450280087720814862280538469649757943879622885684149037639949530740549772828198464650795344610638364201420202492888010794323879693308011280375095411184584009536665719688483944257049873581091985156705444817640241014988)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [18823541949264540235793133170351187,148226447592084869775325148184008678513,294996200885657632695409778,17039175239502735727575826860629146,49014356881259415965268872094457630922953993116155131795528918,16770857368008890353983563540348237605952576731,210648891021565140604331468949257190678965075106136656521340575007,1214254436833060366877486708486755272646013,4463129911874487832894739084621588969969063030464640474499,210648891021565142066234541474463842449456058579873571965352992163,14136488680551811715617210374381598622017948490045496115178266660444757412,210648891021565150469868956127155622120643846698500934986965114325,4758636299129437525291437789794197886977917248011884552370286542380511,1725642299074990548391397745027168572412933859889877309740941958372863]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 41344603919809803924367711626993950883320867645230754082382270255527066049295857549256485251038224886786355781304030436014350750072995526821647102463773703711554834606600492023321469639965596188923265143734670834173391653267218234717820643505771093960813084931479447519379427248368377596985154469822627052179460950731575128265030434492185502688735533927748185787528450218875783059421123229201841175815941642068037774443727852570891015542041581469404638796608320259247430985641185435373480573531394966758519633736156991857654878480814418091197321524781268825188758323426038043010244576958744781960574020124763817104966732594388789608788113866545024695717951111767008375232511619969736130238007484332280508704031600852270423854208865110205889951829706323536779260083255956467008602677848757659132533181686804678850424575267960220263695409126575581000643398857597855282709723747355747642886397630012785658781847474356321561770931379411761902369765654288383827944461934749372723590588664506855992793345117337121368962773521101601128305281988704852507944834876062893955315965899101562446992685108541532584073650844585272032303128044169560442351500680329005159055137112788236753264753097441204533241302959397270748923325276245791062936813877153464042070504471528780511109489055925461686399974746013163885985357096719570165003646141904852532994301546066414163040434392183846819009647224399459558869070613131845822539561396757149309761781299742138631318282049680431650412187512082127382732538975147950467926163804509190077146477407496722817230559818090406511837008191188880562925490600316097930798334230628372619266168303331525247217209687916092391990619017153712905407749170146058395633456825152893239042200577694761701455380485596972266453883766988490741514504283827835060406520218764864785737298323460965776425227244262678601412995584088669325309085215927664574437023131641926158625188149604667280888852974269733180935787088221001376612744366830384617068777934463984711160129244192455120596359069280917392377825901278435756309863797586003466714581504196920590914762218956293340159391547743829119729148563942840746659786576467918699451056162847266401613630828491267955221556267179886740491242764039810378195600881437245152086671202823497722454731134794577372053261458732738921296964255626965322593126604108118376074873101349385445667231765183328022048350051684342286721016837509321217837739536220847214431046595037351388534265197303873684885250315033389973744134476516170668708552201213991229713018916152068057982366491514928233703524729858936859442075394877408343422695264674152235821429272687607491951166569396000025501415129040172618294830839856715840245181639275464005565493163888152126643159167272171512999621351068387455370003787820370960335452226442292745026414961258424938009685106042820805)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [230931693194456982004686348,2198842661361938574202359799600,2535588959042431353140838293297,44215420440681934118346370660178482623117483499358,3387273555357868333020803194761,25111153472906569973569355380656543606214839234819744606904244,22499584899865954109011458669592099269979807463901291335835630,5296675781422821721958274506158155943985665522658299011055,12981970303762790796907863761248240,362043144118081868926522285602151760226194139916720189399955333118,24988522910625383145545940177707007]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 3544737346121820292208875562492615083882191404009841246425043103127150023834406729087321719044091146452005193319833493216232331755572370835424226592541290715802623672471005518116895770975813131967026764526395615205864850638734478011351030341652387836288281405263065460066748317253509240939423789654758637004927091275352673869664434294908921885276918835534403016154903125641557976856305937991951720894304453992846556930902603867298274580660900612367349666465362046791145155475000033880820204191373349765018822862803466373127383050879724816847701035915819902976921524445765408702876478990310962326903101303204375274853276485269470452851178482915976785756612402945681655638067585425091391380686027006001891962445555269253080131127102456580099473720356741608080595634808964615955008533619519532434671533463736186574724300050633039305745894532269865478419990102741035968554598740504445431074384221812439062577126751292577351879690778522802448877356777454939096973803316777047231306222562034927756042723407139586977888663694907044763317769656987661586864336310741325826010849691420780828372234158440591605580995592016961951704296780357156794940900120867727663731150643162682736187931167676416316439388197107058723336737153763809306118158173889497561085757825846360589843501578297539241964313346746088589922033698366731410638610705302747754495000695669515362973455125972060544818257086401826254626474207332382683782735233281828055047245764510258125305376400246554225192905480355950920501612703992961491802393835687248365475561890095253295430978629289578270062668915105910506114839551661826619586624111576562882986143443002561777164803561381039607122261359624957386735015045148936637464505148843353360510494183459410605481819532737090346683124242707036313864273602705291339368763939076748214637441819410599938819445977456537631951184522539566953572069298786223249476358705980089223491183125161200045974343837869222878667064354361151177434767929388769020749557096296420948701539531662922680995544007147485796125270312461879807425428047390113332337119051080679412531468723849695079648543715283814199353675632464311119166487645843057900947068810843260950261280959986863800058123008898003983999368594247810047785862047291459323891301938563530920640704038590383063372549075330110629199507745756613867541572651308186613387374674070438981794337869165700351101985306858042940872473427180695084766138192797380061227022419914239753052272165263586377234713356551542259401972233649737143945706411019498561293013118177628535345531681517184496722642586490202376709878024543687256723802647165600160700729802780966985723412021329359914535250476193932995036368067188197995466079287249964164911050745737880831897177874255034766223636820722673122336064757482088541651437748100442188418785924530777603941208282533207277650142861455150542898427733)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [40926506517024566334492621267672327392582326214788,559494049074085974313623098762879331284071606146098604026471309544,261155133310233358740513085,335269940986051833838612336877128777110400299394589135,6277652516898185894334613839842984841169621194518898860503,4995911432091107407918998422002013817545351640,212686865177167964631685059965526794713,261146573516760339553346011,85080896363042316620231662709347738076,114741616453826454426903715431179524102084602814942,2535598631334360073257547162081,696981374102783342632902305183213308928482,2371542316934447490291078617095848542741735917405620490553300770136196406426657261,295005055755220153918579184,1712162323933315680569157177188018438179501201462393718790682491412990,85080733846266708632088552369308885503]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 4992488727622521356895906416379207580405648973154743324656167528895440276189927562440566271840220622746982486213019638490913865316341115291827888948253159764674884746308421806819646225322343993104545094913415638929222017856435407519020919752179428772502734675701839491027241642030539104993202367613472815272813832796222489485316544442456162483361658374359892642574733033378109371015290163450078976980536603610294589562757935404609854446596839703641669068696302230458739350964594541565596289270036376708272541972837776598008979704240202748139887316649957250552824424345604507605434398926772459604326645046622702975252670308690157370258805838649429759147892897756059582478625227514036389443324694073407375348697419172713535402807423131088375119157368496823834571043062625614112818169461168470041181298256791557506977742682967226263227849833718877708349722672351464391784204465574526971880861411183690327907741566518090651082906306622464940355882154979172803463489411913306982561890036118078714176864076517839924919212006033015492872621032588554844143773938121775821429201167983661541686205611954348758553323467756208958790451417792795775989156612561517074124755524118344059576210119933855213841898970888882896414569148322880594862608202189649070387141599245563682164837262346671016757687041749550773512273676021583271184294024079124611277480133010546115951386691357172374969611709687755013927905687297326928895762117014836802095368768986548142993942053634064863938547749301721130944712382940110882954114025239336939293154862352753752226214839250053748459605038795497050219521113546126347806466327014360893557315258421683329561714852170998723776356314084055851153918284353331612782628496349059499212597647101135051714261594142249036319322559200009373846736989562090410135994109269892410548526743846970407961549898552451469534095667197685057115034363730937681366096452170668364850091734962179342785546862319482629130263430678676228056993145068604764938891042608801605482190414898283348089960696600087299212427917475467531584729247359016386707258687268834661738440860227186582335942657387301687148130992913054324731483406342251500698124225369955895255770811192185262785948148575575609488867059984859473263786651040983450676063094308716331955647684602472328642505550324850715994500029919199993088253007386231917201595612993614620375639829818092575727269611757555769608914122213350519014060789985899276857860719995298802084757685050787521961723093263471913522213732485946255077816433961328058348494377327779048383112461858514261604507475664276426289894800474011124803009850187898387274822858571196123496698258382695544167029632318701456710564899211575150644253693599222331073293722026360283261008663616527957190144382206688485425762269913659843050698390192879965638840124623340104327572363984132544247175166219162460103374952995649709161382834773314418922757424158304923001606830068615668233599081480)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1725642297266890985507656943340995486382467788888268862891551860646400,19797810741079603956452205192438495,85077488393303639970873769544018354945,170161468306621801532326334147916161950,22499584902852532348014452221590419688647863168757684664460228,1248192555935033586061673338328474785000438206825128909,294995610878112840958043088,2535552680640932999160428192722,651914182440691268368918220860931922265349798042720810524401728402964095313652257670855844837,1808324166798580332094886777087517199120190161894765304070927328202430015479407601,23193144589802342586857361093060403370783523457296221251800894346991299972760932934655]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 865550262767475324322180084093560734403505970649965590759614588419210984917468310371023935768376991979973536512539249818212651909092467921624247756372981173221752779479111704925482459848650575052622830315429946277311579659583758560090982245049030733054270719725495106807060452842865478323260949678417302077363055692108020166026685074695741917774235073326420795427480561309887506556037756796419727255738714424273874121798129587409895196632113841653852375298608305776137514971823351359563100857061324524601815483991063889922484482451374118329190137955143393878185922018283979124090893052321285549708603800574051299987527196239406360962745217258790467832206389480028669116659078601701572845251534825681285922145001294638443235900136626934527701471844354945900622397886547277469096897330280793674490923067862277787096431679988117742695504981851324104878775029995248834315929488544168320700468142804015550048905537478179522668341451628023949695539063505892637913662616717870630432302987711951732739540229292556993915376098042542000648698900987888741532881850598904833230181692874385320456900378497348713742770656463620885308659533840939205097040079916763034862591983457216970537790428380998400131811686682918207327773995873832527147899003143960378596633248030733181762537237635870511405035047212108343148626010797680412478229832128656519323089950088656838082395877211071491923881803274529999873892918782061149853022749121013639427590154229646710341793800150505132907444411497242448936585268669797017959661018747956289001827540567369438990532132950244785289083922204157654154814677324163122485542085985687896609344848036846916044916780993175132776484577076481950657159224330591820125597929456741779870198298739890072755287989477887402466163575220823155849390040008250182634505469737054326592797616494587587067110636942229663743868278802728352809789612439528358554355317506764958242783144118350622232538424302171365992798906370610921417965554784494070306871683590833175169558100185874929470175315589662946919144674767795630252953523085268480533992721611919609702381576116702888588831493199636793814774940992057723260729013727821157473223191577590404426301244465930797577932641796179660416373203375611559182373908555062610741134101193929328990395203000525259216413100460652126101786486255477401876001383724109728391462267321899288295506103953217229652821350856875546794369472124148690864390479718443090857421668036202463370931875824017035864453447721321484454166681141087024710441984039793062253963586167799449833632787695553360391811289701351566651091486086173074252085067698736881666281463827639188158568518880581891078567237221763235197726614400685985690741700258268718336242412949447277208640744716264612237095524510907776076639802964385073678070537949160161767745461201119637714573332935150328105827499854138101617439238664054682586130821765128)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [492787592566104127713624295336532064603225198142268884856059741337543348944656246512873602904414537311280,44394753342884560890744878973333665101611857894753722203300994,16815458861066192325006699168759392951943881883,1709663027287422631483229213035055180014751,3050424501787622185336264353047,17850105166806708746323925549344048,3050435389646270299072333768011,335269940183154223306648964509426743011622564452033868,44195406298979097354244122753888604208811650507915700753327440,14136461705794799785801334339944490710282992526170617112724358761994970547,25111349668255126994017943528347593965885112320336061058704845,1881862310573575060661037983182,25111153472906934546059293521089262710075285876034838888637911,18595362975770041279963,509319177238231928238015655212080669685734936551697592980224526271035704735294536939781678591]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 899783172258407957581992655385315070665537182354972743435625267680445722947502294956896979649056495933900294784913793634315700368555061968591066399222356028614436417951243853155504792529192935644796204010497860600293320294879307695903911589606101932767435672714779576348309495288376143828043474746305226693506981256301803887958788300736619929823827376147825223333345751804682101197938429796403616754193204573960062457123449211662218803452491240478037072271025520252801148681354851217955697680577184592467399090746901495313516081530584224859258905321010352848793901297004991008188121302330621388182370992168495806882600900212050994708954722414118258137481146505377572661525156177461773626319411536748717974561265183379742326106635046572926912624321199346648636760839055224749709140560715263884836473013532709575528774908826311208059705502158965157228198833507546923030388719696079006125852599808326573546011828487227542563819598166531328813641711617864733562773228482000892840160345363903715556929264187433664756249485659957516776385681021237571961780652972146871546179336148582805522877071626919616736801841966678598312222314718011413568322789513516727822308025401685335771554118316817093092951889272360868969755661670586447941433295962649302937929938878697410861853736365224441447455087260205961441632458418934832048207259430426357062613410670098468531897967577957831845440624243096445060347296955760524769505188557344914383626136047688743675988588356552876828008069857865615007161532524359113645318516667554958448594644019608344286499655398173509192934993985526903746437387934833816854683311211413379042309055619514546830581091388102838441394881939477678312919267223871783735864500643808933687896370068681161505316751168379751733048787799257578917476233057894999286533254109629895196396651889700148107532089067401227355740223223821639756165236547196942852194983853608394184742779490848862911773113748947105342533325007612430998468590901992833844594850910730331091380315747743543292572260187402317357477695709306464927545688773413027735862394079726834774388337600899838073360021513816773771149449166095441262835155796858529542690219997132016260494800310609768937809979931999701715347821615566463276546976060133421936979394579208427767620095397638444472125256863476865409320889486847262483730834514186518958757053359521835748360351027897164701943648666633331445671922221300218422942391899594313877226445181750079214614678023262666786410345635648525827920951833664598194091822849127191739362863245996841116426012092187684560583958817657416518915846732459947730085889571253698559675621588072207081673025241632703603536566920344564931953813892212788324849463045948839811112569322918576423997352901236296290022602164243318926378205259190178371773916633088269945371543098518498584916040321334554662703934736036)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2967246637057436084596392579392441851136079932093849069220,921934237345530284661988313171490849230783795859744422,374185345663081161003418054597793920163634015348647706,30936500078693965493945044269207863596253683630434042543269872,2157039294764822434581716921344100194780756453332872884154169083488245,9367379073932472629914778122154289088070628516377672837117,30994067232652403608836141930735615]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 107328412848445261469882802918766742513340904971683078331580839684529733064080926068599583890970742558055950481486047054011645392148530402538426737363341608777097978627649539264196706881319430698101563581203970630520089699591729452266841391639053876517886906216947421325678807183562183848320593684220836812407192780517953954199442715247298935695425573204552335493274743131065107518348496878301693464267060908537514221056256715419733430092956497209956683205834021065764370940633391605870316841388435424589041423071333901432467715958331608143926773722304030081088256737361883070777309510944653691605951304540673861714543293041348286418698856661116470751770314937366431897666445474109520775781763078183934468209572156863261230742642088916538403308114435661650269352527116186499455609826867363504654578781090040621858286372837839492264148523119515691658032618869865333888509262144129636537116967202041297267084193577967846935650536711052703044495888768855683382689195178978745799042929780264788754569577299881365634025437818807820371617593914187569427503447135289056508756802243917293581134311713551768025183286908477091607474165974405689061436813903282191089801500967862935765231718151568429033637834436811173477156697619381980728041006043510047192437506676315742349965996773587213178578682672828037682041273563135300622072841968607265525504983677755079262789645222361336312677667429839907548617342922120645498989812631486912428158502996230013745172071198127903467433638377324854446828574410262204943405113626462613608665931712042472886253684233568446200458694833921069486931844854524549343280374309314005650380178015772479651156796850287900432306484549509511980542818601569210052090945210354509295143038639046167565985176710165884667983410800383560109020110840860745405996299739632285763335943377972097803567052619406157095839837890890542027169486825111110879522233820424840018748753365130114260094143940001862328239406210908258483792189452591946438185035595972011599924091558185743217871384494927426735602655406929212468383065658312237675899564356396383519577604205875556440869729311672183825982427615902569097025163784496138063005491356518175135896943199130262260398261239832507596625981836822078221544442639754074661306057170254938690747740566832424589590861776035988700608460054319460298456026476716068026415503669172734058846939397759918124424198855289129029905956152265580664625692700499670480760443194962275841343493850499449761155281480146658179147882240916548773246390635541861581535126665273608347022164504118061188934877222984706090690974576600460661597694767280756476755173693795552634614301707245365384386519688866425675406753631216313363311633716780864689988411364482703809011561615695754564759081988426682479258391421509972377794974165398347913222595041588314526455536142174900541448)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [461828406732355221535451158,40926506370013943274737422425467131715284346792222,152342364163586595119458633,1725645590887574212929323438670410065099272364603562607135134518274416,295005056259504555800029553,25714074034495517172439944010125239135851262453129559828523462,25713755239503691326875804453251629737872981981308291530549751,14136340379450368652743127322467366450972389567326487555703660566720997887]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1897966113487055966440654160560370444789929711795056361657728152710485852894042835840768038425706072072581504308411494558387498895982568429184732804266299410437488946497959877189217727508616421747390191820028996561993739296261819562284978358897830315258448983565266946954657767695138900282632624076870135774675978884950183982792711687086270656738820391104468709031584454475334413123972545713465557604250117890955468263316173860634360695936000538010545363693441169053378661136824738952474606855994030579798558021669680514917478495627757107303878289865780427498221262782839512069398903010952096166482796133701606830183783358947124617626712839215686325919265183609123588317152584847332244977707764206940007181670631913636456617348181818923615006377645084928601854934820262552443767203742003247356389341211545450513488756635446347477092318413775568445386444420119414586482039202689250952935976520473605347575525708128503333744077564342895484723770772079385694532242293225998108750837187763594860348629329562341572605487744969500614315841489666984242583433527620015435620642881884776094279136436669441214729013087178072465792295812490959283210530226018400356631977746376053216282884429607208539899529945930783503438059496249143725998282978313231901133908155650823339579835099172807772959984192004072986111389396479909377764549580546582153919150053016517358515573628586620581955636047035322242196376994755809478887925290188045424462894135457711239102352089250664668284164028194691549784572738035784006082031702056639039273865288789103009799100794620527772888267429735642811386977944483425699058650298429124363142916062464290927498677729599344650614549944876235604590817578664623399521476113204204321705162636824513048071261037521373904193509602622957951130512668494928935845178204537633373464420151504350240275968138620490194859647322244336750501117277600117271800896072293385491379756394519941423969801023751720163954043548526442626482674854381423408242560087083014165425119897105767951778960748980477418668574768962142675202190583141078020878429546774914684919379456184973977377583581604601272403858900200561480676663235107504369195716694089019286985333784213797949669307128370843910846198292115894512819691636315136354160356578939250968323522322509094405859935508820508440065338796845530173120221427831027779023149769375734387790168241200390684321731873500442270572170639014203023245387732636006104908153953402848255739856031208263340630154542856369687451248292634978582430869734750054340537454128067502230187575920369951060944280459230036401348486866456671411162605133690251342505977798624596732681738452763354818767749304735469392735672398763871216641764150430652580717267924733644816875409580087734611494533276362662625431763235014869188325281365304950306300924127882141150805653797586738958055365056434248941375730995798005)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [404819031583429409122083130602838697260833809312217419112459463454,696982703249649478249851419846925911845690,2159119771468162565584593775475,40926506370013943274737422425467095677691234806685,17606716251562299090001936396479440,36011359208764097850321,14136488680551811715617210374381598618029696565510075643012353394332855250,1725642298874123292858659298847943580807792867027988326893649943522283,115805894347797477608418404959701876569272114846610338544410507733420674051071]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 992730251977601341717977726897495200906336366642489769832884702930539024461347907373853979027678928305726149922808955117880426911273022528374889068292706978614292741484899191314553586315737479574125081718283815274284690929048874597240230528905746026510716851677871981917724145546778319153350233063077515073157341215376756057620596073263308947012014886506361603464900129062569553612292066679812839298441859116266476177096984100091645934147688537072185620887290050399064414508891515630752901424382903316892613410587579992075263841674166164233526361822496414213156697325542556676573396153682399107687714056457043234656999644006792277693665538108340124372113211147893087865356600390977538175645891807004582007524025247871071915116839189398199437500913831690022670562507201885080210809523268003689568119935022360699345243580858669702392541249618479608306453870259272109026898332429769271254574598731542811270961623257081659659694094767277187628466093901667272788772684250873182957642996745491488837242293702548733443204217570033313893290897203560947085363550021824724654104886349077894103762770522224324057179849502662549022235987029036878152805611604148555401101597276448551180916031702917246100179814883212842025750773830603064467217338261678335871754564936371168593298194063982955471182495054332291872588944698412607090300145335643931466660564775203623086488290807870660706536995627072221466256480441550056110888479418862899876709167003034285132249355017399465223866893081080712045905250672032622953702372848878731213132617220739776290467404683303810665358071206985266335879535135701551751389219311011484264599848231241799066852717763051448427656097884318512405447931923219760781399458629514489921416243643849992670526129964852954664317715240917433303277917945327819978448831044538878970739078428139847950603290053030931351498555553988029820675984199440775749811319882176571394833879793547646068601047793834331721453629534167691274770126259795299722899547235886867351117934568361223821181054068499002729346098960531395716287988605559625899836073538139494682353651039705526205396071031907079613511982847444040269739835089518036347206554225274878092408196662436251201670306839519163521685707216437793689317971182190851888799564645082591414445691816182121978775924120497420929679612394701193948656765767574255214296023466229734222953802869886101454650537215530227033339859642114788075035967575742422783138027332768614035151011386072545199327966877933840813853170215387744867771893707543060803489453744294491957924931574351932604529893094270507233047321570345534675340712797492333400446683452742866689518055967226128751028568875748807904488577824242676630076929768277359838919050237026695094945986830156238983021541032075804328076836846930252748682752875794596921872654382498520380140921043108688616496301726462161163595326242248716)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [4995911422120842684904470510921276326500822513,4995911422120842684904470510921269729431055858,5397390190512931410930953449728818676895247859,4995911440066475382628493807088907149730311668,4995911422121248402424812669433945523904507381,4995911422120842684904470510921287321617100280,8631389071502349229455810976826106205535351267069417418239]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2114458978749671513352910038015175856076523046987082118260102859853691349116271716282131058454678523213176988104680260040550055775849085127122447542151095497778779150778777576712783049490417002025960766025471868365577519315220416877334522162991452935412403797016951758238691013953611508348111618358059705824952422186106359901221270501378278582237640832964001578198114030643274834555539464457105075020048489494074421360310966801847504968999421195741096111148629400210473539512324283491907928534400247595436813715984539233413038363630494179206226134210360914886972629475653617840967118691309760033895016943331492499576473884984198282106651101227906173525793564452974913046052749502570555491671643473745488259495583821939080243159347875479988363297465162577041056793745343315482941811919827972437295566683911290123579563527175036843526859271538009213646310836868057383333219701378212052185837879368332161893949265550428049499987084748923425096308218684600217621232369383233300276218695325764818479242107054256823109657419568271234704811364996161102192348518788117511395280195948907124677580852941995900110295201688779561966186753907406591157827134463374264343395143813046559138738397019035743921326422821216652860291067875134540494350973132163970012219907532508522136814105498817571150380799604343341497781927404951510205405232637027464935855190945982600267350606406442607346764085142109328310183375562946745780775506006438538621598768893237175630770688462177624200706984603207205761841008081907329087138725778618191720739614047518770712449316062947580204092601687681023747377063320303651210042747968944744079527102529691899766658880733243201289266861620917680376158434546474838199201620647477108635759399393424466933009916177302888253582015212705797493602012027684756612213897314553202409315985130923168221709092234090161431763682346889122748950157543096377453285203501332327351063260326074548711799797616641554758110725483444709980130777702059571984553106703655227596999332949286891943325433155102051600386775213955368898847320298001132656893700995943804349129614699339136820457945602559344629011522566411175449824909588927602978641107110483804197041974733585290469289733568244139007582074127382238334328577851623800704355922620284372407275328480484786874409146640246376287158756478380773935039690274801871866135606001755362460072902999381362678466436645813630598607787365135186587504877413473003670122544097415609947762362878269873492018071164152570889529395268190047538941499791375536410709421508507932745326059683317019828894655183344035170177588808431823807925659557024856418987957733365811836227814368701591299316783941392712171185026954771794867566841004396882079476732677103352571571182949334078178120445297188830317187563104141825766089045709286623256713830393946510025874400970071787315788607008271193549491748936211019444141)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [609852468520610679309627747915192447987578]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 379 s47 28160 (Replay.Compact.unpack 379 28160 2619966354183001130596048430862547576566159001952131026560198036588531535341173422231085221549034789081560673677557052307073489137248168170413772516136458109872427497008943667411576709850238301309806303445832196676963576694771012164784793900709129920622378307900702511065120596319536422888178116895162935442938140911233689971037751015290895308321047929182635956625040610644833175943845958308202775489874660574277395607337419205054940813572905200435463434247725901089398832812812232111718917332636066998441837300990731167718169131132736535976543604867863518634309058367874705933098220962176457641491495406931593407658996910181874977233898983084423205518683835754392372535341100036860512237998871955624794257190196906535347799145151097577007989724701646601748485209517516822741556122064684921731312602126285779789334068637996692101253824600429820950575566594775695971233429880498887722224448662440460184557793409675052216510093340864268171043989617255561021567711776652610861790803319324370412468040088302246407191198431760054023062993882375808593996612396508797962597378574771658567751920568368581443870955681684705241913060517632480953479083899392985606946211988929860679140885386835750980737040797314038759186207642612542400554932353912268404081645614031762475624211920667574202842262848480518571963191815057201534253537956523166757176752097718529484106613204552174815177788764525029252034665089236001190793539094626837780900257189542636693667282724615722075985884916071288421850282926797394186649855063384317009981287064005198178715427300729584092645173313447130655178156724444208656552106034348029754537269786575884841074890130469954104172954050250643568922000693621709675140522946419661430135951278646492917464467225690119448225423987867855994466073829984509992037301723767597720073317679750310177262202252578682347186265279749632834782763635819926590308751450164454808088124424816925051109751426877155368568093611105488972128176360991448518638534612418296509070518470414985248601037508839302696737609591348560104016338581591610294492000728837306379351446544252502946)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 5193564509135646226469548357853184 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28538
  rw [show get s48 28538 = 5193564509135646226469548357853184 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have bit5 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 34 = true := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (5193564509135646226469548357853184 : Nat).testBit i → i=13 ∨ i=19 ∨ i=40 ∨ i=45 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=69 ∨ i=100 ∨ i=112 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (5193564509135646226469548357853184 : Nat) < 2^k := lt_of_lt_of_le (show (5193564509135646226469548357853184 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (5193564509135646226469548357853184 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=40 ∨ i.val=45 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=69 ∨ i.val=100 ∨ i.val=112 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
