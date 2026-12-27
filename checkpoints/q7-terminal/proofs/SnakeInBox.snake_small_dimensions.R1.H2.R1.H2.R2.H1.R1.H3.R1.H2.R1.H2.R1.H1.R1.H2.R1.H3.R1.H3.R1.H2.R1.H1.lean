import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
def a0 : List Nat := [39464374272,28589718409218,81366276542467,151735020720132,81367350284293,151736094461958,151742536912903,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464035519238168,46981746713,62014132250,49129426971,62014328860,389272487235614,406864673280031,371679226531872,512417789546529,389272486318114,512419937161251,406864672362532,512422084644901,512417788629030,244108494344231,244104198328360,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,525613538971698,420063108370483,406868430917684,420062571368501,402469310664758,420062570450999,55572860985,58794086458,63089053755,58794151996,63089119293,63089512510,459650896138304,486040249208897,521224621297730,459650894303299,486039175204932,521223547293765,450852653797446,521227842523207,486039173369928,521223545458761,178142092431434,208928418009163,459651433074764,490438295785549,525622667874382,459651431239759,490437758652496,525622130741329,455251237245010,525626425970771,490437756817492,525622128906325,208931637792854,490441517404247,486042933760088,552014168559705,486042931925082,490440978436187,230925093015644,525629111111773,512434433658974,525628573192287,525630184984672,521231601340513,521231599505506,525629647851619,33021464676,31946543206,31945494631,33020809320,33020285033,33019236458,26577834091,26576785516,22281818221,3664450022650534889795930886254,66311589999,67385331824,65774129265,65773604978,65772556403,67385397364,66311000181,66310475894,66309427319,67384742008,67384217721,67383169146,60941766779,60940718204,56645750909,302267762492004626020765822,556419732115583,547622564827264,547622564302977,547622563254402,556418657849475,556418657325188,556418656276613,538822175264902,538817880297607,279308438048904,266113760596105,279307900129418,560817778692235,547623101763724,547623101239437,547623100190862,560817241297039,560817240772752,560817239724177,543220759761042,543216463745171,279309511921812,274910928015509,274910926442646,279308974002327,279308972953752,560818852565145,556420268658842,556420268134555,556420267085980,560818315169949,560818314645662,560818313597087,552017925607584,552013630640289,30506011840789780536712618436202658,295011697808224143180173483,398064284766385,398065358508215,468440545136829,470623461281982,468433028944068,16950504684325989337030410764894259761806741704,27585315141255268490995351576252617,28883389355891336869634975299932362,345287726633168,252565733509590738456048842822395793620,111413072085,102286266582,25475914766627096899847914417197271,36750057930947762262235,113023029468,99063206112,111950074081,102285480162,111412809956,3773395998924552176819246731493,696981374102783361978077160749058582122726,101212262632,3733781917667420008022474756329,295005647095979992025796842,297431763849446150641553643,101210689772,2828570663971066093,101211738351,3733781915305948501027127824624,3477198968457203953,20284875877634163164006128634532087,3763492480381300689685441286392,2069153403848387370242970064074012760346873,110875087098,94768959739,3763492480381300689674971222268,409051883999485,111412285694,3773395996563080669823899799807,696982703574168056091517481936670884892931,1911606726309908463647973576965,3458977827935523078,4179440331810156906986159476999,309521907741522755330183432,309521907741311623594217738,2466237714718169757560147808523,2972668251002507533,2468265072334999823,114097164560,2828570663970148625,379621450422038109478523158,295012731510465797989470487,295011255230437562432753944,2179001770368223919152820293914,20528215269236653302680787537269022,295005647204097169408266527,30506011840789780536686226666983712,30992789678531565498054730271527203,39195906343,319167042423477280056840488,24795162540335207420201,29517817253581004345642,29517817271173190390059,30107896891158669955372,30108185121534821667117,30108185147923100733742,3134852824983638320,3711348761659150642,3711348765417247028,336089347386791491111817525,31584104822205959606582,31584104822205691007287,340930363831959589640278328,32174472690159777059129,26566410312165588341051,33650104160455031427388,33649960036470056161597,33650104160454225039678,4143711926126645568,3351060798986621250,4215751927441756484,4215778316257694022,129756600832327,402469848453448,411265941475657,398071264022858,411266478346571,402469310533964,411265403556173,27452034198080779260238,33650680691584670011727,31289353326164871090512,33650680691583862575441,48110946184425621393747,48110946202019418050901,3855534333513404759,4143764709665116505,4143782301851160923,4143782303461773661,48701314078768254816607,4215848693592887649,191337842970978,468448598135139,481643813507428,472846644646245,481642737668454,32174977212080062009703,52243088967314674127209,508035851194730,516831944216939,516832481087852,4215875087778287982,20771713134087215073809799312281969,2047375332365407694500056957029581749096819,30992789678531565876379095108882804,2436561010782828160068721873274,295012731618618168333963644,2416739460830457272853517996414,2535609505025602480425011155328,2386981745581888718978416480645,2416732202847744546635873948039,101211410824,111411237257,4060585995976298829747195679114,19798018802064361204413032713818509,37635699906033354150287,20203696715578226576055978371223954,2416692306082340262381890441619,2466271564641623431916009689494,30830530399283615123786943664918936,393640733708698,3224852227480261020,547623098323357,4060598090105047969224826229150,2476113429001218344078231376288,251482546378110312668205473,113023685026,2416686261453242209024809800099,36750256177291491479972,309522645467146318597034409,23762234893601007636909,102823268783,696982703574227489305465317472948042207665,3405101791461773750,4233764126655844791,4630230433353634232,88066000787961100660617647260485692011685762961856,297428516934245611226206657,309521907705489559727772098,110339330499,110874169796,2535609509748563508814213517765,86178107846,2337513710559841927693408276937,309522350427347328759075274,112487010763,114632462796,309517775202462680950510029,37783526058004213338575,114095854032,112486945233,3733781919438559667069225144787,169494257635361510844028435956245074389,2069153403604909313643881680776333404279254,3773381491076774974126438879703,26612432974071876165585884099514846,101211869663,3535711512562530955135843832288,2416692303573204730794384953826,20771693319789193640304440762831333,2535592584787088904005767172582,261155133526665655663464935,95841587689,113021456874,309522350427347328489656811,3783299521305122741461758972396,3783298311640982981925326918125,111949287918,2047375332365407694500056957029581750145519,167502200840368185860295686196086313458,2900663432448315892,37339615071783410504184,3477194569871135225,30992789678531565876407676505526778,28558900526089675608296530588996091,298635670749404501880967676,301055294393100497089925629,268413411711560619584590335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2316334104821699748596179161149186555867772048408458561011443527197496084629691134767637401566377342621852937913186615060529245416032771328956762322418651682648180639864326808956517153557981497246693154380568572597317617253599513902716621474860733604505946910901588025901330256629680386827759445574275432415425012371597536021112603097452093667482170559829516811424992364527281554197128143091537242563635786096005669174003278728025378106106443817087504110593962310129072692626271159169991779267853679031182690592956611204320610877226503808912200535081795671321055553062913442650267947373359164011599274602780064854414493746584920122962113384722607588411790626965430090752709760934632960981106917054858079060988858479120815251973596605542299003763672135454701467966469880027332020866307676174466444739476001742789667924675001419450796557983431282693113099395860747936790055729724340549912536475577958105404355499662400740799479156149800604894931390672737440327513227583685889248345479020279790193342246354847441721990051274683276937330667461262944021505682517200646087761860043868723295310120802308367670347653946889262294739212484941670702029574441955500723361606234756988872828266888023482318124180897076702862874700436054978405964286096187915254759476597197344467297157403858346496046787559097517740802380587078648519560405250302114790255371701615503631599208936927750672401344384273478217825298852147797189710040513592821210286076405223479887046546204636668807041657056788614538237131892681335251878594434222069885348186504534819868674875380936225741664393404483597830579789096285927917162988234644219671444812269137144151666949727229927725286756265549891797071623059181585910873679905325118301315352936909347869616507385861196161145353433159083713460608111232030333759225741793282216221118513284060262152089783432782670248412034663403626633301400142472906449595866775602080654366742258809381180660783721379613059011729524278903169289866291275938008083562304949709069383324197635721880431203251703725723052940848578697608936253172304126998015081247006455028569391497170258409765086590700911836255607373108618006535607540762543002280064230141293416324122442064616370991540712993641723279452573455636506121219969383671661691991411098277270507189978169941655179854532509981213234710624015563459980870573687037607561902121415578481720380716725408304050233472308172078240190151456787384609894972591152772683340782919744115938072771083550705424150129279880164701849892331534274184635692152921080845368759633888659743468460282647368166614675537230181057891880986972049254346762139244614192008979466481443678917566264600469685795916520946259424193527994893153290055257570659375342334570478253771956844370074562709214443981388104606714879817545572963220476625342489725252765657315175401027855299213556107921436861569312833104040275336384889330695054872527158411421235831496245568812180981425321794561732969177898187114524074044010730261252286400247635859239358698598505456798931985886499061393423156465199023096964592744652027762755508086625907096563758094962023593647496111560855416535371037590051815025161254281741890500340393143266993450666565985421825633135757902245348147757593308784989369600235318594049046979678337376046895710337719083855540760995917226728752404303035686293113619663942855038156358434072532113718542755373155553572371671177177491014417195015164995273276949669935278174102664496313038757049906233932125471991768231349476652816236583193555398622885820412366995633954326811326160354201515285455089312390582538159028421791562052102164972503867613855247115702889279320354981337437829317657185927131402360238953261876187024092732900759781670935089914833445844448881712065419027669109394220344228309170012557621803947521605907151896471729040879867361401210158086412900169273050419228030201097678048018358787937538936935341381420083281414705218056449986406649430554630435932184867906920683810662375662221659169766782060691517165123951947809822289637313899992345581672009706508178491102036162704454612358300109954130778813474438601820790749637254181550501131271975783334851976080395240604688822378400437458364281364789202222782236889787213826603075561356953030827708418)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [17525992690126003298043480203366915,302259202013680962824376836,308312096280054001072411143,147559967137095173201442305608042385929,1911588588438081488895001268747,2828579462211572236,2139403405146746744934171709966,301051014243997462827766287,128983229165868832938474230240881707756110817661465,3621230590160048666,2139420336602033732033748537885,234629593484644387390327508725795361319,36750112053307322602025,295011697808224134318658090,2179001774795568617424694121016,308312834257920928134238778,30830500685095895032009041818554940,301051014243997454774669885,110876398142,1911591006289756746950906417732,113022505541,91545834054,1911605513251928095719755813448,2525631026440058426626016744009,3909566521305731659,79295429557859628966097119335723319337217660686931,3441099793833661012,86177124949,3909566521306518102,2535607095586705494845100036695,3458898668467163736,94768894553,309522350517476503427224154,3333000191993844316,4558164037853516381,2535607095586705378292838961758,111948763743,101211345504,309521021829358088429113953,2900667845796958818,111946928739,301056917958749768822231652,20528264756611389824956225522438761,1176144145753431295097907438469287382356591,279293744178296237845058161,111947715186,116243075699,4288379048182891887775764714100,680641835962463888170527536750125757370998,3441099793833464440,543216461877881,268413411711560621195203195,413470488450011326327755390,3783299521305050677269577536127,1377628527707426860614413902442561497010819,5575817928178087145992442089390659275862708868,309522645665377284733538949,538809288495750,1822466579672259847426824639113,680641836124752875560683749268301346640522,301056917436268435808064140,114634429069,102283252366,2822658050524519784743469716111,696981374102783336583550101968687838139024,3367343204000553657863777161874,2179007815440115920856705536660,4053725690921357973,2139419128709628192471013135001,1355828522015276652745439192563917984010919,3367337156567550485514051785385,642530211840993306454961979872010243281580,80427705743798627038721155850341847726,2828601454055199408,2079929089491877701312470160051,12901137835038651030234585723998903,393664624464568,55909083881604746206737262311732885529618213638851,5174301060790273095877996888073192743452938948,3477168178373071557,3477168178370843334,20771099036025932394994484458197705,4630195248981480138,18256080245173125262425025298731724,409032554287821,6824839341016204370939607215787699153641280206,1916638458125018507984374061391177277510354,94767059667,27585225974511820179247453560246996,18255753396360871402765121683362518,115170382551,1050917573835961764136852264755159160722144,116241896161,4053699299419362018,305885389230775280165589732,309521760131528172884660965,2466271568035752169513573978855,3377255183991795019451439518440,85078462236196931347891602451451220716,673538885160910845210970912489533541127965465553015548,2386991418316611182935186608894,3367337155239348846021986358015,547622561387264,2466273985887391398776219407107,305894982708713084797326084,696975390548343466654173791035206272684805,2466273985887697643546584584971,4053730104537191180,631625224633317956241957517086888827425553,631628547703307418531639776604539528286994,2525703575124884535462131929876,261159709220025824889738005,102285087511,3377255188124370147898277368600,696981374102783342631869197443093026706203,309522645737434879845339932,309521021829358072054551326,1881896164038803480619021931296,4269795122701570850,308309292032646041167401764,393664624661285,1600904358339723198760031133070744362335664460465970447597952775465988745557578625,268405146561409287078220674,327668424643460,2525699940082239386080355619717,77103094172332775426450737187856454534,4053730089504805780,45200380361210776541299313262430305455712102617894114208027580,3387157494937428491864644457405,15255065550300759433314986623613685945437197250,680641836124752875561421619031249728705477,1225160094902656701037130306925262658474955,305885979526554850129712076,24849198874864435314514955272971728498115575762422040463594083059006575583,5069032781182985712043330243813522596712866466336853577697903604175854,2535602258555117275268959966191,30830530399283615339979525578429424,30830500677841897176270915827012593,682929591717722527666391584847579066151183851466928302808340665343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1972154495337662819438756900632067720642637697502692818343099460417032677587881686839944431013174395240565991909322742890492542654351719865531609883387315744234824618286176727740006953974583203789371687142188692135275141207030613451723354758658674251687825908470973144445251401405092209678029345176166961082504215560710769354708449255790796029836121733135133199112526996587655980590298236050638810328651980597972537424986033741001594858083832553097030463530724839036946824989770908922557604616318990328146758080640659757500167137864798026645287643713823680765775119606711005368981191502763118985323367809918772577656942621836129907548315216636515367496617873887536454872564100879884197314615387556547155615500437357119546914114843904585511944630671221619958280978105182190347745913837392744531702580060031058176173522492907810335643253853758719467642378949229408957269010941983482793006405840784308204972852500747339976668150913581316242909672068253375693326213157600378849315754855064204864473829018944435390089669671398280972403492125347578205289609860217964627735845637328983752602367830744432985418075111481333244501707477709467967401992854056757120458451054662245898362446732383381321284302003906986097375766086419365148979329397878507177398063492888544309561990651058264056265037455128867560828566560192438780588390364216390329781380470820471580594335265640960225952013367364510911791688819609724048966836699326683833248521125215597533426830395838585033107454327971560091334416446513019153416929716037676111317356212881240356969543972254991712128607771845918045777114071996098790110215046446549467377493558758929233642683522011499039211696154093656669320683485013123891569079966361581360509371547751143828648201547791848096676288348560889601284181309079501098757097319135315599326953199722018702209579756080308845615775797908013775892637440044173239592937908698190819023667488314118838890753056652525509296827728979030538556472910616124975756549403779392369831972984018240058660475087073287381061249347565862233579245919292837290842414993070772086220608059280667912035659869802761832952378478808361507043795238916821593946251822330649125946199044353632142790518754894750952506410851355637054714246219443468382201717602489933399259299549683319957899124547242467146599414713252790795736477743635003301267801056320827098006367062001168225909782690006963106918965219740692249560121398896578598713608617453987271667695734585281399230024620072655518927621935530234176299670998219302655212936619899310591190790429668392962892518587272384062229055203914853858600851915200904892430823969976157200684511628455833076020413327697036533698949879329869180956495926256904313924816559530286905000172141901692323967596905959996896432954753794448308978131364580352649651777228079884133066147597608525726691260061619229396103121009038165672447757123311448229144953506990233169404901657234788853356599136235164966992713912666549182290622950055444520313397665873164719524087457954380249376109176543865057540668351450996157514814572297955046464595580877103022103676829630385611622145017242538608676310603864676014789382778798843267628456307941167934857415888944787853442318644917975976941939768615943159179250988881023533853794288042659312310014)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3033349470823950333331312761195275311274662860102574590463042514457603,2535602259293131199588933604356,203564637007577397354301688670751276490431104751456374438233770200313738171462,2228519375481486008107172140109,301054408372735064688071768,309522350427347330101253212,2466271568036058535243105211488,116242682977,301054408678979835053249635,19797543371422103634332423969346676,20528274693979708235415436524557430,301054407381907957998195831,15659604967093457588579049094681750,301058836167914263832040599,301051014117890070554481836,301051014117843888650163373,301051013685478532941747374,1845458154551168182907852350821319798513261165754862222651497392562427284343264441,229719520333741153487623354,1050898300030359705318177883607021543953598,15117822723560956043121637051497218517805777347760797627019960756188821937989609624771,1845444585165710684916000234792144944632734037558148664865107928566418492365247735,35274264416836689204472,165506411576917374084186690055894603004,115168154877,30830530399284500837703067544491265,2466273990020489103136084235523,1372170044828900630214494799638537179632902,2466273985887697764501454624012,20203399551929437460196598840464664,370278904448449576281895252247173915346140111812191111221590234400,408130330277129522549246171200316501002573943684059681477540582697,27499469450638845650198872105709947737781899873237333359448596678001169734,61873220743949962313673022915920154164000803320137282275120465,27499267237867574193494066357799898447448085789261356627970719926351861099,1355848462382493110697730643467762588063088,11107110603837383503385668898249786633925465459,2505891698350282099383929148788,6106108829813464540641921679928448392470830848378948687236,35569466286038946715014,114094937479,3773371812585659403318149387657,1012765404690796829343510233937731362887050,2456345078130338049196224714137,1050894312021853799330722224496501861553568,84415795379336984914649524455013488052,2525631025554398333770639775161,37783417958417406105021,261151148903849342881535423,301054408534926234663261633,233345855052712871863293380,2756535063923332549,355469362525309389819187473415890885547330696648795445893060138479,138424297839504869194935836519298379185217281571381439151475719650461801125375]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 110089114292927199345502752833467867384077644784477752247393339551600959045323241999058707704846545428442031868137088083687909937661515701749733323777407771813698336087679871367431563060343339025044571376159132952951488697479230083927737085800856181996352662412408348077920560585464561199494094779312024124950824287874825133012299327830817976213984026335906119604333428670137377149396501941657005506666637271654066853315136546299516974946565845356667719439907219231784609101419087763991072509431269157180741079786981375606699184045049750275370727456193464532753428898854145577832202639179958402383070017450592959606687622780105567825813519771657177725489290296743384966111542686375604862137224896404780201206675591537666784087087313233591308113964164729585354812534833502459042089019107703968471025332671652935425395883203581995536273825285881463349161372230291553741529867848983995220882802040394834760033813749314517781924948274817485062415470468679521765800261898927389128086288318963213151438253534961363282003867700874582517128642460690689746606709064044729204907031980098297273919694262537554777286338288741030191964521509631888329955485859908270575687974646751840492350064575420612179120562269669228266552592079147443176768402977833338168210606143399867843054697655157109760624442553383333332768822642720719116755580965944981353113845989181173291604819642687422033437325341184594541661864936193770287947299146674164674019369796852864016734440656363221535043760003531240788337751601504569791721267532701552551570639305678952429970191243135519005083735835818348106173915298436902245954565258999874286095774997175234825038597236901360724542688094693336069396592658869958808532083452664043441476678588547088037627984797718183356987991773738975735352889045825586209914079786643480506253501539271647394374391323890149010565805327535114039718140089429050906640873132705921016459010709840304018818432203206294630134129275282888560935826947867409105147272890032921745947427998064362768090230787722660601173216184136164766456854515193288668683036896651800859232105975535789901990508912656523726144970641869645559240204422542086433150454624566272366917517871694394822396769323881679931578415350987764155397100116773623493409758703626991402546122389251461648431047987481358644022989935940301260863276276971018066430877574491054530213461658483589153204260093314952242932325820178517262936498696175515960203351244963122698797046539594614073472793565919112063362958882554674248839819413073978166239517436892910812764964135279487530736257959170770227327357105731809825878081562503109536189394277576441156644987435278389792174443654601908849013586479299050433681254388410965889222161102143850440983312764286614684676781292701425375225728320717155309460903545219036314425630353857414743283786241591556049472664779077282530134061394558479429794597303591099387174750517463921074026904969861672521148927310384342473917220697303167662242792572996990277954687135464043676492725622333)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11683816842826925920105752699246114,229722176664692030702523939,2228553221272238479611954763301,2228553221272238479611954763304,2466248598445738116050577987114,4630248034129548843,3855518929074492974,101209511471,17525913461963341441844470649493042,3367337155091774904431989626419,5296762596449052908140438819713109760270355670035656480314,4125695326173926971,261150558553991390600926780,2466237713389445674113899206206,3242734684593886783,222468621638926662837900864,2466248598445702087253022086722,15659842680596105442085650321675850,18256308055159443653868521228506701,3724034349964639044084047812178,4017683700299798163,1911594632919551361721002006166,3260977809439725207,78433863750121253229365445259921331864,3733767407458171298334319974041,2912005017003767404584511465768229195189361303898459867599099337676526,165508845783009060923389862553092298511,309521760131561166825887505,1911591006289756746950906517266,2505891698054629703074910246679,16949922185389086792063238585050590917808756574,2476164204180790063686679861087,2278068411781136887206225057634,1355828523638107132124878572594401634293606,4610657745507829485746144518462246731017576941681878560570047659120495,2912005017807309998477339950156887950099703059104295479067594872625075,68085655643596482610759507611727739577676500863037019645198745014004282003912173407993691138620168169,225276647793334943827025193808920004140169661608735681668414316665319907956735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4172205783826699731342510202854345172289363003590079735491410359971780487791695339260758622629645644040303084521555307574142348559138367228139204145768026425906643773130227787002186878964803574457241237318221827501808707485470544156873910350829290939829000631009514242211135972955860673077060951989707871820496817370557785664478127745665917797523473827562118332592727110288476087954042038528806113807394236716287551139714452498010319658989482489343187035965115539740182776932980242026027564408053611829067433905719576093924330538455731346373587012747203600447159042028986450253470208336377132406006765065880244274993968719389368011841195157045948742106813299488647887469485610382531538127508883623131301162927437438243274632515040959375162215501861055752178337182117543216910649512590001201838896785895820804502647783350508958783001924325965254424609165111922422833243250359152879147614972067753739858023433988345752866568670978510975556775630216917000124264749417741423808363605985273291045328179330701946990645347907916059947139012246301966470814695347482589385832615233452416005375696532113213667187306912685669214509224804075024082156052029919860756350493004006227192607246223942947592784581016771972228117112244349887839937610517767673337409493056962247355490541942666727960866052607805640287034095676469861847861091225670690432054469701044738519976652337929680407822977878067217906022893048891021754465459582008186389468336113170846691636704333485870173041082109728950626139461611226516240584109195856283900673029210790439569880101088803744481553358220968423916528898570565469127828364362138399321552535293263207592744325656756596057184808368408269218179017830571776417599107142914414202849381982932020542639937348621711499837367289684426703668399595040048469909196224304942259230101539087425402567372484400017643452742305665577100027989287399477433003540100466342843317776070852975455397614406044532233687679176423755407508409708656640257848850090401976145972374305423097450146463512713186592306664240186804966775269460921024262866336307293044474082596243227235216294494799012867563221754233894322925578269896471049842602594621051072452214454813911434359080211427593095598366818326436160576605553427541957844481022104618198332234470886744705748665290889231551010295771414394449753505073412641252673406984525025438439000681621521131324676542208824082258097716254027714502814786155959983943251750275097296441065229425854134094002179056106934694879465552909350273602681485808179357994918128796223537826507381476210229287066041522750000041549307032487093458106950486404022454880966243267193228096615875839374607531616761194390517451049499475904691799175609567945947126868133240542272378750145039486786384132880944000527962152960095209933721221893770605321715542714593500717590616880008434988135875033335909617874778494398694172444328978939027469555835345465222067516234662672797977333667303883999311710541)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [355469362427217700754945220042967023505841695289994834564893415439,3763492480381354750471275681810,2535573240645719407059767662611,2535592586705766442870346651668,23123214745060572502395818968094741,305894982168248144163706902,229723652836803212342007872,2228553230421985696149980944453,111947454534,1355848462382493078051862744572649542555721,370281917653427024246023209885379830456020656011274633913085237546,2812828269813671312264406636843,76735526989318314931107187564606903554707871373626,1388477017370140831454962389445131918678345,76513319242,165504545258454903142846656840391891277,3441161375345219918,17444427290770282246794436575795542,205375867702510263550828125266090531164,4630261234711533922,3405119383649786211,3050432971794649077610860648804,355469362525306394836421868045430676683073691884466904434187999666,24738770933315786318447902281587237187987686886865081247785452494538447322,6106108829815025625485555012180801115323396261385652017627,68085388637068850777341631529733048421788066368593997641951596121144614620817745498337930272561568255]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16228447423663690986131612612247816419910791537588112298947065491196885032234115447954466491313246901873884129514255889675137876864257749896775784094745000988740372416001833013025898270789791812585772356430080260567621486462571210575736618611731700992440906845244200446839225777675569933756492311378498903214576361584847702743494326685837197777047560234933130931160343354904136328408430843195591392613103468883157891595025924100468144683516508523924161554861944778036341299756789731719991429159523869940408078573533035400476755546322865204010682266664766089746294500471521432394022140968065617696075410130287433363991299107890444004933401357559325024453580151975910096008912535625878186806831759839289909264608850720551636435721536668688483633100284430282203129708773874800984487720573047141358115503703093095405216328899888043782849921783139519979351538232907186036865322776156217119155202466283403515594489403186201838420902521485183884158853677700079767341607473550845654712149300581194947985868495642254815922041177811862928546644452006780262254750630048220903701977227312358385009175908068335586814652455764794865645166382386257893358301909332561049725371948805384531441755069433172706849947943674603156303098895451177574066875107292453613532230057076018509309115275634990555785424044771538033033802121830148860030748817380092310546691444080042594656929028466117228247349629852775436821808672350273400010487957266044039817865183791612387865472777500761267511702363428387839371487434191813873274979718879879749871212659326887972376007934254429913472054714384478945512565417047973834573704221204408012716691037095621681309100691334971838711278051650909161642433519343730068945325605470728298118560725707957556318218255104290984417773818683927759838297485027666136834946571910268857411763891516016710362434728903722967112878533081243047744038437266025192467686214510090917884393470911046908754759934682004714355942072018349985245045762670433330820692925162883880236441278233143909040578193343723996280913404148714520062791126915934273129881550971336364402986222111097516131032775646665284666669825590632475564809317860898914801122300935988478379343878652066410356243215480302585149641674276793772233334611981726896193210615594603684955773487334060364997543566555384778431366776039495473769235896690821394503944647989669236486005265060835288231169910859754806159433157171707070411928901943746370873870700241002073870735203374421181515474422655835990236982407975014590421198545998347108448344865785175988004992487033657896288592569350514739505418656478208451680330889929954178291820152985138548951431247039099835818823664503249493849224294896580853295278053370941241647834044328043012861618840435503428649520251946942524224111934324425957421129484683388479339818984668464315997663338999135380825215619416048934760596423625971244805214112410979239067295237945092893626190674283479112)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [143566035424695151070980742482193717830,2505823989944013423082502363733,2198814856068718034052647426647,15659604969511309263837104999995993,4928972646105916370276074297653494117227748408375040449319,12668217218896464473995370571171145005161388844,1911569244591769803108526267208,5517633535277922159051535612160533605960467782025997491072,33208048899174875044740,2756535063923334021,4486062470865820550,551988664081288,43593123530927368913029439927505528780213687522916037181184947,45200184201781544636909964891069929197793105929520319333309416,2601888291215581880356342367082742849494825737789525018389083601640447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 215263006396377760915406601468411352511690677716201945154439229695904146337315840830453445108514645807932962252061287525186270008161058883430483015801664238844438162727294134923935843921716569863196906174865216556922628089254654519840285209263180710358077949215669394482631401319658721393254347948472344307559032362699374696202607320407095543326533664338258934314277170692451546704017671860259317218550096070107075862998153363404768132880596278324930765719596568570252141694617619985898666542492440692450975302022159080498707227080123996651217852144868334832379665820741759932935802058847621134646796805371908995836572971057698893784714065965361960265031715429541636244307209598980483294576415571389192858043950245959110576141560199438590036720598885121724852414037897845811405019558097799692083036318091282846247271451917987495787868391464389073402336149957662180561663428634278214707008888594880247597390663497970685239389912889747555515945208789846479435782778287624939328478782536659913938330861410698836869994781831601063721699383857207399147817967885098015383644939942786023813166954944935508577804196213969445371392567867819279899840708006359036965562185049080414550682620366106053248587584668197086354292409525368291695140421636674398099303811475577129025203624207974446685776580342600003051354041786158633362290343666534657852804445574395196110056018387909261464097183185208681136859059366371647449676864109415269299425655772647936990241694608454198268411498271453809234183919932424757245643628338925433390613091932577744497096445858501496523941572749016803512015882710312912508164470025151180430450684914891711788043743021069176139349677474846210452855109337334011406104951238879409915209682789874428638462507680068757264496768406697251051211687773519028847174852365812480232427838303225687781884161607633744034703010025947865144122750254622603009249576592417125774414246282024778077216507181645411619091329809888719074832223450365072082084156162164592412566546044764867423083902117380988656264960328471457499502045287582616977805599924675351221114145321901877703628084089353383818325528555455593344728918006322373195975407800558825616144091875277057329111228748376780013209588880277552979826703822539747181079920461715460812777424576918110723499914827864105399294908967742590286636570837391018506967372315300325797807725141561869972604788714079474473225916416746931577093058160581476461896090827588051902744850476857221846046675473741797823830698728057986489728681025903346029119572170210101481216122992688866916544385830751040017331136080479892878393164447024310338217255299412354328726856564662274619110068130720951749530835023594678115198994077110450632485551544688076173626745861100428919420745724333471605258193315660156248125251664639758946666712023561232471321)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3387186512698874105117072891146,305886717450398385488665868,3405132584231771480,5174235707965496391004904198957074672798309872,281805747016070815818368521879325122035,2505862676308110854167966260725,1911601888983568734815933767160,702714814956375612082290239003862072870618123836062250364993936895]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3076137833142712033335217689382326618556772585356732190902087525934759761395880236057055770999513133262784474851273657214778506955268631680896882412231398240632909660872529988882052371412599448954971105782611500159027426979462151394912194919864541921331871907642927592470298146317814761680621184060850123254230638395510845852222405043556976401273307811956414285164981422709529951304943727633569282930244245770764047326398226287592912789792434604224199984747341999894752988718280898461071245488687892319129444229587389820627562578355048994097551333371839490583942424288428980933737556127210282906013676439107907760129537716217433710219143473952926287350060434587520647813440886793317774880475930834030402245397176148068822337325831199139955470601617220136775305491182125782024940102868003731339140329758875890352694954868205383451896389267190561612952842810393682961377061542022447264157528731796195770729894651025208629040107073864516251648410272700516267177827284303951975994531594337552368403731175954839773542049375299015115100031303763970438878418252794832151396466913903450152277352478007492000522558592243613267259344197018294040501168863311905972125360551025216837842096244478295083975277188554776740680459780125269303444376374619881615580409319238168838378571709189591419056687851962885221738216807680370630334077384706987051677311666068215024608012018926531207180106532229879812290892500689885217155742418624983881031849902143240558834533326553353013458794480777904753497165553840094204482743008513709696234068914282903506711054687596427089561309607264357493404311763431693335260814646596345222909653037622359775103472408305721924965990887187817121061580083434290491462310895426950074890108160953212449792896537301953124530971681519747257028151969371560693459580353701512585496013825326359913156200956889668467054344562797085582816609495621042052687909248046827803907101867711613591395239192309463798471125721350274651344681906126534767160854657110653523955336274028740476551182542293379386791389771435128536912536893003161581856625679093974410942915327732746831894844428556909710443842063127925633994909158686781987581477879966660961797758609201247980579188293129332397633062901233263325877213303192352992821416222496609269852779579033626387489308727226541278227311306067817468518147601397558542248834249095725562624975869995507102744515140856430967441843654006262298683657456908783185775885201687480104154750363083912012652868972895347203558133258176575920737554389478548584876007326367646743888614825756071585447193127302509309357563145010817733183763645372987915630742816164122175542229262182555778584828368614309358162535014886730628028954949692391084570049613016409508220880457116654202093804604714423855227390527331123782728361541374996398884267035157319649772203186)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3525928884092087371734522666557,4630248025539616460,309522350157060982103776978,2466237714718043650172706365140,35274390528624593084247,111411502936,3773395996563116707419159273305,696981374102783342633197795423546388782938,3405119387944755039,3367343204000643734258934488929,3367337155829680722565669724002,2466237714718043645774659854179,1563828310189394914056948899212891292173744369987681397452883015933796,301058541290275644221693798,3525793482629348993020049104743,461828554846755164491030376,305894982708768070848749417,253902021222753659859345258,253902021312825652406755179,3763492480381300654490599137132,464033369759597,227301668694507496554766194,301058098532389076026007412,2069121502376488532259658396724028643090293,5296762594986168297883645222526271280622713875917244112761,408128521294849197766541694744282773091844292138638448513953996788,3763492480381300654490330505205,261151591625707115132002294,15659604967093457588403105756782585,1017751749803590946332323880509572690822124832228515839]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 23239168496509940227663570389629143349645236728224334909458678212069075594959828237816861842203204853415893151236882743516712362092587986628486603930999066396980217639528685705561626917024643813970556630704750685746074452458029818674138030236078643988756894333313545359609599416953630706164309668335187204195956222228770512942783951945142642371583574349126132029727700241497540041425034858265374013784797203457835120509891711523477063904576700533333194347778122573777523054472900733783487753976095663068767676212674779619018563168088238772872288587268642557212507172264167258593154837504871296334913559056176489578579851365130786746409375835293855593055531873968359992805936297014237872400071738281159700736508683230825720825084116429343576866813187044824946048482923284753101631369305625659851783170204496713474436047984870747248113121314426843711564998611113273031772800352571950237009683395333625119033195468511874625420219416888540156183016043003056710748464423197556637140634984398414237515255443614594637524482723652735783499347487349909821584069573950057076341513245596075056037815017632629668822306380666806639486376120712595489200695034927988108396570559202814682016313630178130840609671223050048111223977797118832507225102073520172693753377077788117023655207344307550670735585488562068584596066532809818921147607649811882938484181319036033934898992852526722411434744911377515856749148446438456027617045970090203192235118793292127826560492490858800045677089424221307532812052654365353073163182072737776326046527806430505501106738443034782994311401185041487578226163024694513851941197384269189107143092885450740792917065488660586383119175085854885764989789467984871015555333815278783174157433680553655539102429396523833147262103395384237346806814657184964575849127627486210633421478205888366736661731537471571376443914196714421671380818372842541818077055543680373264619268071533684877104748936602969361862412594767538423272855571143519060621581988885094040597794370069206776058100451573403956422432004572480155355266669992455794835510347511832283727089085484734022228647225201168244061845287077173723595886658785639448407517697987315962985608792508526860984651516640147257284677386364984064390207939482487637620138590586286360069018895932640844841796687176771153368170203207969224236043085768401876422048898963440512524584329387224836069602025456444066628453365410183396948167715477411149822774688248659880900883528920296441048419074205091373230509305564581059295881400244792179268761744269798781378837043129751705317649589096741115626117816277726706237478927797561707458153991174200560962496776652006924527298380006534558168074593286764104505291305261089592153540082891591574151772291079116590389942146088713884225328944440067935932033673076336694906117568699464230246210398938645090085322176405915282933464446800205690510519716715486370619596156)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [114093629459,253902021276796855387791387,1225160094983875471135156084039174276522066,3367337155829698736959615803506,1851340786573205404646491160347910930571379,2228553227175755047148752347340,4540037459091300697,631625224633317973171051116414000811090267,6081588883619761650443043049066455633768402432827538448735,27499159271362590199395163996011025602774585992650174027395978713515598193,50021930184643584408707873835277821003889806907685313492427130,4630248007016653195,50021930184643580973892197012392030452048965651230309254308251,43391079190099312109293913916881976002474149560891137167892974,69180115490005371887500793903176304355944469898600716854691649598725969846948427688823096636768166399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 114271376700609459731278730847174312298428133166909527426313628908067318365290414313396688828741728939065702042835577262744903759029438467610035214410273863191560731208134912318014136428800385216414722563788658106039867478488306640322432189084804174554204994858503761465150901514295594178091465357035958390549888327707885463308405536654173835425189277634051748163801506262091154602766798082539784420627197454216715788594516027347450240113377965592510692544195729770066707688351390975285151320181139814431980171116617621006107613989314791881002088879108654005137975248324341896192491272659553527054242331381645172140365664258058665001700060218009859883207850894851411514280399884649150873526497633662584482158046880420625771612077823835847491449363340373925531518491937677678123476067926111057425061418087501924427113800871776861790609332934407232118469596265412377366287197312357702074071802883275759149438265051172194722190537410593776513684960185702150442814027968958414788953973565435743031601589044861212755586214264919071299524650349302587875783149864551866671133789202731940903484650912198296129517083029490994936655000867850743655969106915316399027396578728268118101109069540923628224978133333844133182247813537059133764399094754367239455199733288118479007477018492295006366900714873911025063288161474526744082007721294199003907213051895643147054398449088143491788978076929390797211007205667905889687182303802662023560311141342901623256400307620772401867962941190170487180304670143636357413275570088529339542562525485668069835432665550078465345961270536878307959019866078023620751401563049753363166448565697100596689205986156590124982063264673444371699138377886878207894386371208737065015771115136672876237788559763415400548574457448160721403517768313986245568358231375622932582754730409472982464592552180914588443638922144454323109372478296787183336470287532629640713205452168921794639337520188807776830902318753469037950261124104490593738434863194932056688349536976855395725839760989459779400022831487812554673829987333301093061688608486226188633908799974220251969175119912335236069809348115468368848183539670901827132671592832273622060090643758134743316988024003110749367737709146040264486711285333066914233128835387481024281023360595264417854066481540614217296528855923212294384932218778174436850570145600848723872693999599410726181375924176705712541019662551530887334234908241118362620156919389078736524434224880288894457545087060813723377706661147043481528787842551261975812035158801550966520480379243311270145534919358203277749019681584584742482085534264935039776925815293596168800385172699715492219438869187517650223308175862084585556113332534192617682607522504888845707368853086052989722354738736745222913596110207418546028764182822901873965990950953322256286981634427317431309799815388732)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5296762596447669935214548140729956113338996895573176656406,3377240671420984715371491238543,4485992089236021904,301058098586432271553438354,165506411458017094789034281427580101362,29517763210385475904370,5296762584388898644919343398539395643546914812291077809025,36749247195020614607748,301050276302176912354681734,5296762584388898628583795376363873642460084590605129393081,11106947252349146091672405387051568729456321485,43392256278387052928027083000229669330959372584875305518408703]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1422361170736353740425563181140888656750216876526695724786778296469072099796193304434715938333682876179471682247133424816483458960100519718757052365886794580285800006497902296792222141015373363326981802291891822671652148684955253505516037307272491454622782405778821469166305262092287072546939509377962367474699847114550177863043959984424205550001360787237518143351399685821136971696542834550875564430449461666543541250652490398651368006709085164053825891514563938513077759462673336294172324353694332220427856594233708583247739935123395251725934157643284284492986634037564744210477014925850222797425187413363255897889445787116257965293445535816339029089479940835954325364909871376090156790682824278947519515786966749907677635136974418510539706823148704924194586638291860620505817886278939981804213551429587837701536129794988246710216945062284692397182438991528630257815686261701258193681597195643867808104636717953513555485992678852534570067132103447211427320409146214582515772753819742748786711832632644947741956999491610384944135651032659216840541541945447836240998881660188304409201972849680392214376080664650922692373569344221303510553937007503429600333674341718270403359832909272542038971217340731916897263294220505705658460067217243077741488507704843344060872313487257001147019633911749939382733644085543650355027934358005519157343497948409218367922127911274296535232866874328142000285408303247255430977602491050506423818064909011737554401904951507413875512984327052194260969450922562618412374496040265817447002227707367960613234238580264155271454922260731572577939670326251348968601835372783540369418190203361892280335509594081913562031636247855924325549272870701133068101127077800352776166312299087567004166071410746874413229745444103959368388062597609948787131019724788492821569853402670554877002653170758521212424825551172560236546359675496598572361919943895503529110447760087717797294367418903401554161900805431580246810118914825869598697748052764988090317344530814535816356370877061940881869433313459121790092464513708278681386738040172369341132087737018487852060420860253195969792894855685409245477558920462180375088509351985421853621612409788902077227736351782823319603074966368808562760118459477626104295420410788859165491985874347446623123752726476264103070123967998563914388166441189961381963196860705621593049135536129234051634919331882171418864954654936198491178791462352410142914401760072423576840386715304182331959843773376915598067622140850125613843661966998615952711290225503044834172588639092973184965067661176852356064688579353487202517957806277530637861775449071869659410412979633194592167664417798088015166377377268096234092981679608552815518755996755912472053323078891884259564988548136869761525445133868853249488163725418435123088260870873246472858286715774541981499933180)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [646577463914660477122045334028793169245596003005015063,4120019211105230444888230470680,4630230441943573529,3981527350535791643,268414002115584923433706524,94768243741,102823142430,696981374102783336587683127520880899269664,1377619885859215059415203963987053088023590,295012731600610368238527528,305894244658814945802495018,20771455583313855962950521874850866,2416744296976547823874281350196,2416744296976998188235064910902,16949617261147654023172676473187294627121243203,241813648884704646470444101,2900654636356609095,105505989704,308313424697861878548538441,309522645521213707139392587,2535607095586705494855033201741,309521317409670403855230030,2069142770024421090913625362110526580728911,275160580959274943605189786606227825745,225985878875227516833148444811163477076,696981374102832885625458265680313627583573,85080734133502650473727616095751119959,226643759113131562415362009980934693982,3369037809536083039,20528235079903912113953252200719459,309518217924320462598317157,2828601454054286438,37783490024808610931816,2535607091159018465829089354860,4486128434318419054,3763492480381300687475947512944,30830530399284500837685474016797809,30830500685096632955806379701871731,4594096082678391924,10884026937243248534613395312752691284942169210,1137490388838973866107058302700786323071342179619054725,3783299521305122787643125900423,2387020436816935488611519833225,291385068013400438760285322,199393368086580535796344335724540634253,10304702164991478401066422056658064,308304272806542645945902226,1039985999877959671762599480688991164867734,2535609509748473419240485954712,3367337155829698741366789121177,37635573774458804380829,308304272806542645945902240,162184477164676966329528653120705012916,6253339162737869792708722122925412033779748978780770608347,4594096082678392028,251480184870609704674927837,37635663831053085713630,20771713134087215055784415351219425,4594166460012504290,302259497341747723753039075,2900667843649479919,37340551996411657495795,51428270743479997838819843187676236007865879743506146632541444,35274444571820121531654,170161143768255052534732516515558237489,170161873984538946456008863840242541875,20690563672912253272605957026686268,102822356286,15165884363526664913933218418854405305583412548,114096776545,5174360963117194696409208404110017364249683299,92450550317769116130641984527142827951039674197418,2738454670557750699,3729330174547207596,3459098780657952175,4269801720039974333,1916598574063458242582298936233043015181761,2535602258996902140193845061060,4558164054496519621,20771653705711036570010122649642441,23041728506159402222755218484405706,170161387157184811581522937942889997771,23041728497696921485452814261462476,1030864549952553147630054180479679622499555940400206692590040276328770712891108014520281998847]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 40182981349343960994635156647789392293656446904652418798843615343297348800326060517443288987089723934268072332567073398974578111211655521185060397977528332315561166373602283845891368200891346652337830605447977097971006120176461437216046023497594341286408085294807856265945061351985656157250319831449649999731188067381443574262821220900208486417496920167066221853466450940892834495726207145017462446771960119591870481343779656499573988690284332543189701144583749512774694056492126366255090459843650980177758727354789878681010798598939378921690534981460970254119211263446443757553442520722662427191965745883653414169916304742340229483167622241706920279622665423973646595372986843398476029630240282472662960499389954821429291654454978219105318642956296134684223909626863701450361568156915735532936137781372067830841852173616781838905151135061114111305669486554760226446255664517920205725309134607040547025859553007057260855227912850924270535585945851889234718896005583833347805937205182559721100378850150123001168565364263957548818765646514252840959409088726882518252992878557019263467502337854953392424480964118318343354548536196801158762337958326103820717598984997310437658893651341552867914865282650958738113191627704138485632559526599988475254661078307246590366920823881183878291315980488226246016727473234425508276708136583674427669873240043593838658029255786789528988955098516499317754845848110890552194380545424784888327217152059604594185461503282329899567595155488584875825532703775092844055543351665135079896041434333925455027517083172985745024020831728154841956546145834219192774061728657168202514544329825897139639311148680129237415777042145187006198868611481092334913890955331185081995747648523860863690864943862553399883676862447558807325307521909824101493566308348680845196844140055698581819849150189209489236662102489758896546032230989968023967442432483156898942216969265614330975205362807198637257986018152301242252705131278211718154321248539316781468777590478586531999440369655277594219708780897253046611836245549087031049861146851968632977353285735411208310078689376619209388397825136363328024931974938018408929230101618395109734752476262461002000035246941401862852153904214817633787901225749293344403251335212870020718798617577566739158215325338625517380269328415022552006740221597989057212470120363768164683993880542595412519953741617420897670177303887740529300979812638435790483017474058558862218773520948252539762247706344582748564879455467445280535835824120150939084564311278929408768704196508802403508337602608825058198428087248638699858283278059894332988630035326205437431528396385098927415538252682581271667286803851647840814651811748749846504113099832886914160522499443026672950621700729868400575674593741848608832606834021349278206480910870013097882755622480904967369435501534621755980284301903479209954074106823349047131542529008579230520684544256650676862406472585504957253595467260729347303842862822534634749357993794658583591139857392381132492849837134051321033382106470711636640101861469522765666839789875352248561716816278869712696300635815159959919146361743839047073859698130680425293578669877)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4209277832177764939280869238298,20771653708129330787032541903136323,27666325922917665504982516741219972,301058983327531287866418822,1393964741804221002479084519859043618006678,3050424506805154581182138689175,3152895787706754713,302259497341747719458072325,1377620552744614977594467077408466500462344,3603101826064492297,512428528084748,2436527157022794370221465085733,163513948826715592325604758328233830186,2535609513438380744113234323246,35274372424054317786927,35274372443847674570544,115707783027,82218789905788782762706350968488053650607574001528,11285467568080964962075900414740935732596713438,11285489356786677784007641040092790576164513764,18466410986466946747511967977772481083840538601,28558900526089675608296530587428842,233954513109726622583165178580992698347,4594223630059448301,4269832506096920558,766340221563206817309468222900529770442064324280854511,27747218134252147845105,3387150244924393752633693906931,265991427100954327112656885,308311653612226236653709302,646563943641716515466362764261489573960199386477799415,2079954478262363281442927650808,261155133526670056931207161,2139353838155034741221621409787,2535609513438380717723344644092,29856974738307892383735692444313597,3477168185889269758,2179007819424666690570567657471]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 272458052510755075363995306563501228001436017395603310230161752963916598702735163743531478266358725447580911750313507192648312845518968972412684598578615679560499137719763096885824150982594849783925057801140125248581236433442695546744586326325950984940427898306398026919576330272685792319880356498416376901707034887029557897842225696230397027664615142073022277283509644751144380220163794579985540587766611890489702082366795397439137018646635152102502019339775611706807275526783889359689973110200890885491499232808984249285608643460950128429359598362658496261127302029985971604416372774903190023119864855363881131626108986379480356637528026950988421176409047666605785457647974965163004913434745489523011232370888594102599881788323350050931101143990219643319561842465530735474513152439476724381457025414639284803182271977397612970495128304500296817957968130270116352665671141474979253169678124960090360226684130879869197774269516744242212779380009864579762125724242073985095790501950185662928771978489903211028713041403044000330312620792236868547829587587187462854462863123735801586815029885681483306818241116150490099631991358618341570757917659753341991053382178167095547659258086598525408048559338466928730294124854090645923463615851329155721449532344004966970946148717779661888973788652191224043978491001427110548124853033824464944027285091986279294878345635289082468509565645264582960912749312435899253049923894454805284869247879554042389291908385081348708935024413961209344502953090990948656479224033984756458617208185161652035314117772429097568568546117824787781411742024809789981741731471154658158129400296847932717855541589641277820808151832747755607464446025174574585195374924974462591453834213186464618918745054640699015385251159479276205778712171934264823918181135560717524096732392574763187827283946811968525271358597608464989727157996137223625859994628466115488495554984621443757851193578344780120761764918799313249944247521506056315001155879173446711528683160568858624176304491671475718301553517853012685769209598465381231366976179502669223902567314545050165977075202140660206108823363413631296878887373910058430213461030829652399602799982184034551995648103914619717895774430236280472860978142181975398168539229751220346999227077904123782815609139533628574923261912672498900017315261694316607540058619071205466887732036166287188218359110601719321856731334592468782330636566180357082317800197821089168880013508389971847021792277798342083312587324921019712301501697864843045629265896395405831561992816447168133238292709142751854273611490278416419107973369604348974814264919150813903258719546174931727743757675189494285484674967612049990221456792337168807848506443628339854366761403412773338290304803783083342975439466666541827519992834708673025182113933895406562956860102796357202892825352557724843203488908438755525211409777982178034639311737041039924271361847329042587600218295623131792141228999806557647152335566670892)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2864621454982064128,2535609509748563508813944891393,2535609513438380735317409572873,1328619227943772035129683944087328678750246,308313424697795897379825712,295012731618618159744034865,19797969284462345950088678071248946,24340010744287881665600222415857769,1388520222635203666710819136786669698164860,2535607095586705459666366146686,20771713134086034446171294494173314,3377255186353266526451082471556,2535609513881156660471224084620,35274444560822589335975,631625224633337783838457141342288332073420,3179141250915274771736566311373,37635916048028336597456,249905248999749882156749770229071653329,1388520222635203666710819190838661319633362,3260969004756773331,295005056854177621121870299,11374757663827589121151579788569807973545290230,37635663806857926158840,37635807867068273142265,1393966071762353822565474493580440834943487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 32931289882348289682453506328243609318015085104677272390864688889058535284820859923137051940811998134432047111737068290204410916232267186876042497547576863215993796101688285224362892163303146852951116890756157957628797612265568100583126455180212014853766184549408864549447765448974464057969801359334165942218368173979211669511378339909782504331831865914268988655310048115621174837214717534228662534940639169213738179987712887293425882321419604752354834445820320382861417794034289058407087909093553011590193971541548412514074822906510303776854330660804230603141661595153838978418875435131573364922941254227330093259290608619804419175159701915404054094228985168164521584577226782885830749070909202173798481248329894995179249723771276716629306273827293362002833388564416769961407229707393307555679172836315393211981472787374233487188263602765064769944741528184818447159176364754608078024115893589024791819080385571338267621633316356701165774221616800896632615967637958685201262959915997589837429031831549363751638157313128435952786773362083152692196116546722502410135286577645100781907222856385216454302900449482834363035918870004831886903276105530468662214563565764196373943477321401192683264277041913206558900330073408371663404542970561506782111353578303171963488585620810410042475953511235341631533628675047996631132673837521808819440580804893909939845547802237052403317924631794323942291139382993395775989977560460172195502071665633353381161511038109474784432539320247249238160338637738594308627097506804934622367002059236234533568701642568951128505802824947114658518853111984771435046942469810284107567613322632993208769944727068730526921735873759933200542923483143190381378150197482537497895408555860819281810628788266799841252400530782316323783896122728885650967147607837304145072157026130482658104341261331151539363890982798939333052143767366105236003746547428329051115304237642359752842396287756075872885799942426103147293327468182546600118873968586209981498637161509713281251413627130487554146069714810677204001358376020143479331058382985322192798582882278911353189513991064065687699742004339212778493649862032454944596487637113130160685202847260732919284712090875544777753656290158784058977686390684381934055670340853050703180075224753781316064716343778898770155944404888264235461918916804052407645901891540017667536582007251084291905466840964992491359638592179707921999823743745461155499299898869540859501790026454332980523030383882597180159717527632294917100527456211028250289449957155738146500543710938035326127527965542895796856147361264466810294472154102358314209728199209008115979986523139528309580868013718806831684186110345182883649488444977915140375109021172634843804892083177712703047948467616049307501716899577185614755603252532171735203343278225346980229215995005594327186549205964072536723624331332925247478069722010189979693602341804581469746890790361115921406)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1393966071762452872272037522319671197084224,20771713134083672740419935598291522,1393966071762383533127007692584784856623686,169497097489648885096535539152354683501,36011359356102146697846,2228553225847157128276899801719,2228553225847193157073919126137,8544987143942413681136131544825972345046829760142707139351572014592055632532332973303733634607754,370281917236675045944190789607358473382248862379893996909956606617,30830530399283614835536776303389363,41525516543454031741221571468863558953422530574655747078279141074633894592,16772022499487229543104469770582475816322149057,2535592584787088904004961872578,20771713129248412454085742837115608,2525686645587860679074663115484,3693384937730353885,308311358410295443220343518,27585225991437814779633172836821727,27585225991437814761618774327339744,170161873994446093104884662605880503013,35569538438201992588007,37635880019229707381481,5709671415985387214280922161650049456648628970,3333000207026236140,295011697790203145453447919,3763492480381300689676313406192,4594197233455868657,20771713134087657903736380098128627,309522645683371894986713845,3763624253738522689202814823158,2416724947079145512409830959873,4120019209924458653791001520898,421300393807925632531269727517633318091472842972462889750388452099,2535609512847940792173610347270,3405132584229153548,37635699906023689300750,1393966071762264641311226637231107669404452,4594166460012505932,4090336455013078189851198171982,1239234649656232314649227126607506184886287383811468127,6277865079528772252573092461979456320835411511199123778516,10201056660955447155814770251587031072225768401285667236842,3451292822257828223277935088652849631083195519587568376356101622508531,14052484661929777907642355556025327960791848198001317654515584151009985911183579446000538945235967]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 220204331404271970021320736479452780547435584748182373945469258967411501076678562406791313078138844005114791943746987542786075889648828525558081433067668760664309432004085617740662275536056361460482569247067828691302885408197163533093765021848751018094919778559888536489731025621603559769546013336364067089427675225669755694348326594625784959632975668668232195224803682900112998276573897878471608492111911962781857628560510537530906174937107316015051697099858917674150376908525632635671925542733262266716151985234504959716220070976229132459567594723092315160332752594505129423555933598788653892034479494140229999431848899983943502407987788158967560803874997177576623270363758100629459157617521678613809905763765287002911849364826194063640747451509155683239866354744769920455785698491746300533234263925863750582386261450074272547772453031088120863870465955467762588196095732553193579812101408796425340707451150684860158956730686648930378089710074397622535627851851055964090682456325639617718049861981880777715038213871222607647636650513103257577439299977769449341997636116131406607830944008902903764350252370478530562266006612814041506724380773868330685324762640052184785288456452969518328068360077894969004141996684989693359714222490180530515021997301027516143542894646372095864156120428456610972583793091868004207448303904744166840212380353536242029297899550496583388229152242406907898483840016372109953002343960612054398912063265412146306018234899996623845219705061938641297331032395093877409324425259650139371433337951074544875913212156184761349887482576487662670862453637869247219893390024997666259054682022880918752222690308516757980876035016698424913407852816212289395788208473322493570991830707705357433323782211076401042514608892686569802499549131297782459656315836287726563206143976083852854709088364619461537229684028702106545651082945690105373710450710854726782310046934147507135355860127868544440704471830388483365446775189249735463244330556282339746219839342575580335049082762315523629041147571150286186268805840617420358488982032796690347045820899144139871195812641264068108711350592297619434632322145555884408150020401818808237699958000841492517964347252647404767808601880325155879396678700575959110645553148454996389233344435377314491340769882273375770039220996298564490419107732729367142534977163888762772918318750368348777404199523823969422739075829129310799230909712785792680189142650733514906587696702202234506345943745934639959205530597949514242803848953452713248317343402587293349162131936614257076967631692265630246011043840870123131975929822639889565745425402595109083434566881049051103271927071407270566980426496449941036294516987508938621847474438832356581920968224017171580125006000381540018377803621387070060667737056751058931670305589178385563439417052310176251123594449597600132929181398796231877415022360619498448680263729397747933443772028371035610355474398322329908150452)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28883300214535773545686455465159832,1137490388571315917745805659114979001291262270352567451,3367337157157936372267916504220,3525801946881099906468215401629,3644784443315543669867396902051,3763488852275532122107911187693,309521760077484973330574575,51428270671633305778498599282208239672192962538753086562938117,696981374021653712680776631060793294466311,5517630535910651772382718169798828264806402659116595948812,646581850069996413185494242271983615788714247497886989,401548312415724454345087260062239223844749944267595992130574658846,295012141214655439283825951,295012731618552189046369570,16949894967452760922329291900006122343737732390,252568654493521373645191966818897374507,26713858069393739001134,696981374021653712680776631060791145671984,28162414590201150358682656623058957854053603551346208409723903320753614176,2179001774795802811204803112340,28883389355891336869634971273407893,3437784876753069934907626052491906347065622874803085358878695352348146,16771336538755502952091869232433750848223096315,1072655101268941443005573813787960853540348,308309292032646025866489342,16950504684325989337036455984342259039077543423]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 326348934149305709670774642438938664071283014884782537797180355956063838313542030769317177464277578563814908291689493206278393478695388083475422302860737315665665404830801055939755292571368876928464103715828607791796293611420108041883489913315071237923568434723494809447797698084079437657507250823513853457869703881386383900019522889554438637911812354948427396805349400175339391294239863166299668643398190171951940224632281851943921647323352770075499541588777653557335976424487134590611822577091722121716931985602312770961014190319011264866537852286222877781523613389976649746662300343804436163229284790098879183429441986346580927177700805151099572995453191436211338348598454153101734348842832988688088045632831944582580258639464718984781513817490258855965668946951008955139503828498211239637868200062117408518253782542047338657684482251457690556950401143147547995688237072415611851553396524107170993696121226757389090602093338588466020189509294053717422465124915141839519800761298319293856412584685896085189545476537624382578547582681865932993764033044683520290815492143756530207172172076962222278232627922247919243519208868997934639490246511393990338651653803653376837365789104887974033224865225885666331197598932084363166404748981323739705725515742746432753318826452062258788408957588317563893535926515339527970457027981519101883631596359787091623222461969972204846400094480880747414890556747003424565512812884756852514947921192959057807929505635993598114608473531984462822869405586784344799670264069854516850894844912445164099392285225464619151377198802695978100543715246079006129007807080687424694674327682212860088587348751105024864009381149625645268498439983490731199136175837881157812919483063293027112157004924767272201680564052057290816258355488607536772318915163590347396967929560528642384947007216792123640585368882990246878457076566464961840626978074704838472242815748721149005951307425050274577290591328217350044488041245002181292787463951093848386187434071572778678239338169079661256482365654715825481317327189129922999105991410590944651657924120115505526384965599799409010668852698462381129303932285679581906235199060934732673141656398018725909072275873859677189105219200617080473549235011531553985758384129600337480956734393122418157352528574587324524218408255536020817339909172337061468821440855100568556608911943080356000001996261133201196463772704195061837153871169825884589028719873082242580212991517862103812371622972739074113388961172286982464433458897552581868523800290699238671368186376283145170924041563109466268071483824447594728578522554872942993794803055521953451371068605906896331793856140941523645977852019554617025683271267891827950134809568989309486556206026263617841600875068307731360322528597134219723613597986484440571256032537469415860229816898344195205700093508867367597494430823307601491672957)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3621195402294603285,327668424519215,2684411477176921649,261151591571659518334742066,29856974738309073029393002677153363,538787542871716,36602664210315654475494,265987294813891301225672427,2069037098021378679838680594260784024792872,696981374021653712680776576962610640596850,15254164748946138554231537517637499,51226986577313816472286380550274209462779742867489003518734209,304686203490216315744726931,34831632655246777528213,3405101791461584790,151273493030491694141312339676225566779430545272734,332092512808863,433248119992224,51226667803275539601135396131686829511454812048474840089407474,618783639005194391758692770544329404547402525945272054629517668351]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 115335359047645784445020242937094706908955092391152849436878676356764993084120618376971696767209347445784719226021742435127654789183966959209523945287790310768893580158941578745140422148807125034524790944153454223518883078432996003305879788020423558325655087493089225431753066192412298670384905245227945808489450361399040697178338311396650825180735378174700050682759549518262010211061542881951762912107871267197017301639432285000433591856440201377638342275115154002324398205574065277850685985103051884769381666074402040337689507434103586424426094863143345192817090208632511885201016284919851403221040980829791092813643346894573784013169057296163073315229922436690205496674460050079357265989424002346818031974325500785965474789995108668246421025921431209971024009788547197830375845316161658861881073414122807337848726790898173324645296541614636500682540626616769962667475246588860596106675662625719275907067410713659960823378709196406353762383371572082230202182532629463287162230159049258940900428499562514437920992414493664676516372913094902821889159877493073479801820126676973772173856414544514610044463889664575418800413289229888379784482450634750475594592694004804352198190574222732840883336307575029082338844040346846263307045505594452467938249467391978496097617185181715733055265716951703558393054553286842014170538358477215787204821603048457638326531313704383124464118372856268427719629899678412295048879214684435836996059765647720786351779854260908124514720073769205607974655693621377658214714860733403934143324868120426078120312727573292479039004943950294888447289330924363144318332444315316841356214556012881304946960006589044763159300330520896499141389215694192890422776685254658834615224889474556049640954895479396364742330994118861657518188819400797345464882425327195460748883795910875640760087272924467067271475641952147761197572740495528037513433693305808615559296881856813606991517590586435327214821993730172381444153653476615111041982458198184069054927348548987132744914575511039612366850824651726563006521366361491194110376708481960250275191256690193833668911251442329033313326168769044659045470289403433058642877746259462195562753027585885922672381943063642425997521531537309415037608642404213908049230091197877778144676802581550278164952157679813424033173176331874761129237648010210821097184152175653467405218321501631728362920435816943441335840962467003698157443088433867774435469920883950120059048733634740190819095477636086729282679115346757870505260183505009595059402191272123977719042262705934638756967952864219855395868227897022714499669218321802493214592150606601144182976039413273224674550976753542465512900758029414629876972957751584942179644082680465916314447737613690804173810484000456244318675062535291338203840534076403358259065770167426163307050303090256048708723024820203634751246414827695934800180)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37192869922289237241930,37192617700917553016908,272040188702045547884982349,6253255345616961155812327291036391482466737703715833294931,3723878398533872701730648797269,4594096082678394966,28162374138762015129743868285522480250110380995335504820023476412601249891,35569466310229545758820,19797870205722820133627166364708966,464029343232103,3909335605877944426,3909313611885719661,3909388382434504816,3909388385120890995,481642735677556,4017487970317316214,4017421996933460089,2720464469087760508,543190959206526,3909335605876371585,4017688096197521538,3549129003306856580,30108635455094245339270,30108635386924524417161,309521022117658833593446538,538793987551371,4197618765568028814,4197618765567111313,3332927621004275858,3333035391398326420,3909388382436077718,3909388378676408472,261158675986180504375537817,2436561007091605847881825431706,309521317409705596817256603,538793986896029,4269685152475918496,538792913154210,4269863279803904164,4269929250501570726,4269685155698978985,4197601170159841452,4197618762345885871,253900693057180352771141808,3404994012745969843,3404994012746494134,551988125053112,309521021829217316309446843,309521021829358071515525308,393660598137021,2792522055609626815,2792522055609692354,3404848873453007044,3404862071351161031,3404848875600490698,3404994012746756300,26861179837989486637264,340889142702289,2792563859868561618,3296967002833236180,2720464469087957206,2720363298985619673,297428516934245598341312730,3188794843964256476,1822441184408178196353467166943,3404994014356582626,4629973125887439077,3404994014357369064,4629964329794416875,4629973128034922733,2900529283439931632,2900529283439538419,2900529283439997174,2900458905568948473,2900458905568555259,1584749446703605406305039692031,2900458905031946498,3332927624225501444,3332804475701965061,3404862067592540423,3188689285478363401,3404862069740024076,3333066162691518734,2416674169685748197033971167505,3333066177724297491,3333066162690601237,3332927624226418968,26612115992504192394536138495111450,3441027209422123291,4629977526081433886,3404862071350636833,3404994014357565732,3404862071351423271,2900529274313126186,2900384138241257773,2900458905568817455,2900529274312995122,2900659049165959475,4017487970315481398,2792522048093434169,3441091004450419002,4017551756753842491,2720464454055375166,3296967015181267264,2792359320372523331,1862040760768021310176846819655,3441027207811510600,3440890868369666379,4629977527156748622,4629977527157010768,4629977526083006803,4629977526082482518,4629977527155175769,4629977527156224348,4629977523933950302,4629977523934998880,4017487967631126882,543192569819491,543192570933604,551988661924198,543220756853095,3441027209423040874,222465965343991384744145259,261155133346521670568653164,261155133526670053709984109,295005647204031185825706350,295005647204097173703242095,27747218096864454390128,295005056800169633320153457,37783111678449780797810,309521317409705588227322227,229723652944902799149248884,20771604159083880686265386021040503,309517479982482315373719928,309521907705524752689803641,309521907705524744099869050,309517775202462693835420027,309517775202445088764473724,309517775130387494726545789,37783219778036588032382,309521317301597208548684159,309521907741557939702280576,20771663611648759644268030440976770,309521907741557948292215171,309513052187373504032682372,309513052259448690256654725,309513052259448694551622022,309513052259431098070610311,309512757039468324679856520,3404994008987873675,4269898481625084300,3981597723841147277,3405062204747035022,3404994011135357328,3404994011135881618,27893711073366799954324,3404835679313473943,3404848875601015193,265987294922175630145368474,265991427100947726281355675,212794558642941571084333468,265991427100947728428839325,251482546378114711788466590,268409573888082164520530335,268409573888073368427508128,17525487604537522976166258582237602,34831632582670418063779,19797929663126354065530604550762917,30108635455098540700071,267204780931709796950389162,267204780931648221076173229,552017923551662,552013628584367,552013628649904,552013626421681,4630252431102325170,4522135253719855539,4522100060757832116,552017923617205,285334240503034159461446070,4269929250501964215,4269929250499735993,4269929247280345531,516831403192764,4305958048057799102,4233759698275676607,295012584026615990945001920,4269658764196852163,4630221644776747460,4269863279804297670,4269685155697144264,4269924872050848201,4269863276582678987,4269863279802069453,4269863276580843983,4269911669321380304,4269788524017234385,286545526587043738820194773,4269924866682532310,286549955228785302863786457,4269788517574783450,4269775323435250139,286549955228785302861951454,286549955228758911361659361,4269828108046447074,4305962459794518499,3188794838594630118,2540322667446677991,3188794843963339241,2179001769039697793960267756012,2468265085219910126,3765255598414246385,3765220414042157555,2900529274312733174,3765255604856697337,2139341748600321390945778545149,3693261764239569407]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 53921069568401270078462380527833044029316678920127898571243775492988668768031938307307702784931952429585711068582572466537213108858792941252338160926227789231253555135412452877307062102821491447114154878616738712424657677982563842116247704810380762454715721073003272159352172247130828221587015574293527185577546105442127536933070928240650085168644817578313650456889362373131425352683243933228385648425052936340710603403990515678636401121204273859433746049022876407507930353727096657738809719769653674330376569534773390844704780738793124061466492049880823460834244664255241231501799237400234829623842647438917720668237712643548380441630862669865026676397456918117706913204318954021444311128165664741927652386889239714599623411386257528309085320898128278783412863360297328041901694607964988054080279556660682020818144604136040265269933672030357601855438436269609358129411892295645224594385635716304375090435514930120333482988673356935198662252962266875906807621883080110517891722903140123296134795931135168662616584106867460766832469208471906099064820838704914578140235553687536384754308771602699094368317064496426638071166616430937042826282232246603596762044978328834460211489251443394751084846190670146432291163475553528535173193174267972463597483044253491921550976537157451406148069272934453559669938692115801236207281689919249783786669149636560177324518694121722675359476503033896662624101663133695567562354673642566877995039503474385193230130462053669143730057038824519394119793036350697904097346409340269668751907448783581590765676466743363197359973873643149263665401818247643922346564717580060070889046882428453445176433080082423918443886474757256767577377150926674456308356386745096396868050746491205119878966463737612538136223264175375127946503639760161748794003222630235781973954499110660048453257602802611677846720615905654217241087597869714137349420308246299929422081630705062158416900843342177811151165694259724489373849816749618390754067242766781747349200976759397060695224371021479524541528305183782747344791317581163566764689279009635915492139103156118334558221974475241488086668891157199795590268689832448360653181769074501798427486854940355425244595348953398135699428059841077079931520378607418809719890689491954413669520075506471201583349839637846776166356319113037268248468457792235012553359638502176329694610268134178830688237011733093866162341015655721950267046794822067791261573430111661713594837607084563322089104017252245849854976356664543923832569115290598028452806233476222995647505373399385244955761464490824780127596993370336726778531859337105434366641024880683619463382033336610745369825984288208312794126641761371864138727218066430405972010932354132172526372323343487760077754618456048213659459145757651304159903894496540396003542637423681105737325355651217501792143909685096448884835600309552104472989965607289103560631519871710509349838495899543442474605342881273789701620426978139219377306195193503454333120458867158863482211817745878590356926396987046197567240258914970385817953520291526924331955251423150709891994924230949737603723984736582137476498973315196311984046424992809852663365219529506874323844501851636372034825251431357003722067243184743737643967309424870221713858294448455110354035091780060235734420583608595907271372387715545378651372005228315337512305899817990514665550883236089667233462647113183249886658700345619481736295974682803903106745240665985647113159791755255769350304924694978807408212379198548792138381034921875802274431300321872424571787190727544188356787072367739805779261436674256834591103875359111499755694568819283751422402183802044088686893688409426284)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2900384138240995842,2900458905031684613,24794892297952102756871,24794892297939217592841,24794892297952102494731,24795396701117885100557,24795396701105000198671,24795396632935279276562,223678138114639618760290837,214005550966207424289485336,280502669871779273676960281,309520136601859309996356122,251482546053851139497538075,251482546378114710714724892,280502669871783671723471389,2540322671742038558,3693261792425685535,3693261792426209824,3693261768534929954,30107626648762680128036,30107626648766975488550,3981522957050458663,2540126954376933930,30107626648766975095340,135596509685301224903184765609305322032,280502669871783687829598769,280501489100014571170837042,268413411711666180753928755,297427631382417280946876980,297428516934219210062246453,297428516826132819005354550,481642737185335,3981663689977639481,3981663682459218491,3981663689975411261,3945494130235159103,3945494157615641153,3945494157615575619,4017692487531311685,4017692479480083015,4017692479478248009,4017692487533146699,268409573888082166668014156,268409573779986977370616397,302259497161586142177210958,285334240503047360043430479,285332469507516692287599184,227304030166014491901702737,281713661005971689616749140,281713661005989285024019031,4143749286165000793,4143764709392560730,4215875087505732187,34386910944130993795679,4143764709393019488,214005550966207418919858787,33945342142012089971301,3134881389465743975,230931693140550127529603690,288967807336567059718845035,4215751927169659500,3711403721937433198,269622632606972250365342321,309520136673969689182351986,309520136673916904034284147,302267762383909433500447348,3711348761386594933,2576369085911151222,4017551754606359159,3441091002302935672,3152834207538492026,3729294959841915515,3441082206209913468,4017542958513336957,86238320838236439354591455693865199818165680747137,23761586234516103377538,228505427822304281140048519,228496573277049315358847628,228505427714204695943623313,32173914188804359369365,19797870205722967851824703669187223,262354761052225875018035868,262351219097215336421569185,3981632903649833635,4629973128036496038,3981454775249941159,538793985323688,262354761052225875019608749,32174922995128408388272,262354761052221473750299317,262354760872077488655479482,180149575989614603318112959,538792911581889,4630239227298984642,4413934498418930371,327661982069445,393665163965126,340888605831879,464033908142792,267204779508510738827096780,3981659301863240397,3981641709677195982,4630186459329999567,3981632903652061905,3981632896133640915,4017696910007612116,4630190858450252501,3909584125302158038,3909562118963475159,3909557720916964056,3909388385120432859,464035518755548,3981659314748142301,4629946733313405664,4629973121592472290,4629977519638983397,4629964329795465960,4629964325499450091,4629973125888488174,4629973128035971823,3909335602118275825,3909388385118860020,3765255604858532599,3765464512067810041,3765460114021298939,4017688098882204412,3765460118317052670,3765460114019463936,26861684241140236858115,4197726519855428357,4197862859297272583,4269924863460913928,4630212847609852681,4197862857149395723,4197862859296879373,4197862853927252751,4197726517707551505,4197726519855035155,4197726514485408533,4197832090420261654,4197832094176785175,4197792495115186968,4197814485347742489,4197862857148478235,4197862859295961885,4197726517706634015,4197726519854117665,4630212839019918114,4269924880103912227,4269924875272467236,4305962474826904357,4305953663701496614,4450068862515032871,543207871755048,543207871951657,4450046872281363242,543220755542827,543207870640940,4630243625345495853,543220756656942,310712679785004512639497011,310712679784986916157436728,3909531332636324665,4630177654647829306,3441165780369027899,3333035391397409597,3333066177723904831,3333035376365024065,3333035391398720323,3333035376365941573,3405128181887939398,4630190850398171975,265991427100934532141822792,265991426992848141084930889,285334240503047353600979786,2476107382894164710101504373582,2900529273776124751,2900529283439801168,2900379739120743251,2900529272702120790,2900384137167254361,2900458903957943132,4017564951967118173,4017564950893376350,3044734649991181151,3296966987800654689,2468265085220172642,2468130931916419941,3333066177722987367,3909456565845635944,3693384928871068522,3693384937729438571,393660597941100,3224940212033041261,402469310051182,3333057393710478191,402469307429744,402469307626353,309520136673969680592417650,287759176700890805498819443,309519841453954130643530612,508035310170997,3765460118316266359,302267467199971058545210232,37783183744840985621369,3188911412866331514,2972668238117614459,3080825021809439612,3044796222642991997,3044796200899720062,2972668251002778496,3044796222643254145,3044796222644827010,3044796213784884100,2972595670350181254,2337513710559445538330243380104,288967806904151114130174858,4215751927169201035,288967807336567059718386572,252695900208876776013214607,3044734633616618385,3188920201175380883,3044734620731454357,3188920201174725527,3188920188288906137,3188920188289823643,3765464516362777501,3765442532841108382,3765464516363563936,3765464512065975202,3765398552374162339,3765464516360942501,4017688111767106470,4305962468384453543,4630190855229027240,3765398553447904169,4017666091199181739,4017666091201016749,4017688109082424238,4017630921591042991,4017666099254080433,4017666099254408115,4017666088514827189,4017666099252245431,4017630924275397560,4017630922664784825,3188858635233539002,144901349133823219849134191889670353854,3188933395314914240,3188933395314258882,4630120477893866435,3441156982128522180,3188933382428439494,3188924613448315847,3188933382429357001,3441165778221544394,3405110591312245707,3441152570391606221,3441152570391802831,3441152553748607953,3441152570390688723,3441152553747690453,3729418120178447319,4161781306925265880,4161763684406014938,4161781306925724635,35274102256442300445660,3441134978205758430,3441134978204644320,3441134961561646050,4305931677227496419,3441134961562563557,3441134959951033319,4233768524702364648,4305949251964777450,4305949273708508139,4305958076243981292,4305826106662466541,3729365358919300078,3729365358919758831,4305896488559981552,4305896475406644210,4305949273708049395,12982267467400806311717228552008693,2079920626715704056644019041271,2436561007091750084027724608507,33945288105411482235901,297427630913880183925650431]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12859154490044933652668100763196575098092962391914424640110224816699339193267508460452726315974195983006321289740224437198256729596413417779503945107724263366012704727380911589544404520750316179348248039503171907106130617172035956115366509236936757952576298777311401098942969733304978494135511432839372750966818551539571906350275204157480156024268013516785957723510987668918673132507752170144668147541509930604378143771145779064740579671283068918974446924153756795567655792799912940758071308486797314642029253025821657438902553923440425634505602087000583062541761057276837444840093940577760664925140215819912479887501314706111970888486122225828336036988996201582642781294007784474968621511134687352597825173930438836393920649944904912180807391874726276369446166015395785121267916934533277914420730867407726655107848637045311389815725104614783778562501548375439164479872942677313236003780316578797098158505497947315940404264779818264851926519912161455316361193077171143339853471610586770290988711446225760817268444409379762284739944285124874096358815214632608592440787098356466013659067082861800119081354609912496879078410398835516946384411608963605577260845513799344189838810593816988082184535289232891543389131673104460387198530450030982887348791336996892400195403056730990709384822586707178226047185250196072858098375377237412073470828503021735861988212467218242636003135166513234975439993350820665684601653114823654584789671987697885928788069287032965722439608059867032539603454620332076875811476044699066489684103196604952578511269315121454688175450186255810377386258607750359863595918463800421435382207571403317988424053355485845278044117343449849939493618310413625913020743883691786521558140933614177244101623117056230755159697283301702556165019773570085779823794831205506363133645954173987150739006223923106774788931815545566465350028007721341310127477468856543681096396088962753771370246363882395198732489749449316831836139244004663499368393211441100315155619136278148509051882199221718519197956076593226421242370757242373494427321612996938416639296683261122798759496505805264873136386231646871721670116917013898836615433068229423896389571573480871183457245507963842600401633850478674956087668007294880456590841580658319598852032558617437818932548194855345947755601670044661713504710942936077162984091670187044480794715220853223721287550333130756975951211404475134275173532863606949448208160271737245939513342514560404164326715951934271483383646173944286366472355916058034385413834917170184432704030422998138907651772480520763716929328388646735008398227288875172258091978909095117897286492843905319800620970888095676609475331560643844972538594513499976139516783932743909473102894925755002283348956914183647077252705607988037092221712781644451390746819151672211372756437141091991839286422591118574260827312826087086128857167521465244540851528808235204242572504066470665910083727543872214647353279216918136835748176446852736611444804755840723929375846189633626753116718475750759711819157824772589148783850279827253703676140068528291411413519772850317893747080012876374954442922668917485570644845482192195625945177290892472713281064375357010018816541386609723596363809621231799903324805460923351592052171073236254567013971873806493170580186258659137361322691013284557875706263103523029890449551169611557082375235313499980066128331299286270278688433735562573862961896724477349497303096236599660659936992853394829995425524962021130875861569694407279245309902626136011912129699175822517312233401435504434455288167114962575826912781988636207533412883772819820421339995868248138808821020434569417343538821044532433741172915649673940563577391019695013055636608536454145649624255484044908692576035590880012760722585769290839978719240903399684643493091456295570133845771650224136493354061514019968871324225081511634808594338516352781024466005895644102565146783685420882215300866640242750497294608185943376649120398731386622)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [288960574339203587943445507,261158970269240612908381190,1862017788374426322114429465609,1916636463795692325614072309806430837289994,309521021829217317921043469,2139411874859382312565744088079,2535586537648440792181857596434,261155132968157723046753299,279293744088092273029690389,34388009956585591944215,19797097653767791632988659221410841,20284826289905448847676945359844379,222468621639056402794034206,234629592840914357150179980880563909663,227299897410698060177749027,227304324917506126621848614,15416216021622506637667300021318702,253896560878381844193489969,253896560878381844193555508,295012731402221048802194487,261153657138559822728279099,309521022027578026697700413,295011993460532464421450815,297429992673582371053253698,178940503226575527728788550,215210638998255837792580682,222468621639056406016046157,2139341748600753815682359768145,261155132806010540784628821,2139339328978659500904604513369,214000090081355298722165852,261148049256180663871878240,27303343091059478246498,280502668286327467560154214,5296750613595745459141521788718012671648966934653141431552,2139339328387931393361793922309,24352170440183073256711,17526062023222714032383129681835273,295012731600467404611925259,2139414284445511014554293712143,16949764288381195541269676174256161663643825428,227305210361248067991778583,14929438187508089520926071361910042,2535596211121753634608466638109,1393962747637560196879402538445858148463904,143566847107387923250308159443743421731,19960307770096206695849335431410981,1290497625118956961191865082604558878389543,267204928253599367701542186,230923428044288049797870891,28041321078955369510191,287757109908769475543446834,20771623968550035493797628031808820,2535598631334360073257549313334,2535603468218824695829374121271,20771663611648611601989458031818041,261146573588835516111664446,20771623995127216659456479262946628,170161468177813165923924059079623652680,288967954964510066754925897,1393954106114065040293544507804626042172749,170161143768267149908631502665356948817,2367204931050850553443844568402,35273904049691459269971,295005056259511152869815636,3441027209422124374,18466410983133816316427000628489457990424474968,2139382852079269301783479727452,309517774391616823043765599,2079954477524385385892320916834,766339125169244630901430603210063214820784003384751460,20771663609228546569633141534504294,34536322565486465267048,34536232504485276038506,11419342826653051267887532238575831983011673459,297429992673586770173769078,5811872652083314830375316955307591615684461343391460504965,34977260795473318557063,10571756544974495465731690970282043208146498952,10571228424747192403343619699141473499823617418,2178967919116730649118830900622,4522067079435597199,34684058707055683253651,2535552680641041085551486449047,2139382852079341359376980784538,4017487970315482524,265991427100947724402308509,106348949735820329192693754849093498276,2436527156282906741717714351529,2792522048093435307,1916577303738099044098046678018667691586988,2535567196014765604528758207920,1393962748205616195613820747478534190675380,4449939106989618613,298632867258570470497596856,20771623995146403237001125813040571,20771663582629964478425108410545597,309521021757291681923478974,2535603467923100116571523134913,2535603467923172352289665988035,2198842661361722366229431203271,20771604179638571621174652308567498,163513948826649093879038051512514000333,2436527155841175675877981107664,2535523666421370264075031688660,295012729672812405223929307,37044827386399963755998,284125609867331494414267873,309521907543375366842168802,309517479982480116350465507,4269801719767414244,35273453658931121894886,309516888839801699788666345,51427314098056883668890611164922312053658191376927641743570412,16949894967448704271987055250708890649181697518,24351954225629182440943,2069015164136825738992925721650736446191088,15253837913429559394656975781246450,34683860315545277478389,32617572777710674949624,261155133094205713235588603,5296681769194851547824210005108772947695575878271013926398,3477198959595697663]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 697168854600389996776417686580898171740548593152471320642994201152980039329550705864296618442605821361945660282407672164022430986863909574193465593028052704558093932122828437384184218201811609640552726205945155806858619591269647775693754763790394613423208912370377073538546983043640529635566560148190480135723441307987080780672362700269153049806464934326903352540400338227766910332913772831669007831487604408991775392800406765070569630975313944093289599711341864976283932676043441933208497553293609996261784757418209341938386338744475217024581123085073653840831888638113588923198902528450342085644484229605231273473729341516625648599890375800048937485073535933553112817396978795561297318224917661219155751056603031526394068709063192348255793540169481750609270471938395864006907313918844448061698018302010837183883849617402246914027022099695310358332455213222724879593578972972735887620375617783233669847043912707478489859509772848432010185580932240174507045858629946024690690054526203719737320477760183387069236653904733361529001662631142608278578584719971004401191894539132354842060420649293764917919399768881741132940540185392104513731359993367490588391986405981350970326389919358610893259257568630890976185136905965544359373448434036287209844643467650133659968350503808604932367085701011060126856005817195200636710243412942519382516952865181182616111040952943518130871425231845216828730246420643866455004413436596401090885254538087663828072466639447786926158952368408074126478929542184639460796900171801323065932921006441396850337520060037458726374151219863584770831787076089190036667114903520217923006763393882361063652678700566190113079014840635935676442914088684040692040259856333317502618196755448606254707339778166081027075890759625763664368925809059411528169161923369251719020065203874847522717222399953915252220620218690477915021649351757135420951886417511945991178247831362921094227513158289704385664689046114455821433372437636315096432874648287044705657211348376052005882127540092666427905187089176748717815341957512850797878914630328098861502730445786537695899069390014504167774791179100819561082633629185519540784216252695847995636613486758910952959668389279710302814896445301797014684670053850134281924705860428521546741702625733225001637625202697634563482888283669769566634675969737198704988267686000331109045941400134746342425192925586907127186367130041065284137751752226421134651413224254881290334619748811659612743846437522117842661398930162864515218876797238402296519862645734582453497505384335894906904455101545635673383973849416641244290522159077374877353135564058076948916434038482199362345367948043209577064278665343105287633451068990636513921893655969122815276532538288525351362613622902041060269312774733626409476890168909302844654053905696625273055712526854505065201724582148366620392140909436268448174014082623678299465823555741784910644440776072362147820773593047980964675491178682563109255734994482778941255992662403491567291304157561768141253568895597069172799475058508042959639570264812596687964989600450659882009415573424361477144428031096773017133145965593123909556097770782323274222163591865503348817650123611399528405573711410802805164016068169147517616565475981175748753199202985690977795415741950)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3441027209422124544,33945288105411483809282,332092513105411,233958488471912458624851263858265601543,29856974723800044570442618959869448,281706577618392367849551369,2535598631332954807236491752972,28558900509164714169729300489090573,35274372424055123097103,285332469507463889959433744,1938474340883302670392034583190332042950163,2297877871589615669211180840468,2079954476638653215677201790485,28558900509164714133691718383449622,3367337155829680722554127005207,2069153403604909313644324564816467725268504,93546721076488264604156801840809511795058824623656,2535530923371389792445954537001,5709671415985387184570361218836958254500558379,75730094260761244830822016936976119068847497915735387086272074,2535528505667036074293286876747,3783433712218764044866278078028,27747831922914379166236754385319503,288961460539537057539700304,1053684228345422776128101985551652803693418903017305694,8430378666418597201213182283692141446311851616,5709671415985387214280922161235669910001890922,28558900489821163078019504096720495,28558900489821163078004110933931632,227302996751809671010334322,309517479045548845933934196,2535530924107241687664913036918,1393962748367885433997987246779476648933043,3733781919438559667073521170107,5709671416650406999043755440906961516223018841,84416120135610193865603435252910143381,1862040760769246302469631129495,14929616412183102225111127906203545,19148912316904749350100104012773274,295012730825764712262678428,253228318989209752806616308317693294498,1862077027363117149589393520551,227304325025605711818471337,4610189620690503477140161041233108333593862301601511389110,1143462081718740304880207864825944119778900314371798969,104449294189525706681127835948559564257666373697713888479003459870526718473435795971520455,215211524946524076824803292,2535528504486444589916928030685,2535528504485831964019036927966,2844566165438685060978700923253794477542212716680049768447]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 73394184725239131587491024210269775682731802663515232524149100203049830498319658549734432353212029187216161944619406886512891354315879295716837280081652912372324899958566910149391498006080818152475196501581787096492613163453774575998069776344953896550095184967151642400417030049111088919771890827913946101359110417834918120774867160428579088429964573901975894247341494969328327496714992802659959746730227588996843037889879427281578589051535189486302013318297457735162666410570763929214275453712896635557116787323485614014687628970930454288359362656524089390543756950451364542543713958313689863636930644634993403134079144074918953301830363340067918482999593860880944903289983932213579958695441524157519502234707234205053519024521955885660586141040992623570160610691366742224482137932093632148577175921671903785384819132179301010141587996403818368641923509825508061083945479616663594418584688578859858040044376253527304429393487798673061450967748148672482879912322598019091802501763638593173399893987362573842904386706160986048251980967769072084893781144322064527202183481126572834772737222014062527115636250510551081557009906921168786490721867028829254299992127982015758280796174465157669280812148443307050414711400385565010358836205272856436227926722146107777410094540070657768365617826218178947973689215369216260029216166309012017149892367949343876478135476622126655902598312016572264180210852085919775498081127969584840342958529555577600836110872778355961071288862646847121582097390830991601209284438321868377272042459786874623046608671201821689435871486855388248378975422882902076266038641935820199882683724533051843444726551342890387833930390666848395009219254380956652354004417121944486610845889714238667053179185807507163894287669848760797941910260075061771124876486519050529125801474233622819040998537514808129802507186270957619757251878761983251484191892948255326911523255029853568698224536677833219015975153921879048340727011994064843487682063433854875944772595762323312079250036580591669619869216334283791320951439624614168278786810860208352405085591867117560271256957643646850682191827270678990476537282345597356583856779041554886559984292361476210311161920262303727069458468216566536734119129671371131582583692022498752242348450996278706333499065321927631058109273214774075308314930965059344704158466324006619299349906030957582380185038495097298744432067472276262590819336267252484617549970557790012811305836036101402703389926862476935534005294816236307343215536330214189789479246417967236377266188597135605800641898866901149571371783737504139234317724471344221513413861280671055342431614716874130072402353380309458691665019293836614790893608473682167726309942692800465965548682205073805846120298427558383910370310566176300867683277756486308644627723207996887839346733087659235329643757600035997296936703383373933311388606268848318141329189064157223668453424570137886184821695949865243532694029592314635025065185541174934293968590333)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2188933102911955516578702473216,2436553755900015486608018257930,178940502614072778361288721,2476107382895786155508455389202,347237080429800217320076974825495882670674946218440731,122302606976210525231227183333777127454,215211524946524076824606752,3763492480381300654491941320738,128623563351684304423847698988058668094094846769190,2416686253778423729694073829416,4209121874843481996410426243113,5002556376946000352811540720803510617968274504895884703793,85080896402660028639841881043818788916,20771663611648758941677901268858933,6130718568842627382186591825248397695566911414311221868602,28883300220580992939569960044345403,114633652284,113022580797,102822033470,297427631382437072156178496,2476107376105762890976389380161,1862021415593724234675228915778,2476175091301586310109243390019,166173459780890634394043350048433977414,3585247971820222535,303463109778391991545772105,309521907561303985727092817,288967364398536516628854873,278081128271184132114954330,696978715322273238487904572326184027175016,10571250204812923044729704138868933948190636138,106350248047708567896282029534594480236,232506474637693410932802156612945742622366427565572493431853813990451017693323,2535528505667036210634339334285,363681417674931153862309719753362357741344091507121515703035935032,661566994008027536322992908409903995159895176674818382,19960208737324494362259564620626270,16876549540894263308899413710616933,26947599393363873813593046565256288392500364453122412194182236675072866677,3397062224620361103849827088758,822207279377142393703076369439114132207996,422943688629252575832200926762038011797516507572002069230580939140,295012731618618142563154309,2416744297862549735053052787080,297427631166138928536861065,102821968266,5983425363212572354312687818856997450383815916203551766944,3451236854812834132432847510698578435314562721787053132953065508485610,2911983627051435702350831633214340317237760338000631399394444514703870,1132584677526724745344373568446757983500799]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2094092383427111961583874972399469340845825249198111910658085435584748337067622370653810640132878067453270308938880044960114618952808720579192717114148565559565187121351383802155086602252172021319831037371067423945131456012913069147326991244315493133554329343744764931788689271017692941770204806631042289916525075586390996958825009799252182979305350386809566219011225036732330393441663871977585766224331706881939013977294867660348987135075425711417750729944887221055392161353977059586771892450480896185520035983913433843548260196978358517979164833301309697055560694514598981264746870583900014379821180941068102178644184372954309435247107131392807499530229473163465726999894734376230498881991259711483973199734943457609375964246158762517144702724313707698877756321834174551700626448852822848960990246863700008372497246088733611999824290456523961078183838007603304085482756659458994373525833096453973467654422781271076105379496840272394762999712057880211988864995949994890768020904363545918400825024197517047659478939581376250466051573475332092045747089194856018677933655999626075378172666299055903198893499586713877822378830537870606165557902346632893825637182979769763173907998005864598080808304577880358654789528883667462708311464492152301241826419584836319097142523832554154624674263677775594438983025965239229852048737204994569357207064874117858277267648994738759173052838543372422869192664578507144239319626403879815636899960055297473844900589833991138514482435095192031822057241375053025998814169609164908394479381381719147106936786350448673733364536131145738097490797834086618232643292401552724043592146606419921971887624810441284326577042730218792011838114989730983341100292852356826490714156249390647317677061761190498615150632724849093735345726843085163835624631737032330361869679742297257937895485202455498598317610327370635062424720632127767962481267042536157928167116356910200198775654009646940311864978268022710311131510929092065814062256142971031950220397011659931008222026473864071820050731324787625619998564236801343221208176614214974090901979743257541683455637725458751997039018934489284486714367194240985165602737825964688070646803580995284958847153578735699630866224763094909027560355492428922860892505177654515009701424489011020767796167591424468078302566178730886060442091344852892130013863381949069997722152691216363212855064200653963822200023500061900489629235947889945631498597228083376217743692989181743670271942014840197110802144728892857472737544679168690708813878849951851876220757180288881683470995253342973177736578629941392999386413681586004534031513922927302813716342769567968058240135387183701215931136541147613131096182237174330926031918690954505034447699958881519678164667634365286053043155170085544052489475675626655279389168460496764696614935076280879960874242564090680163437100000493118012716008939227812254063492751953768694459115774952861928482334669310340081932048404498090)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [99064265319,3496097430124626995241842915944,261155131941134673973361259,2535528504485741876639500745326,309521906696472113339316847,26122913731888301881969,3040818390158353295196957265423035211869396210478859074168,2416724941175538743136236747391,19482031767178800020101,227297536119247087384541831,282921259344760264836659856,253228318989209753544558128860113287842,309512757039433114537933528,1125505339844492758779790771401122331837159446693034719,1624356273226525499034433764064,2139353838155034767613926062819,12982059460832028502379196352051944,1465880602580131108274844875499,1053649150298885521412652913815288491067893018866236201,2844566165438685060975377609835790773229359833800423685059,2297853678904484611162687847365,17526081818172608158343801437371336,2967258604196790629995756608119820371055696732614046170058,25312216935758660154598452421698382279465746587845992523152331,295009779274655323624324044,309516889110017677432470477,261155132914114527249054670,297427630913871382464183248,16949568225922994958217794577350031076420762580,2844566163246432604979023232530263524154935304316524870633,25914941313978979700236768094604094853921634121763993579338733,2844599097820454447543559223017047577413712495842397699058,27155877354625513438198,16994169720307334504020444088620995899625716735]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 14275904524840233204149113913184798692489575093993669966698726490377625274977035781697987095421844261383604463313326797396499818976798637186097945783464380169261635109767948535510596904948662988906265878019727483914160438213699162003053113208140468322922565532779472101356666364438743922744364853873866783065657104982004387218424063792355407289038952303569451525950669454663040102539872532662512822480156211753855302602820328638221251610676824854525130371349240431952262429829306318189328095922154014802481096279012522346343920369169581028072303530876200059284925017734862872046045197922514229401788601022822550084146782454652286310143509513550858017758378080953706740319563469604547858327655657065625620571639022811151451299764662052920523468370876468412505126715955060489804318536192123251083488008810556540473377167777946676100457266882133151051606782738570005977571541875923765502693223126880045889570022045200891786617209216449686267735530907683865275289271658586773715661032149105559483751310259333375233532456121217249949659150169377606770514123326780881863784763943729034910368632649136939359094338116461118891342216294873278002713436318065596259453888817238274109221133188631070745755177429600437443743023384692175069034716473036441039533041251774195870459631021576173700640149519331737919493313346688124981973252932581213533818383192862549765431982079385158605580497577576276450171447716068636817491254512793546487712553843049430736102094345096054992967258474548617651320838547521008723053947805104034271319740918381264323604198684819611164041144282588548554817715538996531683666735573365123550348074123115590300172567916412233828712854350963769222861454058519110181069619172916902718025059499376120120268930655888776791176161831384622035663352651706606917968972570801819154346886920198824726587739262679938027689136208080322897370436969561112294953089976376548294375891996677372710744921757369357692732745372375874964577253161394284274030517353243394881338548886178620800309312173556001075007537059780427065734131452884536975497466761254884638539239059329794461324626354540157791099655001249722361154728681567611242897223397611341770981755757858491592355423558552324561921275760807785681101185639841644831870275692947383085538802490021088844416429741450910943883408402694000585281056393317947431162526762809123085292693161643200187389230890632434216137434445481788717258396153423109105549368046804561362873751016534156346721092938255838872052392039642866051325980224907365848070577436810881189384703028086379798953208915348830409310558306021171100408562760768722748146573368803899232735336361352345749651157359350704962102034349623412991304873334234535243889366275949420898275145233535640496055590769193767706794914469918725653983480398572879997544554349231297517175616252942618202235261202407129781289460860829223370225280082774961735591057999436817453095328951426402293)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [233955243335930953367348563525986171916,347237080429800213996763556821791569817792066592357425,1862084287411306759111644625973,233957190397717168468999838625325595702,1862084287411919125514053172300,22068054018656829022738511508683860,146896245862365947757217763353702513755,210649694588658013653575823156173374838248904488714269145916685496,17850540996659252407963183596747962,146231631844632595875175642670782004412,282921554708838226303335647,95842647264,9679176835411171119644632212134686800340466917,19229903306032594525466783772097767,135591316833763334302910345939595607301,658863766345693705949001741010332718382347,45311725052878916543903811567836145405917655514436,1023675710514405512932405553099498145332555,47610541973859074294688137860721351380908008197171498390306157,27747218061667197402489,11463263673881595283715845865686753212476833161,335708442802237252287719295500905681326463748460597395960197463464,20770772142470139824442782507384249,20771009875323865203289465878887867,288959394504172196780883388,2367161405736433252528250469821,766334008129285576809480287614196562318130034286050759,15543174381972979279888527165928180161665065967838189916357490816525719239660759727585,4697636209473266694903666977128337344253552083342064345698735887851014603275505820326588938716986080785645045,51426554147904316569419982482559036891932916019609766606716415]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1167700598023525071177092032530325738457217647503441682287025846809930329195898889731694439737409247666996040228974530206272794035566710376610711464192150924143296379191488032110875379263406494096977326716714638191067862506753246830127542828657535826331676697291783521358238523357471664144270015726743808094254862064014353706964875765532284571709099691528901265271695258939552210643678059076265953384036337223921066101166830293196192921580185903623568560672818998331813752722435211520179455270891231114685957161429352470550502295192973987599352393539648091489164079249349322883481959447080559867698298656355363227251473296526487562508196491002997403354964559580122852681566678677491919650151926029279476884082187136996836692811873874128348951791555272232379540794871398449298757264949338453525046009026769475485221944185533660081767784823462301145892817382996561179682892034982952581946862145852937195591790269318803890421032204385306026220022168888163005358006382515181295428732587112930932102217656172557046773605947586817309605010335569464136988767161978685888133630296281588665450986372143742608127262848202628951511533789731299502920310642204442116319914229907916063534371672954894894659069928255401178957491092378626172457445347353620914908730546180878453550628684326374119486950152781821621089876910196127984764800779430664573044117998901392262746451315061021259341843407328495391819794487952100967692764924114690335327697732601604565474498476472325659539351500014932963249703425015303219923346846594039347773370314807355044673450321565407591247882904317155468930806729041272901487232119907008761704879519678889596957316099439708010726203488432964394246877284068119498756336406011914441476969912385310697632202713040587896309796730459579867538298519314100402503456664795302079004024074799119396820255567896061872606404333680182626754450345156711810558772504667615247320192315170291008369754197370036862392684157924531678841538322022003335631776503687602180979278171235178375394039438139658751953455235902462805777787296291175059384182882858932396981548437831582355251424840749735555563686728201565758459221079234066288616040353260051346955022440647025440793171143117749023312205283599929124020723859284081011913717302853756602384477427748792885738452629187150961132179940238115533277407563092423447896138012395064119623898139163257930655870939415522409864179447164036869102126689727591548211471951814844024995360045284684111628359893459581730016348772311868822325124855371283756591728746090202127768296882232678311235752368300200425967779165084108060376089576146887847867611102034833619617962312039949710299868544023607491449424090675873727313874929086942760247100760764740159784745064520538318433552831055780652806183447858027193511478219169656792574622105432487878423196893085087082773908472458351854004509437740882565357043063080750403104977671741577)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [30506011840789780536712614140755508,1125484878598530002393701526003538914682619600655236763,84416120135610190766298202893701496500,106350248156689607299379294258108055221,93545204495116424505623576088810207711226218954436,18012364437589522808855196717825770,309521317247553995839913708,1393963412008169172878099115097922611330800,4197832094177279786,10571832766230843990059566651086837385635741484,29856974733472189069180194777513779,3644784427818549221701916835636,134469569977220532463045815274796621343597138558777,2436547709794907636436384300918,27586226269962689858565979924742008,236621487644028318372981568469512667043,29075095441968912056228,162184964378315542895138662998074638245,42387829726626443997853725748197757614052692115419,227305210901653616742776797,222460799715027451334508512,680641838234311681126442215621267940753381,46805135889345853951451651843471084763214058521611135034245113,1393951444898774352026285990876626478317567]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 13893719885916270053132938798173058811345395763386001195598487909496574910291241748374525871429965467183774393751125176961001827135873886810693489576455408009649347338468946307516833911134856791234441889029632533905589526560036318737746138159905783873211514004391279007919854903981848997814100552579182684676290349104214020180219241702919538049195005843170638901801344245360676672322383976176574915392205496793193474616212319584134954708185163576224833173334906772304275376049172653564375237074932265762358115002163360467819330892815125737304465770069742080099410525696716398207725549310583834129866019655454332447507669484817134179148713718687060004765723251163297277984927540895003843516286076937706657378306287804356125569229355892515186496178030907055347612739825571341430922534448313107034100581333637166221531154587882079321692903719347533847610545874143640938588829434267516322657496302067376839696782524621584029755833045406789423385213525180450870594486349195522893135369761439822554813781118661653328279451460625244679022048130065789693822681179866677448815430505091002571746201586412456229439365791149465797371905059135081523801892356948815670095460504702671788658179057174699398159350356744359319742579559408661451681351515510902406434267078393965418835259513962507962534444341963482323570062983566430527594246987060431182390978051093871389354921805371012939279271293201855491637597233857981349220538536167284110114968658550469969536299837895925918295413510276487448385607205597254120543575835937978942742486454989698121633825200004850556861949033819888327431703576678837461609401051452120841740074492754956522562656014937747858841582979472135329548330438455928682005131320858053841700940766539488564238041512132055508498522022105368791769942760930262958754133582498422161477950336975065571399515630636157515987318645651677941751163910796109713121755650223656931826775411472228309545278321833303510562212568351490733130012798061621366420064918467161693197509698010191890540207749104127169213176094107036365449128300822868662575893298214619611833261541721600429463124178166157620287736232820356038711603671562894587748941378848920679577245608474554914949826198952114327863574084525623056497673729762923275740865711709467970522568837141730792207213435305600355258256975138019053527033522887356432096459789940701489168919734519914570178923716807062954319677979584726616363402883660838220361470350880902077151655987739297517698579946030939176115718884454500489963850682954474388862632913035153559072490843882003801356265194158890572631763076980083590074465681921620867617142146865792264525848856836689286360090848359188828052745420103251872563629463400257037035787354282305968774120564910238758168842577610435423050371822962755822715917752156310620280917041594203123395589188232481272381991301410688094154957204172913925217405907726840690011950615451206900628636728)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [309521317193286483294437435,5688997635963559656038861751375629500088668966519076307079,84775302320069925134352934378095560781051101757588,5689174233956457098111538126114287068504755407351278518424,93546988576486450954930387053509363924548864065730,93547256490364370028778215140838563259154965348547,34643504541972847946087474830393582,43850223393765288140983072009644946568168863875411,30587141450186330066371033696878932,347239639306561726020162854538315582606096588377080149,2198774960039219646396269216087,1393960087964307098277453822588628918387034,20771663597138697861373962836722014,34536322565486463107424,413485543209087237142266211,170159196122080137613480484889288032618,3089858250024938500176447769609386804569046419121406919090,25475964356764217491936660864549299,460619480228118677377434041,70711575916299251965393627606149670945830365650062102990340589,295012731600537790536892910,175073321931066152845114588190959988347470440493149369216432706660957687251713716926988799]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 38344046656784563926803415767613336515935958816709006144640203511532150252641266439185554077532105137304744705764254838838976649356590324391912199203474747252454531580696681334093312411012327017563972315917258899088730834655784876351144559990494385471479322290832279722390817115153679216986900131029814524146968902631336727897751950336968920315838568340025410735130503752956287992102424183702926338872455258389947608973033580357534630605317134169967604442976757298676689497071176105280635183077031542364331343275347526063713037629187533078212438745057290387715985993554650928850881413931081130975188081276112394929599653980879994508659813378349121036541597396921080164904589164356269909552037515782535102020932805480660238694117983699233134582425617333744387324132770383003299766294713764034282989027181029507828758370229552690880789648650557033833927041770057881345196011687165626780816555079516616975232644183198249747779821614612969379969909156682362254688341971288884810526155831148688686543499618079288407704743106559758142555126090203103380738055461876392120395035310123525088652337451157389623632480732318941661716258884592453153575272300673534426268823146017684550622119140420517731134866014821710379865041662623359325001322711649852039789218232401604449482661115078359089542453735249657741326784570842182786711248317253292283637948141319885422408774222357837136153242445634996462756376965382299380239919243328708376081986344885699977393300626752456820708143082509361639246630220033326278468477428601458885584520796588361763208352501978719915013618594391086385598222149356121760982607544074376077462501929912671130514938427375586088798206712336382086625712935505232419480665126291282668194545460523580409289239926150245018966383576457911998571206334021032394847068384431433754638185370094138208864623272237110874175525991815816528080363207974360956017332659048270914789291511744154334067840793670813743827589687535731158423166197936560079768458502229107146873426759295350750674214863942089736578923202530997490928691297876709058056051643651052445292106691461844784726801046264890102125134708539388336051383275622197881304233303145851954970022359818546402126343705407799269086036596318162764058410466709249218058755621599905653903003736382529863008207157396570377890276762101103096745906244790972224832722970112929893277269021036340206123434031480825762924570406516646797490703063551107894823499955846390535839129420956409332944963481966382171730486163922188259251540177415917571198749429418462114538274067894486019767594783421323307447484501756370896624457116085296868811052047278481705472880312702607572248977780707898208157678389086956455535687762860053610071886487988980604193651771939836332404627589156767328273759025532032670410958603921648869334967935356798287715355607275090629378303388302282843557507556886317996)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [30830530401702795198805484865241655,1862147413749195516107245573081217633108539,178940502614059584221758133,42387651282539273195761239832498528128154695025406,11419310161540560920952526444180803385414959887,2535598632220308038011507196786,380173117737508516671607602905364029535041200452715379,10061125052635147214813601842742135,696978715322273232442685178436080498787193,380173117202176293043903224830035478411962269349102474,5575817930838815084378341715347453040894034838,309519841237596600508760983,265987294922151439010513827,691536856232048346562072438830242864874406,1197932845948526617015063788023414400795562,30830520495764186554722439661011888,5296684763812598468651566015317437092626541104860141634508,36454765969963087643598,162184964378315543928678748691175359442,26947599220581274980160302161333187384915686582059678668616909568086688742,2582550353860616989459266133494897539211962333640046122710384934802341139534243577150965418431881039273544014054562120689,214420808049012207065350904440260339159928276571431091362543225347504984998911]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 9542128551797408672976093839202750740768319932220858510973129479393795168358852315276242775596539462094224062512962651077303333274637675752251691720282063047506945906756808731717860006501946620196035800396182226142332555987150097378570377838291727522615151935213765831238124881579779127603140739438228049047637771182447621269426365205065511815567487657612443037591426509803305256935999695466956313318428008005053711459783641978890724291035028163669993886947043179057970428715546419989135864994210547084521834880547819031599817298705079590502940826944254168940091963766349007724229935527476802857894540049887132533094674842969657276900035413833155033285023515921894627561414823835642816687174344376244614869044915304689329085974742894249102491709569292749031698162237446598942945641198132066948122322601264689121710682063528343270336644497625096331703606219692378729725975687799730386152213401579217312064745063638793108171816847645618242449946487657013195349248770417257676926647536104206650692767849422741391109436466435522777485498880381913436611159911163384536326778537285758044272909342072260310468974056460483111643260077777990224162066233074941095517337880737375053406687420965402723576446700751411511589831047344290002546986424036786158090746999734567729261703443899670335360867448834412068473303214865942620165095608813013436336810015575550590887543016456476711644261782000065671613354940795979163000908492346007596643618015251305628024884916898410034910308599261217270736997562040725766805718512141139852612487198985046340544339356374390992150531357095640715966055045933310952242869883502728215192058150843971911676820323917512784001323941765706226209291948599845613968520970634311454293739200919899107355965101823895978760537076668500830519989302864028369316926003109749602992274461085662531211794776346495373622859367272291053213457909212101258020248137249842707889573060178415237249413597877850406634267435313356582277310648810957689301418845581425061452921253302113022414190465223825779281884287425096958502745892740827884078724845982364525770983054238414299227553670786881628294276435277691176331282532450534581192441965031926962749927511136445282767064392835066871356019806059579630665309011166754719096568701856353391203269327789282230256788537043580792502878507796827563357946972861541405582142890367783759471623942787797165841224862984208587255788813411583991138962310871344998105539655379054648907996493168740238205680767430447987708196710214358580735264975433901093957886945009894716540142797339045596824284934371058139584961860314356668182912530974944885390618876637494663442604104231359706173994156349152889238862200847247188039644484410735597687479217434947365978651254608504066615758322066689643695178643159180059190990916045556782002992708462125497147275716911549992755150707578669000855245703708410664)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [170160332115212391907878313500628927526,237276609157276134076090985359933588519,2476148492572930182280358282350,84415795567535306351844551099689780339,4060590835221856577763650651318,3763491271455481086040643912888,3109858921119466423308212684037,24989077512598686292382010193396998,249913767681111685130969939924113605931,4129915477421837873158001607981,309517479838261557001700654,1393962748367875472442148667154574142260563,309521317301526822622414190,284130922385447976535475624,34388009956583444465066,20771623995141681014752196869375403,5174235712618037765173398203407679484938339824,1307417024586530142936145741298,3486193907448872413047189718515,19482031696802539783668,2139382847946568092348486043127,17526081796417994928203347501467130,2535523668783436422144662128123,170160088488687621029766438192539452927]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1304242927918072080917248963094117986456715038135434139506195273058559199039233876218245525764067710059858437767242837751548614602783887148136149030367665641936640897846330571085660919303909134372836183451702965114184425316228576480696234444107094830515419832301691614369837617101564166549744410681328734195299593557379323653863709341047718660603279711190152777194237390830825019733458897634112452144796610986739549331379715122715530428569717193520702619776397066126266391466461429576910775589454102284625992173056369560776165545885533712211990721620369632539054532539000362464633148102536469405572422049514718339112817323614060649421337419074552427262795620412680765269748615996683316450354912479510021640216099446372202337667702838347693761202906474341074623090292461617234938256244186906061015783396734845224176962277395178983601263678082061924974699086913070412355670100979388372637123103426024678819229093344737240362461150783889635999150398038106912320121045240987954306609904822967555483992702120354316217296083891461328897369004919195610436628877351682761926133973891385156534732299012686271525274099142877064635966043333234514441545370963708565322746317928361233490087112253085087338314543448501281450191135448286093549678551108664859020677749251786220097351611166232391624615619177618380678659573247545050442086692984207583881354496971435196335736705170192933954569961387392601069439092278819267635248420129351474443365560016109805946972316790235646930723468546361983188214679101516777894305612263718153163887508436447298595773974707877987844928085519132594530357001623882216646307531531751807722260374559029987773970430944640691643880659057093592212184122526177767746317565229986290629370361841249195158822033422152103682034823982320134553202665506397920892350483477351410547573437356892560856884734748059450636526604752985643171025721030630355133448106436771822807864067202650677367388877538538413438680079351982401500329503607712952039202159340775084898565467758314242387362982757482480540641135893304816575203011409142308855576738744933392645840427138967810702449136007345971906783424260362806838112555916336031334929072279938913565460063651191452459741320638618008608809384393083231786218968984743259226745205603812485858530399581627584877271640110446696167563682504514026617226778154438585909113309746807198484476457554571964837363917724525429958976572037967661720498410759314310012979283009636096810354782659239294283381981545138638911509091809185403775136789060811392772011216532998940002369497485652129739198191705144954476808974766795892975301379774429079019280650217280644047345480775790737176039121536658282199989104905405592536798321148723955610039773382783519714905014888945095698002626459459868160225688147815917346390804466537886454260398291848471295329908943451633534578118431961524669011785124845885790803751053613994254157943569584353381976)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [170160088815503791401106830765908248064,2535586541190810320817108829697,309515708374264179492046339,2535569614457565370476894111236,146293159786440462860568074,30830530399283615249898735058961931,20771524916418241695876078283933198,3733781919733707576651456398863,2060145019929353439854069302805,222456519205638648858428990,45677100402303334231679844442223951819222301197991,1132582019070772789593884838958237592602281,1938453072505124126963317885601132298520236,1938453072505124126963317885601134714439341,83968790560857883665128205353010952274606923972343530946840247,124961793134527297363079825343017142002,3783443383182509027734415427364,2139414289463565887338894280508,3367337155829680722554127009642,2535523668635592042461983688556,30911630316247648501973634089404272,114739297513915163111393139788377184343267873048441,9342467005387838547339249367059492983906242254788601497467,374188269380104912348284300249798163263051393371654094,374188269380213802705699000558106443137429559199320041,374188269380066786765808421569785959726870168357488631,2307751163739633055309863340024,2476177510334591968354629732345,2535598623364970281461831845882,309512756895317926461884411,2535567194835038740928753780732,1393960089749644436448448703865665288685567]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1420899496668347189251428651055663507877965261057893098858908362102907432968879568732143687205297140984535167342586407864297829304287269818827582017465204548548158026948160400772965976464724162876372368347250512040565596309443975599955115563641944050236939521885190821076444703088425074951111861566796962860509113464722998880393703936702755860777675048934416583199197848364674809650361142293632213910368740258028704938983334829066749680814221180150564750881552949375016620331698065919047139427821385759607923700529612786798079936519272135707970115848735968238068799026257725282629321028271657678411029333873513779563902713330818278059059922265152744012370477128683929619707702443035487813409966994297794524348266662769412101312965253224962692875185930362215437074361006788736602792655758580741479137498426315851569039638397651616200147485799882455436786902150787481456648541348480086199693263406068922680830226381665221126864323948562036006039705230384197540081058693085904511865315527586514397143343269581447224774164156665540285596702150226818165424006969210486761279206786570482108454538977076701165825136343449977480783169012015444265771462414695379694026024696420718211065393557757283401676050561325211425802643686195805522902682761833991371088399078075556600922976372434957127203012610817628341536013225941619067153722453438298590963670702703668552386542144244983765480960388965875306572116851138529726933014800707686681960282468907332398693027304864712245898887581139129272622402204252234385535465049071045682278459192623946400929517663240630551778648551086153721034414155753117540491894269592407942128318114533173379222342388117251025471577532836447033788940988203710606387540498109555894100054691043304240050580491716831790779772560891142215504061601303853029370390704689788130805371323413933859731012916222528456126506761684671311183483054105854161460861301679164347958970078644631879430523669923186708830856027853351732535010677497333205452171184315862872219786271852248077176019591373252705610584469356770524599860686602201816370387515040445867318137819138112707418272991921013160836443421681967670346789830251185474768087568362950613459834120395713323379505518407831865473975415029782215586785098635758681244714784353777122469582736514239607979990205152309184786785186719761417011822284237429889901061747622641409497427772210743020004735560763374170308035930543759167006514854374926788540717447217689106217997826647194591170905615778186623715608932318826377299895954561650905438308341605058393685910087434299844993057932440737107104090066284135514620748257408219241607503711569798835265755257566128411572695770528275763618481822721541450331910932543925365925442917805446583092023593632244449963867100766332338570220687537900657760291042279813377693664910982559393496918943187834000809871181902830446399359855338288824296062686449778222802475137606223717352506444888)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [295012731672595384574822480,20771623995141681014752196869769309,30830520495764186554687263879350366,1034580697397532608596266224913880321640545,5575817920203043729447061086497467290494355765,421286130565233097545750585111792755062220070461052073079621208377,680645826161727565198400144518654738712892,2367161403964789185943174793558,500954136062493824407581913666524193278372,20771326824241697713866615808117226,5174273840196140836217252664178941299060689388,3948082700077516115126536060572866526735837291832225745393,231608696389643102160214600650021620241836005788216051602927956648159694998009,212295400233985954452895595810770052455808211381369654147681536511]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 4054967964464446478120021926222936179934367119082794938800528305891811240499308448392745511606316914603566950637958250784985412540256598105418773158193914774919334683761210377551003073743598279164919443018883451617456320841729473983649927344127862695867249400413532975047547567319529853213410393663978802847281981015712916959758938772799026406416102614045316045375024547715690457555243294521908402946677651888765866641833882336273461985515372992700614373772579218247878544534285563890892562843734263834601325508074124479919152821956468281190346367653293333495070557735314796707065959719562712151401955694580319568849236166244442913255980343840690529549086710637075828376348373895181474290786329390230550179973447494007466488163200593244017568304551824259468778191892177113818445195296730502938751115818791796611540056878928879530458703063399477807265872606203429793874735243351312094635544504663671762069065704773027807861310067495073419851022752325106940809897397283510830509580220096907400468067320569190255310676665169417877662701366164234145293434583173722443275514144681604872888186919697174200025928507573513564844878927960676665466309848749529184750979622685716570118266843119746278269531439613659495993351781160015812914974685477541166079455087380761507992102245467854236526265236324519106392989316598891147195453291594411345030619594453524996926635552878197444075962938083525213726653074606414845095165596862108680940494093847535375114341263735979373188745244330470631413023858805218712982799283989617576232138843923084736547926993203512891939795496021198973012551799650031787443284825793034336499466357496122404634062682354582118796495034199184216107197191840711123106388485213036013824427423969331886720325171142540867263909172743743187919740071941240625544398498293803223556539830654543895544041449724123438942467003218467359129535386073143535545206329605217864769960711016948147420192244924891387903119881058040807800291602371244916058178779503694141900012320971832643458244989023630765789579774667150879441800652923620801083647976360386078383813296237997641039767670504085924828764919628071274271612116825316094087045059375738944699055156775731021979573809072236400939678323370503772340335117903158621181614520163743488333945066295575766982332373540803084511803431537373267788836994078075758273421580911739677525650957236249522676735893563222458558543325535785174225350746784206980883497565892205568403576124235822677480865928824997225669966475329486682665760939086612651188520012875908013449837871800507912788167419828363420992737251857057360702226881340285806026142183155315217282712773780297640665064167063484811742455051381604648115983884478619728674958930122577516180033742970594432343904462287451915016945454958945030845924854163455474591217764807045266309305767984791753389409384724466961565795853)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [47139003649085016247199769627780513633980368734756,23041728506159402168703226862946873,170159196122080137612975870623984699962,19797929626853561205993386574236247,1822441188097977417226865101420,23041778062447780691442246074550893,625328694986399882200406112560146166451483914755610193188180118157,421286129314605985796067201196579326253829873597898603264913623697,2480520806157041089337475362798185985945521824182829576196857893407426,696981373615975801577382651451656955415242,233957190397697824917944151030761278191,2608730651602999598327928245808226498392697821982658305379723448471125503892441846,79292039670364880447680835947538740066410884680462,265995558306801545015479057,374188634755536023145496791232667998308675343450557251,5575817925521659504330163072023874341863344964,137396409470041825716845828321281601306563267218246,696981374021653712680776631060791145679688,3065353295917351101613227193767668476015740740696065362841,18824215495042599661584784279751582,374188634755536025141042576653480301575571341188451294,374188634755536023146227027315131212039511282706205663,2139382853850444941256790133730,17525824338733695121421126569839588,1176122208541959005267296285598506470558697,5136225294187829802036274278688720548939127590974674057387551806901247]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2492647361000188176046548469773338292864217558982895904982319159482466788569897023166948915139799461155720033709414415299395953258645543764073557698188598581074281206717197078678402348506175117343992946099048598177747631833012605262025946153360852099386131442443741250669617975527015378353111046822693072829705318181584700660122098645085825251022683054674178705936915502042489744661213614313662383352418479273818005275442337382446342737983247945492167293995675164786044789646940754844746488261904142238733560962704719620357792429359114356170897590109031753652683734262504420947241503572761944596126866432489780982774709008762255923869089581271423553797188812477538699371680403227538784651757072494230605682002966914556048249615652585242203446135927138249776876943551193950256264258224787004601362524112856754392609788356571616959557031521596670816884853693630987610469057837661462634768127489217705139478555302055140597245706242439108105257683399856774702063708022650883861898620569309095276684940909806735810473240815503875140332571342203404108214450455130682883189343116681798963326126842545432504606616282473713418571239309024951218631138842687229969894027925326449859352528476813733156781749285624406601200909587316928502318619443642462405090454826876289218158143692228445560068635665303611387712342733875288023364250326578177051100683331030202304084228853378950570143946323946592544354601019084393444752525832850120082816637947009707270980210663190474347318275668874700466806828782136717155323443813465453418392989188122275313541165413525524073328718832099622924326693875980158673564500021706011851726910787359922036114731746877469562719638648025718652591664219903703447280790767628941914253954695361435797251768582490666447509056223524359736087724098568474510855096376108314938867359384576848947976839552039429704428205057274227883921549382264586491480171825542239606776292872311702642820982564924335251639058230245723887006115175751459553262580118831936271972814159185442157017905471661611220773807427647018117818656999108029650093266546267654306832339594960056042651311993233496932192458205890213294651165368054579061528854586930151346569164140563493289236781145879953068934797603569673030816697057112518855470187879343562189193274095592588965956062857250669365876273920243387629297674568897541754674394269491016510012454230818913404186981749661583269077216901975711432984173167741723667524722981933354828344660757032054735064638716098338116255336536623346392438768884652845013044261765192899147246742770172477876914712980075254167213813767426377016971706359570265278901667466594435476358690785867274843741448140911213067921072692457157760764097573758231908325850934072838775617263485694215278638937368370170320992954850656743038228124816605393410922378187176051333470394770202418434614677961601988173258974053589846124)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [4248764971648666662385050242060,2139382853850444941245515844638,295005056259517751550954566,5575845163397135130933772680386250076544224401,5575817925521659504330163072023874341863345298,309521021180690184077528265,42388365009856058952984241292279078079973869374693,5174360963117194696409209141979780315047677159,2535523660517745673921001999663,170161468306616958448945057085981216051,277818063226809448945831058095985020213,3065338322832585915773617216508305106429886863305458503038,680641838234242345602581349947332250062218,261145687928841642823142805,2480520804750283661786413212275272385024581328448257861018964377914804,309521316328595364503637441,3763491271455481050865130687938,43591259788843923743819423431154245753460361286317418983116256,680645826161658229675129880873460645154273,30830500677841897104213320446430691,220752634670632406570722896419752784626225856024554601454409610007877901274623]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 52694972573882905410590147776282897702104412883031839965143579961691878392547527084842571113386276422587863849743710764513483466635648656872686111027043870792426397529623122965447238051780219568965872452872452220659589088282252722269021498222594361677839517483373468144855364594506184643426766410768888870401972278697048862451127509420938139101361001926107794275853224793472409429993976491132023686863707212320067355858211695958223074845504424302226743666090978137255859846136282102478528557916271198277455502421311375431528223964746809925974709717610113060655376062155405034627807379406748742482001456621753536442454532679973792203954166574284135972072847495156021346965878898236054696373183997087977347708771304226258652215461537727969747948143754487793311858374564799053056930692153217842488449641928853628382938205029614355262479869014879420670883122030703441745794459922603718543605444195812224528420095803767192456989315403401486491029827530810624655335704758590389647321800622849644404895183489006028273002931978259393831758583318403032013861395814396672196912776374756971233596140392519002543982674790484476580614309624120022968742292431917952791272840844234456291485820480175944346630176815646589972463430470796303775932493212049057463639672689576734640087080870822978095386410092618358365033123495452012012375101575048135535627443391288784196351669908378408423065333016190591948969918952560629553997313527942324748093388709462837149944839574600544628548415078810126254797900416223767014885381985076252704136022302617433061540027335680872803370447937001167214154928911127078820898047306000361519297547285585613361404382028014679852826122789152131737382917134767620101528620437467542282250289052145172659180339169317367858659115173093146470269394880462548545517348786058357041500626642793481020338615807431235962601063694833690462371308521736735730199879186625997185767437396696804659540978383850191885555941240683754148665125714689212009532095618768079485326535275544332794044389443245723593979361264103395609139497921769865696684070605818987037929904219909259008781645427263374762402356657227516846644427544527144031535676772891580794139404465993731515850974483117998746412070748914334992449042954173646866837057081564407383039657627069712734222582370496369174373096801633450293749664183855155472682088990240565641896003311868782864774939818461774284162484472031482460260523105939230357115855720120985515159867649049070424636174122148481781811374450424287101149920891341788724299037559819105826607485331266205647247291621671100361265824506706827973700683113327016223749072532874187736864683826915197274768768686075825916971878353669093301662476239899344512692911340342856283515394419872263949916483888180201412805208376464044186035598560431563865318666565662604006439555428455795173905439469773473358774898308578253527611832121401477341)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [691536855745082323792310976932424081133172,374186806495668914026083544947529302442015366548999864,34977260815278487686842,309519841453951931620282043,73926850215449485420106423442337110639410405710491771424362177,1393918876865766283916965900167154133552836,2535528505667036179848013303493,18699833461619788959380785343803470696757824888808809446454537667179956755609501748980,5174322843515676861567346148466867138154090231,2535603466890064579184571404027,2925457011536632975316421995365417370202613138141095810668340762038099,214417053162066042251967493047769422945846996675398286257176009525894916001625,2476107382896074436482007125850,166172729059495779901203433767468191580,23965343830279569450754727483925610679553606968005874947393664074977038265,1897336621080909932145374061727363481246067513179920834645639016041691666358390720,652577296544666476773467933829741529648101934502563779,5174322840856977451371709639765039052998987718,117381641005026242569359590060265772099827340492140283723591876056970835842443798126972905,1248234944433847843519226348236185547711002528199626736,64531239586227236586088450909634391782028734637485178205974033166292832822105015053431045492457000956,2535523666421334235278012796926,1393953440688453824445477981830772068208639]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 47404067288733027324074397368268435133202147864078158314097778336712870839034658878539297229666593028672155510636277309440461979582735704892847853176630919961375773414788343407567182340766443792404076820115001415446026978080668947490753896323845706808652287435203584650123484166918912972115613217422410236550856719825142332200944841324794009151080321410952976458815600177014213224585703957634324136319048385455099108448926272801938093051150355334517372340697830762274599561176204545885644302352729413793987583193770008347253448453279759165915287351103084105756960001069797003987042525320762536051290516782004191453696764608430436574686353223862951937770789345366908766023320074517364232546493679491019532728227653952706619004754930890715068799036381495611362359290372169136181648996605294151043335943708622324065248346851589499386710276335019611968786484828625870846882824950421293326610378478160705392634445975216587664194086206189260688910879932964740815967293260895080946538900669925202041985992915943337994284017690293143268269263244740346876479609973420893425932594589804790360037393376240358289681020919884600275924125529931448931425607005192982015135280786528385473604470908751160091399631035863143263713014400866246002958915927640534579669225566669381942059745111012611670639983281550926490532944377131965100256871985921718859575716648031689978422700334823193004804163400804452728019970247286447347398477717612191403151804305424575957825487650226972624959361019623262438634609313220875238043607360334158370767467391046848419596340439621876238349559904610993997719957924696121556697579474597419330869014948873174862189176075122113580171181876307575464301835917790895052418220859571972498490072063990921673080357444517694490574823014539552716984311771922428702634463774109818344015918673857173579820779187176039818637182646268743796105040237253250358283796895269677533521196794407333070911251503005599771937234617452354814365537206961894090677213836603409454702026590244676533137200499382553569767595620039491976614162167229076994138952092205448948809819602823604607245429236545324641238403313506757627700456942763487674210970258031402327298652215454016683667239522252187822131536802618516649314736146514750604172071867866366595178808633447866210244059513773205290460021090517492593960927452860025389882976098961079855943409252494620561453608706855707736048492094675344022438760973438577219418093407575314716639875201120108875345357422319139653655348468706431377621629763645712746658439060708115078696354652592663571660723832337421672212990690805648332375091506737274139891294301809315431309454992242590245581207784301626534139087126901102899041391363613484726031789792171303606690078187512256761438206250618366685022830315882327793752970326061168828409087739257396278668884052605931660670829704594549666669651803937440513413063671764536068)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [38482852267476160268835056880107444328419452105935092820594230166211321784318380000402415658593310275240072499227,696962762476675873783705716455694924304415,766334008307615275266232523261302918543643960833691684,696978715322273223978433319515419535101991,5665048144193529580234013366843956884307890222,2337467770493036663659427942447,1897351102822829369303867863920083766092770559221540860460577196657863307274375233,2179001756641630293380972433538,357111451480978272121470086037004153076266864981309529337610031302,6277850114117916709369285306512331933640334888129493651679,1499411667496252806101416842454214855391928861016339788116729174353911946803800129717185728782,141251335100639393524153801683488398851760628738742108008593167673276547194915582764044563,188763438184444053616819042146467860757,357111451603592892494680370350816672014932925198666898871159017797,2965896929528465640463692519047579876541160599286909760815880156139855,109921610363365135284419889451392391325293618944489827330798924566362231012827561667514713,91515186363365651133140096049028587215394585315991003476516813316552137249038301334262145,2925457009527347328980848291873800129711095448269288880436565692830093,93546988228031987800679496024115074230534881825166,2925457010532174038148176335517711672048001123857460542335505454518683,24795396738501280453020,1043053935069620241820466918101720835961434963685656755269561454645842136957221710586380997065,748378000485056066713606086877409441273971236028731856,8544697836090329020993264993089298737919163689924475560551646148053032046687080432570299253445101,35126762262324089999856,19797929617182154649078552199844340,222564869115843705358677063837601953547246147686765830750827708074682439651839]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 872446711508663725883204492988380655147231794749026551429323513860219267374976180041845086520641679432350087133560027586570857244983863826341875139313569551354721700469163365114233177899239596024790357068391054949269623937700538712587665220277888828249165244489036103847768062296822746130207697899211950970534224479683476079762959993534550465612641595369662558428689397355293150295983602924202131722073689212082149186026394524768748836388520761957095618420611142034892052014178560123275290601638639049096092626711799082556708945048922688112430647963273472983165941468396006934736478084064409390762427306176597787430924263516497837353739345944716445599386242080548643215513143395129283251324135257673320906785094664917470129412893292334651130143063990949543034372421622862657092397410983495218452510469325336541629387190335573825069244438349777400362616256985972998827200844043677727581597377089378166218926541230468227486861491091542019319315231589020982037984650665975926154752986103933407306687529875894090726231580802419366683900111470484427932905933710152490537500030632901531935260817137584399945214898421389084826301905958323032500281812503926045225435696347859470335043395842072608842095465806596223364742627981061548584126127150332196336056227507119262597282300059544294095509174140516566894872185644331948056371885270758446489411333808536038489177450299715708307305387735824046564188755001085504611529782584168527979938006197394312662772320742567639451829589366582609850056090194179310746908941712976830987699795068464336945940554104147582647828073822606386642234137081241406484336992890046805905603594430212631738887044934113983476094174914171963377292685718252773404989652192965921404469648921230552166558927598973859845333572109795057042422452830095845019935881928441454525866965990598137895394708302070116435534504585884044990049813416035662484764897672746789007290478898225396368422301468258155947815909744311659313880261727023857196054369218160678495507324540149358518039434740795448079291746482110187647681349729417172500777545796173879567801160244725938458962130595249233175772679739971958165631911569641330097560893777733127768665085312424009527105204432361408159072771876671760557993767778100355560744943881373624802471973353822905059797872199896771780098858915985610365546712219923153675998427344928693701418172173213659854791496727953528213410208159512737162462361864074238932822482260570280933236724380338821026894027289855111160952890061290368961282429430490417644149157385675234637035498381064967522295028664988431944228886753352206759921608488526584521141706017138605464439937591038883172961333677517825903638634619958515415732734893998213928507143095414971137764619580957611801798375888675670745131690851741267890139124522778500032487748599673027717376695296726169776484739477271445297160)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [170156112542091316681658199807118725693,46773449817457150932455018066683779756039619629684,295012730663685696769381032,1862084285050087471287615640446,34536232504480978457541,32468539656637070857160,2357306247030430045643532161993,19481311094466365248458,1465890276201089980684429841355,2060145022143449258196996740044,37045277922313553990605,5321186732071448770377501037224671403036207226188623696846,2535528505666423584736447845350,3451274720903541864416080934109508273657647934342036278835488690983919,166173297293792934250501532206379258864,15543204031976215327467422410636612090586176516237124149733907644624573718605179573247]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 23186617822150035820656664736537120284038524984847205066043724236024586184667412963771144964459258222216721848796041188867919277035862264772090193464268436949282744812036715229859062375636011499381772941580702141066211345541169762126831784413383080542665410617713573430230980175305992916209934402165318979191354294935711576965489856410669770167088972598707847236049152905140718831848721745449878532032698529044669734062094032108973929008451563310925889022812427343680370681964313017523732679193387250951629524005794871457309608751426127014401997852282546549923589063174307772358547103779644930310969542163554773615919781030837785018083551248014652563921058620247129996071810426893004603368008953852469137728968078185301013895046820270066791315474874407442816976177510225105372741218627704833281536163239351544592422127574200163445540750539459008621484657571981464423139367385169251668069898621303135124717124010416105630160704130838201702199141365596210566337732161309342088909120772936949917183230667596249557969976799277446820167829195748957948703162424623994047982105500390255104217070652607682062376327707809042875411730852581580649276798271504375542428700800531018819558926982599623331250076993874492967347829655947369654453792014866197248822170600363529307084443574885141493562153718202870422643151035394875269494039435129005891945187683433087578389336141816103832597134634409066459024552450093365397334427614983735969054115382473039282821359491315089881439531184247047339004702051361650945301549734644019312935123443796261400116850860674014668632655904261758175376635111724783597884242232258281489507961945670623897680095705303801059701528853394632508356828449570866383396572900324567735670576369932086935603004579469357652893752254086914692285865797544550523654651284989228610472471747781901990701471505898840011874268963273214204816124157724558376051815690306371907166150939653725728982634191333605044515180185901053814919700826381634626656647771386709385660242506184838105013169949307613226469666253803641010689018724091728711796822075172790055849842340303811306843134103116952791006360323070197224817975307083042694997840467038559199046332488627671409691521829064064400895326322496664193810283728772291345811170181499403100749711025405509347932884982791547973987055534937799295620861889716968454031637647896830159712421357202032090196148756392531623166769458850589404332318751061945166089231636577247416000306444492744557226871627281776988173890435739090914407600143239564030588032872721972627767373061054640890731445207050341221885932235279878318295165019373588315031837710374296338612341498847938191289200319742922007355675892184257398686329502058312314747394860331878341373688068237255710027221997078165344866525413136837003860651597651853050055857539477948872242337396520097454568294076)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1862084279737208899713297306641,2535528505666423584736448107538,170161468306633891232992272972762731539,3089873224570714592607747765693821231687323064289298928722,2139382853850444941243904971861,170160169955086836293912956040779617444,5709649635920062369679614744314776324318188777,33588581498849345023593159978046700,24307782485582666602633152024351049792336303914461319248663819,261151591103100416586175762,30108635492477640693011,309521022099644417903318429,9322403027182846214619567928557101213895546276,13363344790254526744016978006414852120910441543344340864604325451376285106,17525824338742845138919611322619316,146232605122951472908708832515898430905,199129354391681272805249585977063784323479510610026672879873218032,2104832425938982587585609061656422843839266547877754890273720180554253518583813631]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1222925418843433228307371888862780924474826444166894556586526499018013943626943528270260503069892574408513691284737086531382183993433355630426973674919857623606911916143173335498565154496396411597593159987604476410491216531682486866279851190917539649308488424565329939733874721901152067916091881691053245593274440614431908753368381569473425292063946082350790639284804220760304957238290424390317654048664156143537690588756059859457199729866353713294770581775799593291291573590290799010125972771170158649795247405096039856819357024036768260472634226916460774813567945037222661042931365067503145571383328473794846790646185315147818309052542084325673731625047317398412053468916672640261400421293998879034724793670721762147116191557350622127402948689327741852940796042736461401598031088339356198984071812655718405993991687987444093408001421316874401572354081036750170716495195901631488361582995335549619766107989544350564795407288386554730628006095357770791724433936525097614315983679486246338959608621671793876014704396302819976109263505450245244856363183882861397499693647057146480823308508274535112481567620061987822963349529576255182644963654265430748683729398594684384980414156253337534219659326499439315245981242091782412698020308233197075281560311508693778067094670972497249388473657925391968236290727829181801269123398536145534116554387273454692714400521866963366203888060585562211431637979388260893754151196264756669282211109085950253154582871837659986353940399970160048466963285793109218814914130586659640882648277103206375726316030817611141048551540778394918654814382634906797286856619735355051396380863215130164505759377374493611021062762174352361925064068999850509761843559853441816501859292194379285799075907839219287335538647095458872106221810152265120116163818039582086957393443944444863273082166777026315126842743776869126847974274993892464346909715006165545172895690614889218388461641449260061653789592263615640198153425585501178626094704365897971085836672370454456003717913862234101729069964344215614161026158995834555248679741520376333045791991592941267009096123004634609188083499885435827116148044261750220267134021181715774085676570788569834042278875044281290402253851151462693299067901370693619475869368477377168333621317090008365179005476843165688703418098403317690894635178257602547330314315024465033415775059355161482773481232129183397730051980452020558805027304539783356449981883788992722309659300672597267094945263464944513704459281199141540713849133812674321905481681937924333839079651081425561504011008979234781036948992345340580712967414688922344303008898687842489538080618991771451940766150108802772864018561849592636495083831447245938967254375188466027471776685926855150651152225840228842140332096148460570600168938298472400163817574175978633125739215926626940918935190474115744)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2139382853850480939254598358709,2060145019929677868381021689540,5665048144192231456496942237669166974855960347,362214185082654157320158958797917511944993967156942662,309521022099644417903712072,170160981271278016495393566037111691086,362054392782507314338017758552419642498980962118511113654874855251,303476393019532904718554964,2060182498991701489093278455637,766339125258518418349693129643087976816876020432394093,146230008974524626888741065815195408251,3496039392091609289092491401111,10884032354509186571883305230816346892091709338,27585225991437814779633170419177383,44193640864116020563946701751620187765165496903454770531063725,2965951231178857207330701551417265101587752686134480903794997751633896,2535598613918976145084122814441,199946243500981022989050874714838846686843316793887175795958037784825367287807]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 53266100026247020060069096932543871301183778801845326634046035705767131156837987429482097220313552561109366913361831169239669908717040348128995508505491068014265397440601061521884543497194322737007642228601932786089772841767348876816484424073887817672435586297445794684528057641603907900876390111008170010669754082483113121146828026564082847508643895310202854008658526270875522904670165924758049853265041401823222083464567896120760621606043922085666892225784182046593346584407828427655926188389732366350802881461636270951624506733854061168344079516954493527014978570932661667122955884550191757566809376719461113886780355707240146702269802680642711011611241175604471435099366941578260550647110960360219339454721217224560783182211816804661377869855416156650357583875795226403269286781851335920293864852522707005236035765967052595150992222057812561439810578146291195452307054480569208078247736676064266386027623149827231504329743126002090889649093023896385766927732245312032027836886779407100521555393667339850372211192035203644783893980909092556104030143747160806150869941475066267226151806078664472350344349049044223189853398544480904195205150788098239393468982121634540903076467393442917927103421562765327558377049031136571309202505917742537117988450718360359737428255494159243612327521439021851905301728935475734403261923525079648597021360778185930055177265601635531782043713394677783567252516090388742536817021313899940288919397393276475471814148166587654720139582424692315232864841888180720308882346660516586391797266025770251318615223324140875627832326359700493260683339390230040212352617517856544990619796420836837921341646232206896564123397741664271927462298620965193828406662970557187838149630488985493054552217224512817798447696811232526819044298338197788548390278038295013236560440759958863358543537174519992382154766573141960900543896065253481125178201545127180880821551934431049499031866713904472341254722454353200952540337604002546064259512840793441142348617260694035536200869084819265657902022632101795208685940225600826106691933015297229384187451158379397259557861178067186001038170704844890471893452170381929478452661371643494596242005164956863062422293157281015721186663751766118312104523987996288704109515864235970073858314961376821576033564713423875998306555885005770780754513278848380737290087363093181840262504222484399108656626938905553366241229077033111069663952858070695444353439895353461907626778793070413293500205331948478512521502209026516494565719149891915528933089160071825895446513824556046937237407043031024078015693671101083348739382509882414399971644489183027368137561280460688565376488674121029897431477947424340447904824553709097106772311947281311122027453434566394682010898722746208332598070927645775577019408664009465439366430296123077032796707016445569774148439624169424533395138467925615107869724371147998710)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [11419163081788395774153060869075326272239622148,23303348128206182263532490782428085545972175444043253976062081,1328619892881912108783016750123855933528197,5394731540928670808406364287146635164472465659260997654672,749686935647305097799355825167481288176432390367021774044455740892048618825350195491494877363,357097791624728984855647850132908435795252123403407598086999169323,302264220284781501362624812,34536322565478410049840,20771623931068611458121400266479922,357097791894511058868224297365990648716320504011533658321622063608,2727413941796985004544034788881217075001654110277556391876047434944963714579323391]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 51966240145353369160888684015855090504389718859520424575259988286736513660349240570470313538720152058690611385044372926164442441621705921612165940185199096606758307659521867531614445674209878535106732511606965238548250932711459326450282255822191597440614546671415269561079564763432628732511234336216182632384712908067792665782859294310925740820279522762514567283531127922289499541817637351303086803858798086295455692049963876864895513560688816677956543223260139897488104515968206044318092355850349537764489372991248767937248836606318841167513748022710462788093993480613630689960289964782082225580180002044347958582649670089522129421707337154702070498802719483944902792300363870176243158607050160484653691025972354681311322199760111029888365377118049150698179474857253667630754906861380575729394671371254054054275237602134177448783012385053827968727606619252749826468580923208602162799317389767270657118013498768031571521473681142646026497760352481613928843811994406962718110658983463580524827458982681978559400483854485927812269107354570019742600508365901232524608966431138380883964829601112639632724383564106021291669017312101484637046504913296080066161443637495300352176279335159440444125586714843116480300633845830358145954475865196712166294808431870351267585186780273642007142312455139375907603640721780679081789745663365465330100075921489989670216496692325066998351679633856243265325682095395630240720103017828720519441847857660211989931352863285525944613906155743926164742190291274410583124695664777478665258535512462453983611069215711496841375121397953874072595411753259272978360762316249433499293450331360376646066265819781920703874257188306571419801054231331665843439242940169867608171518287649253121440492239786890864605213987954266565133156804495523572687680163963900061409282755467305507007396903070887987122694714720946021395539414306785366296029428376215145228563638116002625646378211614537527115750478759182303033357402570953405687410268872495153524916378659380603320322452482638065190269865958017533501460683143733169796090731706566602633798872553594117438338398155290603876782850015598309880930062771405649197755223384008235321768488726893274009635066702274607304365865092094706058946149396082463606355012619364276440157477763461352130913254225362345965757595967807042619977158224486445013311383920500406156108584068951704361623849014553922553129971902970013604325602311250714595118309740542751708968029601440832897165880341163104258219933496845916251094219894383633957263393731898366120358376069869311776879132219136047576771132178034127935826663023888783837152110942351034178090402424390230182236640065073160449799539211649017844493119686103579190884812144258217100700100141259666261088366042896482161690740785349161237259626539256319516077415612228)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [5296651826313253921471430077409015376720866355441247115841,93547256490385645141558626007173070038988283763267,170161143213603510025399855116448652035,28883300220580402643788181124832076,347237080742026984982345909541678367601714796121217879,5321171754967108143205163629843420323658766181396184750959,5321171754967108143205163224175415163891936004611625901033,5321171760448675952608006958677245057432953870815653452790,5716199854366231010686892674717167508587419067014466398294110362950655]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2562195468633321121239920185126729307927148695944883662686722841942905982254713008506043836188620918197775983959088831803718075420045392229080552662448577001337784807091110868505788618354814406613814736443192922762901766597946963580633871152382974804780339747984886343406011052635955551516429673900103338246258221190872415453534891045320773254922727885848812735287561257525898329038414670116687719070407614319386862023266650178860530635470292754303182665922679808358378207575373606086040644141147781139704445224490594839309975867274683982807889812353244976155815977886128220625844235855962781722668316707009052926111144569850326877636293016146289437509880104244696680654905902640388793944943049896804692996940771903676314049102083005433701516012877534021721686138535841625984652428715030948053491115258107567688802137661434783915119548686002265475746418211752018164358140729831275375352598208517690025318114745392447305719326533500278703962623691027602316044000438787197969195428449453382300943099677017579466024025220722982017639214597358689186309213430625954304100656919641894155705759000702566774444802055369884482694685918285024304234294775025617892971702053919920044593028295607118647907140433309256842236787572024388224541385677917318407485821573193764236205814519276131754178389402671413963835229768625695077219169344136423550317592681835382014587423874836032129961011117025343893123446057839726670712352114394547880669681737959167754874135428609512171845634971546773610440493914293448024495985300481451976844759364583826450795040225979762483872748657812034021655386205039010590429099602401911579770228062968872914330730284185781288142238452659070390782237093259029282449038509235275215841084525065290871370227392657777939072733519124643271164599650531845525434526764704665437416331359139407368041896892298634388363917269213669555612808997041611505589872473822649456449085053599375555930009874042301144145729338683479595677502292921500569990501248678567564678935048424601494433290818592993672822558502603281159081742736983756510286645524256688350002599934866443344300474773624804061852919838420560964370680678289113275764902332961102595907901255818162868142102695588444535361816339484061975627742658891820088632365629792316635614613266288298708098160174525106281495132236479134090815586869775736286101805249163776835020035458394983481530692166307321751585970533189572151695297306517628320485962572527710848140918445444071871086856948225584951424757983160593658790763956456383647899068177483341635130612868052691205810867947527302463448675054827350207107659857383453341995250292467616947072573428476091368085447788795362403202668728408519050358958018536251738949795857044488652133936322867872353168059611649404891443647854273563442210552869922083597190699644)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [11419342833299028947884925535744638070156745760,42387338957766965940227772160849410096635547147480,2416721324433108794108999130335,309521022117447692461956321,85080896155065975563353879781588360419,93547256446837478030520227552928802510721870945517,3783299521305050712449117707502,362214185082616043700653892730646824367625062089678063,696982703574168031911230022007437956635890,2020556326851708494666918419699,205711373037807877245547312697087161307927240822297629931270757659,14136488665741667484916633139055413297850647246515873410577854543400459557,2535523661108599963620461927733,170161143540459576129487290346199014716,2925345112003573398449443396586944134622952700480437550113895953390980,18596480000437815926149,23964548510207384636189424474105467486583488118575421026654723283240541595,14813784162815633249059563111004907363543514451465290559350161030094985273178740415930,2476107382895281602809092234683,1916614522040920727313632339872769125572032,2476109800747425380368759020993,28041825482103433354691,128983229176759195554655577680254013733726623260110,2925345114414078544552544226786822207344434224051493640091904956882424,1608234531860372844906160611565552884846955169386913665266261266833353840294813183]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 21473373683880540358269290736850312258605401634874465482442811718926791818854746965803737084242640187991140951988536335916794266072378171184273670128281429563720833624115002933103161179323784435204481268421315867726474981952620575725189528602135625425213750485187161556795318798556081201683280974793649326770833693140717472031439729028346388001280204197734419617581468826479292059836915629882053219536737005332091949347906731597145310340062859342280701358911129929042844365505343567766212660965491548844954629287325080593882175063919345373586019407104536489571937973928163288946669449331925661606974989652571754678651023772238391268565765616360583278359340747659350943034669975234624189798254639027416570182444845900644010691141293608463270327718270956898812816426260357641457133610539254504642635899901576548338085457559243953415104106019720856275992965422924012238399372682130733213439213786853596183991500419118967715596747866018111217020592640030193378784564332679697440385579816191543634147232298730228360540388136314532937838728617939567699522873050031206680796069058837241164022537614382954617045328931529847998814312328250723339866212323413254590083894023231736076427778376850350232723322232864899358390599809888774367561523137480308859805705317586588262136982948919765911817831758491405838503210974638700618571206352026058811921848189544707211274674828471729762219423301351668176134338384774317584057367627383733598687820533716565910444942382348489994972434849225896277657476266226094562559016790940621920537208553914113290192110401601639017070752979924168011777001382154650344501524366197711606229145144838596212257207128504848252347304103821291337170043028115057921235726970881703105865057388999216709775268894753006726697974618428766955057530708715788733729295514841644867189708175593564872406876651217196664570324440242708836213491890376084803218052989000976260519729267401935332569181346443978028689174043634147584143360826796258295933008818097132537793062782570129669616540156664632648072447832274584188223333682250770053248695239953541609077383253352259089021076691772016418219220386043613776950477685216769378129329004376168440040243574183432930670482997878570142030297091185941950016135648577148790168114287703479681710125070519402526234470244317288578702634359047127272617328735845491311832512726643272082845341326377561303532490250748218866116825298615456439219485365381045669335649686912631975426945009863994585062244609854295007942965502394367888911637332174212274468419655518468145207073912006365719261033726936131160545401894321000564945994595756470702686300463476288855149196219409015219345189129928981852441956670795026562342391262438811148937320370847048557109002561542539647018753763945766926002906961954392807522800032239852116103080322246361921687091591752714876)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2535603468218554270909085998604,2535603468216824822681478061581,3763491271455481086040912354832,2844611070441867462300265228732835603958483180018980806298,362214185082616043700653892730646824367625062089678491,27586226269962689948646768565182192,691536855744993183652462577091359720234737,43591039049622931678523265314058182279406924192516875246297018,347237080429800217984690982621474133351577480023171007,23302955815341704186088116638871997486998824781191868315787243,1938474340153056685617284796918037033410543,2436561007091822159213948100593,1685187564510905166688062363343563882879215196976875171491959758053375]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2907447400213543309986789074508475565045925800376188402870162271527190638848813814141561596227921851713871616302705253717554261950366217925002163841070856505269357523130206348915912352802244060174878624573822893241293801233569837129103152601118750002762727136841739623558104646490837765979722461490250008571512519931979018368140044512075999972634856988384773071311152741550846296606595167096306285276510879201476314864410605941995218301052982152000777807627023719105935064110598760063535640968238493458314522611425975546652180846805364107407592085999355357945099826759405056236108655547574032018014362117149668871834648347255850612252226827248951682257758544251969601254758071658425912280368091136531716123282161188029090962525605060246610672628533114805707400686499362036273109754229966619039997042920674248652648424393874986704620072553515381621547508959579383325893242392697817768427142897155478440226126370107819424786632554995090564416103778505773392254653214379449803493961433746021887309638600984820508964616590797857487020031924275426742558370904636823539393751151018990404654346652954337165992826036937641983883683241419167458811641008000966156701527496060795761307245302279186900927090409419119457783319130008186178137034036400222470560903178406791736450855880375054895709130010058234503341017547323945961340266790874744579011441025799394590381139623450223700808851708182172346739089746800297791630212295929924115612876215598924087459665888344291195111609642687677877812861152683204680131227544520375580895374961788910118399246699863040743172564869209348284886007597007645767534706384557522942928183555496947837324677577188956829090676721498971892858922022991359020356812548636882724229823056045340416324142919295871317505709777462201787436207187863226499380071340575891967355003495131380714506050262453623945519003128123529319131031348415593695222896798552197400008221335221895357472624789222420171099739117823869165826753816858436424943259298822458671292697260418804021380387594762279519254261254771626604245589366261966268555886926455598708316382930865782950022446818473685189293954496359038571596754274854512826331577624677889848729629696269836323695942125846178088263129749738044204943979349069273139069393396889263060441957840225405585203197559277443407245927727375568467136484435988778023178405184553559726568783039174860804922733824755494353709762286631146613893800138573256726739543084889478545134528597889252191722210419055983738560110121965117684398043004772194257616114315227209151680787718252683490660701440784168541550982821104546786890913997841985107459418320859324850951609166413129064860297057467985318693243180865190663668991615940394335797532742898753837942572667232266633873077967963057644108190357188842441746710818339332727982354486394239962346526228975340078016089832429366727355893016203982594)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [170161468306616960515737064056525119497,11419342834629717435670828586998769538481217550,347237080608222513791162170692464058037882221123264569,347237080608233404821313561682657675574598990695686202,347237080608222513791648968336038431549754794687258684,42387338919653346597440794806108689874742061228093,347237080429800215326234991051642387453886968600125502,347247312190119599641221786369923495891230582481543231,529850251144315927503494877304963723254536217938812992,529852443396771923857872182832212797679065701837627457,565748749103905021320876923335271845520729917165330498,347237080742026984982751577540792029630321335061372995,347237080742026984982345860011987242824437930546880580,565748749103905021320876972861337373448798011136335944,529830886069215331451583693348644486323338884784775241,565751673489940224963438844299431036561629286873882701,529830884864860751203103164886436473885546132329914446,565748749103905021985734379476079758511873306677928015,4305953665045815376,3163444983153690278010172218318195053600567597028100726865,2972677039846907986,37783165745836175876179,21990050276291109511256,49017397430244399235316811779906591387449871902842793207455833,27156814112127991046234,34241048387993196060763,37966755861782257067693170168449473469001943340020718710743132,37966976633937457556415104122653945229275468153651623037689949,35557771199708418415481195538944986347150903228561179097096286,49618895952701558662967846652295248863501105087346554643341407,35758147930955189029878255389087913887641511368650467234209888,34682941583427567247457,37783183533699854131298,37783165730425295495267,17710892081741086613604,625317445856104764523072247970171228917296355263586684768413212773,421293362816406950878965105587099160282863455792861500230909223017,413470488450011326329348202,295005646213127108222673003,302267466641313578116735084,297431761831604795537121389,309521317301383885305700462,261150114426746624975331439,253896560373899528607064176,302808194273945840957937591675820140497497478290258240787827581041,51426333300910729009290527262710350030257711363060316493766770,625316843033649828589469525732352267428378845437209796921184673907,76332671507427885319028363566448269245318975060999621759393908,76332671507427885319028363566448269245318975060999621759393909,309521315283707463119888502,222465965307826231103479927,2416732202847041974098887893112,2139411868069124898237791002745,2535603467923406563660082733178,19960030464274294592935707227742331,2535598632217677814875058528380,30507051718885260993443738631725182,4044182901301721871492252991568060393266190463264554575749026253299839,28558890586300848794992708804337792,38873021591052384399918983675197166430235438534764984552063884926480736385,13805056556449323669157390317872298567932781546619172336475293912160985218,691534197289090753966764284203756547629187,84416120086058738238825998171775852676,85080409585238430661429841973366907014,696981374021653709053999154202508603056263,126291588978356365786490441421923311752,562767287548125419827020444898590755080334346819362953,374186806495674361202653729775080333908960415116877964,36963498553788339827690906027071267069544685496226747561205906,421281308524972178083667803309151668151941628055326498497782538419,49016220482647384166206662586258524691039094823601793935794391,625316843033649830050971163068572341073445645516773656837954396377,4090301396164705704361229639898,114094039259,111947931868,4144310971880983976766055511379263849025924915051828011230,32765308862096431931616,7552485262467530094207919084188073461560036814401401184481,222464193483615634893594851,3763566225299019050816625336551,2535582907033158461037272195305,2476158156303965974915583074539,5122633426544356691011715193843122109450200448577510999888767742042349,80427868191265313289900691250754904303,85080409585238431694609639687687659760,343778085363209758790587278495145935276854222157191431610373258702481814380785,1563843120333429476150829081006320515002468704670055428966516470767858,1563854642079599149932883722496570677068301930023345046292681690636531,2535598632218290407786259177716,170161468306616958448945092270352195832,10304424831359697510227923646308660,295005056259649692946293046,28558900509164714133658722028544340,2416681417779997295628741402973,347237080429800213996844686460206324091454843783405936,401528424301389753407390509810443233415415557343045066989292937586,295005647204031172940554613,2535523668783436281407173779830,2535528504485832034396907987319,170161143659307871615044882826491814264,401532843282931741149158641875710878430073473726641917462573146490,421274478891164511297833253066862087193724570712985851708756386174,84416120086069619604328332739973505409,93546988228031987800620073692713098422765258170754,2416744296533159259623604248963,33945450215193973842308,421292558341810332291707527745641144940843908324494997715062808967,6056952209849742026856130198180187656610044556302360961417,35274372417458049737098,84416120086069619604310258960319701387,21370721497930778817563846774955456723732013979563390580294838138553125627785099010446,525619979149712,20771663611648759716404789316116881,289640943792156122788100222476889966514812347574827885591145931156,288967807390610255246844317,2965798200058593469945273775554542415891180554974899022604666233086376,261155132878085723250516393,696982702843813118084871788540826799989167,46773226782772605764416787610702635094856084119986,86599681677824140808476148969511731709579281195445,127329684596434429764313630205748133672724253386446919656568577260303993354074107501240774,69998298404667303629524639689953859463941876080190772859122470246622363548389384037947851526377759194,207357681137702011604388925237592511445678734363692400615757111779,19797493857451737310724619433337316,3154649468298633397481915950374481326355996785457448424137837506650603,288967807336567064281801196,1897358339718086580049608908673472859491528717993525044193997907104828836781679090,28271170824149782247158630211980962242930215812010560875657570028928295414,189425375231147869802894231218145616378,309521022099574049157308924,5665020908974806133655800863245888267569750527]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2290310432103242910025951397247234183429152158363542319584683097780209604435394968907543659179901664872589005743142090460589605251228568766125734950703893314513932018582432739917538500653430792318162236985304349285716125646800054300536078983362681952164071148929798995633917221369555651163621779466075514307854489756731138664813551737623103810302987404340814384156467238029172554158791213071521423768308776357743223636318323113874074504871466062404575509901985040937414881514923650607550556084432465742804094515588735033960225572196396859076370605330162464923462696121202629553969448062890415618812038489544498829969684391184486844001170170438991554016050568120710341042898845650778303007226765213509713131526566500772410675138379670317049206129771598730376302899575605634618250338713970490621769350454929227425741826881760763808269463620383473633387082921054546122320012212249848530561176236004364558343157072812099641877197376627625860305952831438532217553904984160339515107972411372621850002157684280356177047226056293918029213885430266495041132382338555250040283061940827801328532230693305931982606246961792330351000644586673487502117324840649290404324428466735911449196793088702057344449345483921970706300330368773744222837694026820170453855546818359153466180560448921861042644169074645024177718110098150000128759422588912280280460607270143647119874651300927272692281559765126118924813425736708787549159271054249541031958697161766198120671523357307659571982989034190198658261821075618666192335652005126213351025782200417900426951310037001483353971712813680466853702613885808157269653439277678153701698090920021133178638276066154520789142863507738859324230585706828626970200812774858607548638226047995523631982180605321945204326910514328800700780622191960981068188104822393990703898185069040619162113819556297367783205956756344157960675600789249314631109656717872663845164519598445665266088872128686874870798335537096020258238055599156484825202836141182879666838119477658959785463193956456587145961293372367654685878952100655810376155472647546281599000859456817450166536713670271933633978399787567206458519173912505047431923328610142839695160400123957236271855601582719008013254496374114793084171442103112688782945727231497316910500178465482672039538824096617863867067024545932323101547580761939770772074993967895818814975745783073176371305363173515126504108720610521633303312649528810020259345421583419173570153379319464447369537768327604107273647159230194743216095008787220657055473824616649200799459694002060738287205640798190750828089800860907102642842543272499653612082883677821127319023865619561259564421288675638153114707933260559866474133584303801200596387818492173410118102739276059750310917359049839209628746193203749309759354037446192451635394715286112057442081248299013687896587459639947532999693136299381197814998027190555059637736247110332182771983375493208483792762206341519384223764129952103536153634953364356964798010662908312909103924163289653662271710852908358406628421279320619450872321567663887938885177875762899022107933643703010558761989617383215412749006785152141601037531961618976957397973327376975726255819297621539105092221138265068588364029651314803231645478043134881357440486795306604372407686917242028348685231452914925861470903333243660238905068334092242535977704)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [84415389731144911881186995716315832833,309513936550057976763146758,27585225986601373577245351622631943,2535569610030743232707168854536,231598094066981697836935979755982148093464196966888116966604468639845729886781,212293390874764855812441231038000588960983813669301365530593256022,46773717464511157096874855538794604062305685791544,2967258604197102856766742190423010566876295345466186589173,207356877178281309032122101756594985011630659134500799985609794551,2535603468217977810166983123960,20284717276227262248105092675822586,25312216935764506651873065411001049936446225367188899604128767]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 24140542399785767142342289705259615010410888980198763458361284141691380958761966320116197868037267167348992735870519536758196519975658942366672381544638490618146142204908365968589061089311491979911209465177855593172787391512413115663160909784717529651684151614729260543513463317368924705873264942279293114565107363232140224347047318054910671875413499586932231478569056605001447346459699862397905420525866611806421755158081999291191880287064432342966346833941223958325580456189699800244203296942232381811583431310335382600107424062202825021815777525808022371293589489159700388143366548617217293047210716833375634464694657177463225982431179855014699423231093473373794678992358155462776562861608622720655807800711910417540987864658404614350850300402964469883435019523122801045190276814628789136737116116461995865379120516240574301258549588586350059752358141135336051065776252367657107346838058546916466454800971318049063834047336028284365511590759096806911637585362273095658870230575072702707406927684833687781148696973667416295163091254468962892497049804148249517303280681691253882750095231805448480269046245851084455501433615148481798767319260168682199140060111005217982218873763855682870699715697636088588267181787794416361882709853883896485138554243613303428431949279461708744410389007906089848422797949153661881028224146169068437165922662985936235053305742410384730709377372943887803683754668121432458660936920913589014298028173609440201808283779619042258947444873632721660292151556749332338244246285327331586345077299785835519831935963990582160117514639326847962398114214032077412950321494368198421116404148565515361702684619670638392004132428547171469107781840887867188000347922351162327698040137676740216211514321212062955514200584924597843406249826297689875065596691161392340469434002753262079242710574853307562867888641142136445990935407879809052131991278964062212397739221373666707759305786589125953471743766912945382958771590106517460064242775438271577308557005335460131762534673109635494089515619898408449895268510412427384984882280868770025457523475676521481937833705644833845872371544672687398810947925220291668370513311165749882546798588793502043951425810219834424769454603860547368643965258066523026994483801560317222852134601384276618955691823774839720374201030784371009997353566783924578693481191547202966969091047777831463751650339073950534334447819884333392173105845498788789318009440590420993530073239962697256649583643878155689743868750264774954327747800931358516789191322555401443664165360223866539630957867305454885556867097839253746127731770479865363026512448334530525543107639272699113729752211382160876381913952901206013397712472274463089944279960117011366268805955611249399641994394902803158189545979446844509539778308845448601718528546955968864186354974362413635342816511684)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [170161143659300617172629675346991473817,139217710176162715795330746112593609479964561401047,3065338318812519743701676400160630354627894649285937128839,1897358339497230710123378955096970012743988135539224176810923523424743934121928191]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 40293056834447225450688324779492141999203383765960043992519219387437245105314360087569547286979330360407109086163330739116013933305417097895822072146290041853022646852312598509722314592949661764682406149059212396935725552970614430451631671044086041794189287439294029103345702482488707347822655091476510909685896918451788813814524168392792208961424426470325033414395393355457793579082729655978020640370050676848788685473995003105339191769765908692785077109817328926604690879694393438467430790451141142027935699403780816469798181129236988408186464047960971234457139337535958600982029178624964225559407069589688950877788486971431151653148016749538605098437052464634961575360739615766875527256783436485191019568193760056106116986864739296061960818166603999641210088393988494775494791850789640432599813528751769248447555052004439654920570840832899440409968601709935866514049285261476467196024508316294777818855805344035394000795473829884412394361683654505956949600094006029206104362285925695808172215869401421565347776470320733155180620871409282099170270356135050171922669850808065779813514595344034806775847679576878032524632392963966625715506517549419107970426941214185752037564905451891140355032132409480824174052381248208033593694639945421014368012850489227321329777804674586713864938192468241600574677184532068442271078905318595751369078180048726538879373256104123408837072135037256314750595231629440588896515322934685846679252257429226289510130166989093835573969815649403045567584541208871806150493347656131877076937777118206692450942069195472321285485946527482338995137372343355874656636403679750958858517487588392811014411288636608346792059514029586015902730478198539850474488197627847375129138518462380733413892768804843832289100959366496394429641752736851491110527795299379808125309497629359008144606491391958456765333631325357883215984471330270430644648613621815287825742241032084384338395594108510767464842711081714983613251766621014430347635854634241089999594203228583905131675777196219560030747710920383752435756213962449840181666428331894249632673389881046380940495566590386827490485522444429075430094093096050960686132861166731188695876792143804437920305375156906262300217421231235861966455620101778223888362815453451949399435880467249805526930797125272083523796704913090311538016373138865736578473366311154544889010989792726148070556721609610193337428753204467960806120692314867137370738031512237414822308708907717757633042554904869226332174216644506250610786026652217058303819707378735179213637496260855122924119265935017670069859333965188149229469108608683298698264918110690858797461685617511652025428766364760225830464246693744620601896969974632869004434574530401632933209284206451646542614608719433593488037160027577342411104227222020043351508784101314637454942506964)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [347237080742026984982345860011987390416404918732776966,766290157771864082525608625750353776456787414183241567,374186806495630800406578429350567637679336584093296614,295005055827251350549719020,5709622410006421602101658200946478297626863597,121358284227432212957738541933873250195589009980730096110611395144613776669197517779003390,27585225991437814779633156191610879]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 925196430838454408626222969256875246834025374614180912038866560711957815055974724414427534029608151029437813964990968782757692326169738618551412357846043101798238353245181422359878826949573158419876245949505377142821098317596232126203814210147096197084627437523388535082739499375118576853751860785448269964186104420357873335655499105782388545976367397801522714859105270079475390908050875329404340401551178431660074919845224106271913091752999388571196618271303668140207231870884431304032650520013563976179075733097111840690746722763259855384558837117476920134068699768982160288380745093723535259429907460900938553869263133463863330073293202325758102191727499039871666647231656436569212180490223426069435382405678600317187204828590095436400140464304742439588295289773236500327165441293923738590678106939138267734078710711303493538641168592720283983679767957504907730856646869719224047675120652082339538044084791109790160369920257165202387220509367342527134361888375780379019976791082549031929689553334252044355503523856624516043820422121005602304198864419260495869678697151055141522122051163543118354896002477908422821540745224177022138899918864979310674241049060921610385397624766194226134577392474520896811166518027255114980640078836696049402415566748224315481342199065271122998749010816410959735035764927190089039354036762127349180850808950403074650418712546732245939166018239164266467072597462453017497738185102534099167875804968285377524169786342504844344258270220445647463671648280234520818566719042605559622399838832549014787993504635761602471527765117613751207112318301061860644906777006823899611288592198703109759568305112121161804973889126694514077877451848670408457847158904717471154704640274310292611626072576071129851277193510447996740330804277688207139188779280830123650037914573429236601227699578505012783302261973148698579669089302119933504407732213090726519389245719601279198787492092192277473767313381916282497700719810368644655497047865986737469481553173808967440020135061790313867041855076580118972225746637875469268380814836126684304247111293747158969835210088921322458981318525679055406371091637944671618368113098066968616373982007896582618301587064354039710274173523805579912023300281483917973587026401190859230661153833116662756914145897596128175115081982372160919650078927338969520345462889704743775317582925299063562748351498486507422414363966734817310253959645640697363247507298046902874614714370881683637486168280306713425666400588805917662967279949259216729446031122542048555937670835082393515331993180673192434460576785158044941367910131781680969649840377364274208934418801469288801803848249344070067618923251648518568786030304351685774259413980177280027834313015472008198774947491616491075226111174791185332)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [42387338919653346435112175199184647417853091440680,274495480114227357156723864676680788169,227305209928726561501767950,347241100808199056923162207680693087553005497107016038,2139382853850444941245515852150,5709671412660369955031890277224744621766273405,2198811229291168968606778943883,6277475922193176432749815506752607899299941846389436377581,1363683448752996794759114706867946473496678210073989611951989575463047214647142906,160132884860190324610124622421256503957695665408569194856475915902349123709439]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1208570280971221620244150150471441070482639537453192927792921980344579347605946806152419552287528617606531362137312410590307192785594242287675201306140835496352920600420831633873484549959686192572462800692862156659274964702087249700080632394309351450728037895052420284560580439029895772628232108428968964825375170375852955749368379620823429641920240479171212259911578231088378906788834500563725467515053055873354431623456620430749322056057725470045621841611446893578101349797591628834823791056077762161247451865694594584647093169115636406221194619584934693269153245778226564869207184729536694522695120559401885205408452889630846913572406636183391793161002641844319655123294133380386260212245162813912397342938181414970497989926244555462449781729516637381140259946655592544908878004376502203209839471864512135846373538823874203769863441973207446712406250304799490554244655401288904540955856466595768681127268317926963016422741271492674706138598550613330079338969131601344492245370011446599196986395709216211720376961042031948499471025049932823221893045312210893614839685547868133097296299160193708519850135672184357742987245281955720104190997907806304930145060957435032770249130200159235779072067703972548623124046895169465839590006755478468442942260473020796889812314106906967962389811295457563699965947636336225000078436271259412727537129298059913883690277088697922773483718110168696566104033444335105781322419205575337434806875142613157746469101818398588153567088383399439995163324898544097617168336366016533284224653128208992595418393542531422858452937293219959019514738651069208924099694449209221630738935783525574825470608795552165709343415422843226778634516945642659332817700634484198205395327577042039049865885176736886399602430985215974127853453852126054864393944650404616078184869443686316204840036673468856556155638420002822780391345722532291509527873941826681330146752216343536055811469315990401076300412915379339685832060782089558225150018459454024257829470344019393814275755511198322580305030871038045693288801813584329250337986905417383530704097785554357532103738935879033189834605694485575897212133326588806555359185605964218107984477678819581085277127309832709376921589542160791289645538608585598774856654095727898308122705998458012117571634079160719275273443912712439535867278596766281421576733859568976255807468304785316506402030845990864949423463586866243938295404514516035071569008007097056624016487831071547943837902004957845861282196480357285815864269420501792412681617803706153414975441957366526420102100075095765986879950230986183580193380635857303197284971015143642806899379583128929484970128078512454236084548294884440926668961931384785966171431007662927623134050648647891600600593959945325489989254082132256345793255943507956592540594515897893479777370)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [84416120135610191504258042232677886507,42387338957766965940227766114744554483194400008948,355465947585695143753043786096380973200154508907635290276318341882,261158969836807070031833852,162180744805114668380779995450946644736,2198845085706867772596064840453,253896265442083553451731718,2198847497065253061516075756295,1363683448752929388307817105961403709631321364368014290345566387315730556033100569,23965343836862592776503853134332091784308384038342289954877528731960929083,27156273680172707113902,10385792183277985207191637309320122,13174664695693995961621347499332813868261081794502703100608626751986977734687541357522,196324096752026508553458830779946001137475083565634743953726291213319284124659,1181595974134169868334433565066198684298239]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 33399640308958662200355856514584135346812511968160080251600964436010128852922058360448513022724612670271680774383872906928581659303663799376719962570108559933208514271542615002750843582185503946416210612313631115190192814731353463035700084093671346138345254375061350447711209478639842810156062933093768105839134140560563308577623846314708625125730416287134916943135450110481453059119232324346011535330255185075269332303289930614803279575005230436147330792291195866427477299062091476299103959571464038285656289366773944394569049165230514319513931060874159113396664315661943736118318601095195325961842048516453356100597771585481172070361857185787358401479745859780203053677315638200634009283512956374679294432523514703161271981808559185733694417386852767830986356866079392522200120967411617689362576395183121473478490135017978155146059466171543380437766037365515796682467007044759171421487917322637416025220553148316401350775451528314263841846015018524766671468364014006484586922417196139033123914969165039618375859488021399523894640239416139655114287795658910829943941975392146130708895337596553643128796625416772461909312979616168652329396434474036267542996936250275810488254288360232800326107853567851116662813167088225860472503580018964501909945623739841380040267660370483817742566258128784822722973906722092053022699562492993564757660510567963530859136495365947893576521044844831678246604107510344432052631366804920547404971643410064279346233199324729587721283076389406676140429043529870657473826909011731207207607999875776103901209330719334490843263566102397144418762837618819272886795214087116791483742910995911149992508405925214319391014863169693156402594207980729623423232302308472298613103474454736224334750560132524511143216793594306753219854975941499644447891346450620223716745639356534529461332289169100421634885164473753832015095703384095176227525651524282512752719171120393806804338973909900139680563098152487958607111514161773661391835840992520219009590165898164743787508311873296316800150432216412600742692481984077499853375823564097941191291129545305656517979793753592466057366969165906149012315189885816214350278348071784526041674863941987685547358668234332804107532573297421960084134050867458046149897841005102833618042979753642667851495736652027627009232811240330957385357824149602626760259494610709666392331453346983412341564214804175935433693522794990703178434566736201825132434800365271081392380823060778134697645480460495600393908925007517911590676332931454243680195631543649563643840904928743063651995148770567982399513100217226862710359221919858853881406522885586685714474051542206475897876515627955094444764159848205140336745728147960409905922968244366498646520994709932131164435250990235331348419626105441209906782218504059834552315549634925574729277508392861244611757768117720860488076142631009102753343257303615849937)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2139382852078620761446905834515,1822429098544362923278727670981,696962762476675882247957647502127163010247,696981374021653709053999172216907112541486,4512014109389785021520765215769201814293580421273059781939,2198811232538048215144958815664,148226447592084869775325148184008682929,44215598764967778772052471093866680553251805523378,1214271058674002740981753396306890189204916,152875986842733642463559714347994869176,1852887850040860204067251260955848972750365779783349811472511553752922207065140669,3040818394178731655926264564675832002466456289382903246282,421292557140354782533289665482892392900987592251766753040542494166,127329927430034200938043133074530939402036133500692144544853362489488081747705466097692131,309521022099433293952216548,2416743087607916202506977439205,9317947077464735144266314569994447506900717089773091745256,25111251540645275509554550307722990418753467532241359738170864,20041041218137597158871465703992823,703364064037894652661317150297138143363492148144870145397455951397956686611199173542724340325157576044031]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 356776920497529091052808866638198257464453944863691898750226283483472812261837028329290264533113178411917293681265474477293924410866574242241653462804130893061849981595871952070572672006004324453235007837916444133975937795263000241724049972971711805538497020907243688450711821180216007751273444428620474065096830545917352592597426740131337629908358422709826953975022604296964601522018098298665660653055896799569855510992473398197348166978045987747532260112800811857488882325370070438290637404469590274833291677881962151151882349272802245289433153389028935458061950541986933368838634391232576513523903435748073496413680925770747855862620932745079086319687164142144087608235362650663157942055515030484450196042662503779381331313983686569506785303528702261780179904543063642013714882404022663764776851200717562324054109555019025581318105789242966927104196124962806016204014023125848156465162342135512589264785000033804087274951137771323371486851769466323463324129422887110886702323933706975778646709763278581585668434457358950397665002875022468090942924055825719181639368409748548266211380819253980337871398663769642307060763391656620845475266697745335744585126241411549724020401366906930050840513944776775951271473298217331734912322488076060756873489006857423408286280761363506254791585579455095075630078220107125374871709517502744294106492759993847668247874577867132842958804846007427339137091285135918493633808485622293590416840112697814728676149664188317663556210878854061430912350142405640995945218977025984260917060620545821033166759115426493930792562253544494808027585470400977884126042593376323014622167849987794742703261377548128289123492564534482704732929578822423194041761909512566491076302619859551158591867566495282408470531726416062129857175194034766317333717315713689756325083173041811516758662266093056653759722821288830973182151484582256519612684533949454128212558807345978266392245802785228127766768212938513665885878115340095695395779901913022296593443412588475431712734730761550243047353685080052267590709958638796148013156946348019512854937617116065026178059490959702167364620469211886582225249914573493531986412452422603851592393705478246658865265683286457454107358259773724576938261724276176225745766226810768691518911401850847736978621355785212422907945854651895140255010596486635984366000477300639519415903509844069117204979029732610938919901241214626233648739117924467314210586586064035927588378457324828128369311821244689391043870925727502484886021694963643721745747462867083192281027574307144070711298626498531995690515794419482957304392154271764037292653984650969790451901681179718353875514387169061943732877607920045648599602662360960353580248960765951853449308090547250042330710610834811380693879616512439485190714214520127458590117949581891645049730325460212321762005495680781564689972756618121360252362574365104)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2139382849865011472601759641339,347241100808248057583998822819431813496475671729467139,347241100808160943304062809618582166877870970636529416,25714123104290225044515736929553531210804646694693612238303083,6277448976487578280208381993343236975756867140481284501440,20284727295819214663316008589946817,3464754686803361344525336992752115277794592868050549505123315955724287]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 447851000293011961410854705199221107628682563263904498823345597004828975181586314385774624142580916143811451919051003281182858044803591886341308169973221260643579451572840970407825086603800490134812687937218572064015645101135536774939285183491266498935580606720849080111411025921060758909578524404255784148644449088373934649835670848199266726358013414395507369502300606992464014584493838319930499945601703456971907689852132930403873173990858122028691536869147199053241988609839152934184986095661875630417654335346490129422064375741161117773363447490430694249419133422360508091077881261502303856555023836010992415901652516725312776928782481976620658403984423511148157099067865571047804915035475188309453762597775581730071989375822779947776585578943622559514227785080679207900277048872092505602204812693634846381751657275380984200754244308285924095420118212638427429505896546649132045863046430439817078608531937713149995510630956889868931585201930695671456159637360848217863671117955947588105253964661282605376776497081140830462249682651869362616239520771212331698716614868574310993660696810773621191958524418492296068034956816287639781637892497183335578924469645191521008147799652832811203690058548228299353043144394538560023535605871760701653264778835253839665190300531101955381949958038368531897945564648316945055592850693690148316172582407213585920451279990023582320334772376243786483678287022106128835802780379388258699636191029353362759471905045780738932634586797426781322364271991632236229258185596116902432963791360774285773645151052623214506431021075275993875826759302332147228997483579627260061595347701902465499131034944677218193911531774254448295027133621982736904399200431690165119654525095592127921455918887819890082342497662892548692323858384691914158001487433791405868060708833173086866726231258870696254279386056237756719323560831416673852174927860252788201418682437680339670687058097114512660794902185321111997735735399223425863451041201768847972592639595993874186338586637197261947030564211606889727511346269139197037578782667913502677268829042468288221881689788755659218606004206707439345603204141543651869734792773059569740099771405833577721439644090626333658376110324390889094266384271780091758084996568638079562224873342341793628416175026835584184819115692469656397612447216584214595911128086348510230021147948425626250224772995786059938844294946153793356625913962538942701898545215361232804521510535788571529271009712445920737269779503851277897035404028939287013924193861561593378441434423181091444686755135513166743436710282457004925219175845975801752398554136033115235056797329496271725182669129445970537039414558296439602984092134352741689133705534699959534989694206305513541581388948113966140831107699589728)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [42387829688496208899372203624240420844221650628678,1393962748367885430362649093452349230248007,170158709265010602108694607722730975307,42387338941433412328022719868502573326469525860465,422919983350322184509410424562753853403316331961965046293648830665,28383270394294341337899719932767615232531711076186662903106450929024692451,42387428275082635348155655981311513173714542981392,2535598631334360073257547165971,162180744597126237475716571027415822616,25111251543637699219872651811178378722656892684564315773268328,2416724943979443842336330510732,401528825839684509106385681431589329530486153933400719520147108345,170161468306621801532326334147916165626,1393962748367944797076674766992053900308991]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 8419615679084228886471993426672477130575108080412762084522589377019493854843765205254590642403411486095351517453272210276007505047060504832677683875847512614462039516590397857826315028927443354382458199921232626392273865215886672687071383769394346374196387441858479209388118037425390928088327952061712525845303286497432279812274247552048028580588525430190778810462207069558579096793425177412577490958265247848597636532611790563561624867558455793262684191673726672580090903599347806715709966817227074248189520045523599250933329167648341705742594049840015509485571829401942594533515357302607298295925575404497118338761973426583303456660088827144177268306214894516032287734816516188754715633024219799936468946345795099619038703506494704075820230151740510004139988252266059951622072871260454577005541236706235886632964448315228154193526779289586816869407063822724772109381256084837756549432894099623965889634168329302913448844152493491602472432524008928656088856139919773516874447154194395939929410125961206025900054282656800449712327583548664282209126044022965755077739965400545191014321118070918764587143628169203780319268494402826554434084316420873108614598175657209501448948421478060360702295747615460253217250104461429007821904616425934677454137070957342918805956678334319445306781667656033529764007776116081494912368757805298891620884401800781123625430520068742994396806597874947967409721751530897881920045002788602091003082365180937675292837273903829619420437556996915976496558184642423823962514134945765531853984400418194364514864896879023298125596665426322857206793651119153899655639848651758189999213389645295448175848756154013505634617289103952503111249400661384333077801069715803726221065093772479473444632646725607055445099444924737102648786752379930816772222997794069075916776582758783873756071640790582990423643994530403948309843609051827733249403536724869908411947209176320481983333433756464012486163121721713010502224939125252638714023746961447668291629607118254829359626109424907157242389022223566443646552846915836176126151262877221204361222987992262961896250056735710149368217408578084788013693777739230165113253998061180319430621572318466038175561064924606198549932620785528110311912720888617410110132623873664682296757836649568309466246516742911084905202813235214348006146057361202723925645584584410731989602081675543608771055097540531873544048954089706463986944738423029379959187197966978098622172978029354836801096859943089164598462095601357268268715360037933172124710366707723266022771996265689194694073130385530181949443969348184381197134591554867343180523901484067523094313936368747674145653117702734247827635281228492539365826779178320765184986938210680438418959876969160098484329701622223841955191581700289220400524129731038170667937479517953290295964371199301978474684856008)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1285061755993324646542841401210416639013386,27155769131878906229265,42387338919653346435112175199037073465263415030725,1822441187802325005536764654552,25111349680226651745521481748996284436246922369278005683090429,124235846718581039242625381554683741952493461599231]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 47637199530556623840483934082995847746735503847970322345867220536657212448671889475985147131741899783214335901502809220930796930756313762543282345692986412950435695938620182533538020123824866019382233105659663089502242684421611218321006169938256005143844209889110275931013648048161879093803271972720647801418690326564374154098529430560772275946735047489283469114983444371796911118472661638116547217001292052697922446547298709316953081653113061942442559532037343355526183813610759520361608820630382035109843985103767206392622792684417048031927198417300035833459481472628683605478280313591447598405947465544755008675266403305052818968903925808191351356168953143785846563013561528998996818917257008147328043239626800600828768297221667687601809180522981533479604230163249813483250914399656838935331566180405157430642888908885821592595997585752770011248742739886938640576242120085051419614099158903728101517336986278225875497174031104400712567377938599064996486346371681670123980418649704189125456735163927890731669300973478596492563356096879605071537264862186949899368141462914597096838513868101757172912172391747793624479388450554780304682923816460742365874644046353208073277232763315706244813924387986218031574509705926662678040430611382553951861142282176273715879788297936064450768348485111692254892207372497540969435586881827009031997482438326052011373055738270147262512803477640601033348541376340038177806727343294075459138759404364559257652702444035768828462044210168032865619239342271450179079553522161492814741801570494564737990335156152663610517100911014878192747131083159842659208587098435373465239890033110827904269044542189236391626532618105657207809327286370964463782447829227476222378657388419018889453261109173147972743320976546769619150511596763630295334932308271832842782816685273706403917688763774230823329897442602719693077153566086701755535361144560407086276892161290707890629786688936752446306754786931230005231052031857037598824567665604544737317419012033199793003159721808719108327074164603995442381554049123134644877401332334921445021193836266603155709059148865113260742009180063610029374467914422688519212637438273788300981321604973405255669357621452016810480444813478882611814691372619638258449645935842074967096217760529727924597936644528450319178656368453900484761386987069459879279931561912202101361815964011361009250896430088898332861096729620062039846175133815914784864131882140396623994701269140071853246778817276899108647337492438336817403122625350093989403943253402807157142243631992679459508209341322434085268618944970463022835957965327129773368434369841204255045453091980377715520714957063584223648262226311472854377443950689709225545882031953675755450680199823911267084489824524131575919367136068582595388599060092574205663331774407122182838854665792)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [362214185261174453783689379247880847120650093667218490,45677100402298681690256155926582945558509228586230,3776428233723279514796003528300523804412057994388299773264,30936671742145632019705308963386093357585666361887079346140549,15745594767906829632299310219251909015301977483,64804111832298850683738683389902736463161263763309573180805279460871582483275035554057912558253438371,115804900401950560788833681094849673161753553312057962292966771522047408534963,362041939110755991111833487929693548585860198556901761426573686266,93547078024536353186688645182822237713965003863551]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 26883806256181003899837549133050698246587368691016236361089627024504410503774007163674983362573340566792602924644981633839419282207957791761730228623117477851895377304908075834647788088345210255715539191303507465635391867527031240418785979790970146248529352682429978956165696866505220712534115790402971810966660626148658730635326353773971863967757315857155262504338061658579783918927745990266125968739615493157642950297173436718558095893115552014592294747173549407292614197628688215239405428677082618126318637790916141944252734071362099684728003882224371151590789223103868285264984978393570681410994202308395761278225033433885507232405504513859220195710653538487137659364489410928818141997532487617435198768740610406961256258103920899512325243703710337448411921564931240605317829689626922522654276691827379077663509533796648784253989326208258842616951336900562178490974692378143856027025848692230093961030196139465173761447179248952208254486570116051471300008787344966876286637370656417554990190403548694960896440019989153669630296109485523307390171298410948993251512554508186307243319257886497074979132628881999128071130110730426449024228378314481560967579213044859917433042950996325332224682610102551775674834541274520734436477775137607504665515055547717288846976122626207084214515049820484307637893801625828876105827736399480925176910565174550009956797472654137328103964056253690139736410257964579493304070362552253403990391747364470417493808292138396426709219277049558865190608119573215116249595715982580786802505434985184165663032073647317389547458373661557846775348611058077111743408015792174316483818981497781670540360246925814528940728622029764934481481511463370494531082087118494737251478098137415427357756977836499400387579296895551396826105804204386635053573650213918530912941287183392827916754396447622368772879307709135964669449482018875270600759064872786009656584262657426788435554723119179586871916617446035754398501003569023221545291233052683942593001536608576189151897789213292338035624347312582727756242541749642742830832237195346645403326190362496769953477883555766918697457920674485893307576259649877712749231055266273865711447749741953251309877483273855958689314536423465451750215827600447642849644033182851973196482303045713053488590546510503184615906380163588217494854220396681168836293547147331549052086326870315360907293868826745957424440602033071005308756157564937506654367779476026489237237414991405079173304651459432996478125244133557665589992481433409814455582040138465489568088551999756109922843965442021519274667622726529671638628040104102304212418519386385887747547716554300684355962224067240515804968479937616556324477916047008211670884042150217650691951450588167603721307210953398012804768225783769821815824911152708367674052095312821269943713155348)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [43850223355635053042501549885687591783939312908207,46407851220964133149357998342941087068337194858464,42387338919653346921959342418430543030058425186275,51523106951622293363070895257448077637132958758892,4587418354303779719567067703372060798096376398784400957387942985454646162315174359608233827447717967431923711]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1394071442036869211277180539437265270823184196883917767750143048064621253029261937488614813117399226425058828940303370585312914336746741796025406871960593523451641054709318294139329029175426039428417630283740148902873734612043682680066204870895644904859911819755285344250324151207208521268266931657367812586445744269761308928654523206157673268856750514968663571099701967567823406455675989752103690929287956794629842027722931322458343337908696304076948940694442652913740376748074308384185604409310875622195027575412772611915899215066283896882669083622412999125674280635096524547762604325327472699648750625000376802727554130712124736421881787052905145004796687635201104211868565433525146613087701783018577288672459695736051635709786963069935900164628116978810992527703242737251008733287383001397818525860142654983714331193857207806198218529568296380868503999682829542062116281977370661388094428948746158957047434016396746449194512459557589577413760811894128841940083963929348174207762057125245387455001053772512451548321368741203538065265306202363421320284271987004949097222011035944522135648145100318622281166888877498507994080106762471400414610885684191830690688103736203450887053569159903527337118360349289125278679809422150048070073213617132501023947055441871156070323017153127431014375974332273883424148442696500246514233087361445921954333640811267347773299788136885552840999069539655858959804613024284285495609406806324625562386153905950484969788576022389901918437259351943541885154590538110081264201572568720575200713191922996053287868579204988749195718647456359800803099181146996554083060461566248086537466056515724613450112159894586919490698607376700060056747421334291486659809329857801612527600301036526395071541098768496446102206769208342263926760214996976640770397311504813600364920421963471277919069622088724377737991240377844041440366400529122710886383205059359403109648402274621597648813845366792750018292960749737764507579509739684985827633943266609317851268791637294120415158416365223254855228380472678927958429384595068797617883614994852449513019678284415875169057521555420196912651313881139537518398773632575333821224675525993364501602967831859790344799637399527304927669187545409963890821744012649171021896187021700219111862214581439263750011339994126231791196565237185451885558327206404578939734629549063332471460850096745213201162288124909179221969391541537643230606189248650875592133864177612839216184704776766147889956800197746868542827683627792502114491253714168423427257021283567310096917703093317390453047874647399750380874680394097178848498131485804919661922783604596990582276753367066928982309394769826456207129239595261504254886696765347442012935507733854564006714562527545617877902780625258603824065750398646801854666697086004580449734659797711104797386320745881319625)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [631620569820006883667590844599252279294315]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 364 s52 30720 (Replay.Compact.unpack 364 30720 2176518307167551814752080534046204177235996263279977615989779781830013461537582926913686987788845469195989398712926463930428862876533779443356406469880648268296759707742966524740395075819037732661004665203320112016529032360641632503370056951637454978441246233386132142340529304952680859579572150152976508696653031786365810563314108286046256864100358735374820834540734318794663689560405700262544930101569650384365438764478958114198987364145017409045335022799497762842409228888888370575175880601353188644246190330262493491356930514267043666449587235082680736234296875268838756991690705620048696400460984308407862645994568337164462540576301364908373521446930209190487928220334792484870615443101509594139728705831661082241751369664811993814608940635172273180641997608169797211370672897486691939721433811937308280493453047068223624608515907943960127510103559345435727751764026171880894009578166370362308751124347504742905746171762736639499570024256785424550663526344411983797058159311558390260732788843923065530317360138769940570606756531459602994019652040747729306381662864558443485190027486979510692073663163086141064685566653990505663045676699814206604982463964032525411938631337873237399551790332491729721649964765393379383053023319526470578411476725349322767527338903515466687275246938287885226600721518433856943281357176039291939363685230844787310400167755506847226644881432365743300445547686395345633402650341692848639119279300242280270086080819102490332368834746397889713636942838841276063101790345637915769362131985674199859190572606514951104361885102401438073593380493735803838704668988133590977561220384040303646412309670616580936455984969627106324323853727923749287120105202055583360177670622826675751902234461160229396587116346821992153487904619193151674872674804057605913786371511307093073846074062502322101434124612517208056217717148643912764697813822412191020243177998663719183859577953199748280319467710154796108461758452316449331298009959821917742118486746814090714700478935611340795688704171693614652251773362138520355624)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 83076749775242868446427499518492704 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 31083
  rw [show get s53 31083 = 83076749775242868446427499518492704 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have bit4 : assign z 2 = true := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (83076749775242868446427499518492704 : Nat).testBit i → i=5 ∨ i=18 ∨ i=20 ∨ i=30 ∨ i=40 ∨ i=47 ∨ i=54 ∨ i=57 ∨ i=85 ∨ i=116 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (83076749775242868446427499518492704 : Nat) < 2^k := lt_of_lt_of_le (show (83076749775242868446427499518492704 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (83076749775242868446427499518492704 : Nat).testBit i.val → i.val=5 ∨ i.val=18 ∨ i.val=20 ∨ i.val=30 ∨ i.val=40 ∨ i.val=47 ∨ i.val=54 ∨ i.val=57 ∨ i.val=85 ∨ i.val=116 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
