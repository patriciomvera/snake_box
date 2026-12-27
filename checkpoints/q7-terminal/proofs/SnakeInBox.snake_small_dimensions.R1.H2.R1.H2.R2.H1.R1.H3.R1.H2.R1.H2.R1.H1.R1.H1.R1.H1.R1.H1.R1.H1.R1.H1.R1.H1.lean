import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,310099059052551,327691245096968,362875617185801,433244361363466,327692318838795,362876690927628,433245435105293,362878838411278,433247582588943,433251877556240,332092513292305,340888606314514,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,2911758290802637288882579902489,46981746714,49129230363,62014132252,49129426973,62014328862,278079800105610851337310239,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,402469310664760,420062570451001,28725121082,28725579835,3268289863133344099724308058172,55572860989,58794086462,63089053759,58794152000,63089119297,63089512514,282920816622902522117689411,178141555494980,239715280654405,204529834561606,239714206650439,239718501879880,459650896138313,486040249208906,521224621297739,459650894303308,486039175204941,450852653797454,521227842523215,486039173369936,521223545458769,178142092431442,208928955142227,244113327231060,244112790098005,244117085327446,459651433074775,490438295785560,525622667874393,459651431239770,490437758652507,455251237245020,525626425970781,490437756817502,525622128906335,208932176760928,490441517404257,486042931925090,490440978436195,244119233466468,226525972762725,261713567125606,244119232548967,512434434576488,525629111111785,543221297156202,512434433658987,525628573192300,543220759236717,244120844341358,244120305373295,525630184984688,521231601340529,521231599505522,525629647851635,525629646016628,31947657333,33021399158,31409672311,31408623736,33021464697,31947067514,31946543227,31945494652,33020809341,33020285054,33019236479,26577834112,26576785537,22281818242,3664450022650534889795930886275,66311590020,67385331845,65774129286,65773604999,65772556424,67385397385,66311000202,66310475915,66309427340,67384742029,67384217742,67383169167,60941766800,60940718225,56645750930,302267762492004626020765843,274910391472276,266113224183957,266113223659670,266113222611095,274909317206168,274909316681881,274909315633306,257312835670171,257312834621596,257308539654301,556419732115614,547622564827295,547622564303008,547622563254433,556418657849506,556418657325219,556418656276644,538822176313509,538822175264934,538817880297639,279308438048936,266113761120425,266113760596138,266113759547563,279307900129452,279307899080877,560817778692270,547623101763759,547623101239472,547623100190897,560817241297074,560817240772787,560817239724212,543220759761077,543216463745206,279309511921847,274910928015544,274910927491257,274910926442682,279308974526651,279308974002364,279308972953789,560818852565182,556420268658879,556420268134592,556420267086017,560818315169986,560818314645699,560818313597124,552017925607621,3723878398533908750322635641031,295011697808224143180173520,398064284766422,398065358508252,19797929666750622442888318721102048,468440545136870,30506893365331175986269552153202922,2416735833167861125340178551020,454574999821002989960433902,468433028944116,3763492480381300689685440237813,27585315141255268490995351576252662,36011917996005155180794,28883389355891336869634975299932411,345287726633217,111413072130,102286266627,36750057930947762262279,102285611273,468434102685967,111950074128,102285480209,3496097431895766654288593293586,109798592787,295011403236843491831714068,102286004501,111412810006,3773395998924552176819246731543,696981374102783361978077160749058582122776,101212262682,3733781917667420008022474756379,696978715322273238487904338121409338806557,236619865813851644096680911161841193249,32470161148251430588707,17282603826867026243898903331508529,295005647095979992025796914,3525793483219698919142050631987,250568889313218673551303019961871634744,297431763849446150641553721,3723878398533872666546276143418,3723878398533872686337485443387,2416739461273719718727813075260,33207976841616005435723,16771336546733791791863159814881778714424381780,4100212171066779974075084869974,2828570663971066200,112486027640,101211738489,3733781915305948501027127824762,11151728447728343269381988608708802159084147078,28558900489821163059899554081837448,3477198968457204105,20284875877634163164006128634532239,3763492480381300689685441286544,2069153403848387370242970064074012760347025,110875087250,94768959891,696976719776319439693567222224401157886359,3723986006510153318635075801497,27747505070471363116819264557584795,3763492480381300689674971222428,1137523998336065093253887359489991577975774741925761438,3763562598521722343127789736352,252568979091303194586183087567119716769,16949764273098238051742470418896503136633885094,43392550541491856582025524798155834640239120185855205539058175]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 618517511062343407435462326505737687184136256145773962528816814780939872248190083393165758939450290980146495016002328811719767373322529796872633162592739166656404419482229192607685287072826623288560764969806806700907957995785464115436358099702461258312973616426758616235547810599646901470903653725184496109058424442519693832018770584374815840920288142983981551733387132061877203024588629140843956075702591795209806848352011786941534983381435730569050677661106751415716721565385718098515386800308669827772021480793432940638502706230369952051394770494487862482422386676071480406033774192008298107224969590462536040195768204587732118611734261824747750468180194098046009015652678855923377249801416065122085186246634122515101584600650362379603319964247161354822745829182423308109457582373748515501216566427177876344935774850864752834503945488155978197291062727525634528861178317081846212268553926845239149566232493393414635767854524105139941505362966659622415665350863865326495854083296231248505945511453768069664005268456674987196347774319721278679763700005269513015953402239718599960059008579368417836733347374201073642842507317355944743554303165024197478898312050115066804309809454615471061399174915124964486661364461073666120223925281030637711411941160635096005704560306715234038858828918276146408840615915457925188352489486997445022341759136194961791763410280449254289245337965488032471551557793782980258284700285766196620067818652216024681488690973944047315009501577212365462151968269517670719468644627325444038701143295629050777139422807808743201441342033633631851709040410779422120954334124486806214248679251590605382066146041718622580179076353049988523455372984232535613493762378115773625632320581487708759125727490069744632512164949605482886597324885462234861812877059720816005769968690345498065587472438532782270757412911039244796147756193579819104098028460075201294501350476661352229445101931286494062611330489591711754135987851780150610439324971722698704384618462441291228572761767156221241965756905022546341181957540337178459009779384415216671050567626822797820594302797228953324557881372907721751958428958776614023082281532816964078895448992266451155163801727919776689551851888204777575593144655700546326435340928470861197368550740415761334473681983483026824185356525387604525380350492790797004381314780834907135360933618020901758486218597124451147996767797108874962812041331709183546249181000494282259882889999819841303207134160979056612604955977365386336179143766808386159434907970564317258439910762511178767220293563108049190753588608324261394734627238672186317674108811703025183547542595841916381241110020430111031098169301892727320029352022081437733875911983833964097895918189198279165040517587123987820015010201610106105039183858971718549268444376776576582691707380648748581427249100912189602126115013576942704526314177290994352124998860578391225233431745282076144237736156009392033932946330041027771105008032085924406634875859612368543744734934189796466046783978669484676022700292175787845600036659738971253998393349644254795313029837635139957567438995867706970493997861840110854987032314812808691126100980218851409580435071588943777314874933298983865258281175997278304118289938412834244984546640497691070402949883332610387302742339511824586640117107286649906615563513014967917116921791591965488423116841612743245482531056215814464308615288177790312981774961870179019220799532806266494224339941770696358925083161473801716730823942807535803641523718536879176919131109205837582064202458109239196258629737365299292072502449105520325225607934531852361603840217834756355745540045304333910800018524432446913410944567315093513165856974334800615138569247018678083472279722611837008277744569435529930717647546353757951537101509206464518602094256153305863068311575256496935157104642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [77833928154670248612776262283261611709693693006371,32470107067667943395877,30506011840789485334709264214954535,30506972598331164416485742591906348,3909597323735077421,3723985993964926163634930586159,3050483746679072898637832458800,17850630138011716246702509595726396,111412286013,3773395996563080669823899800126,696982703574168056091517481936670884893250,11151728447728343269381986394721140575955849795,1911606726309908463647973577285,3405119383647818492,3763492480381300689683561157373,162183665868291610893845926274540933945,42789531810380843132880948829216450636045536067068417093800821,2416716486811801264502432109434,4179440331810156906986159477628,637615174067818147227969140177505551970589131085452199,2179001770811017834515887461288,2228558062140731386156382589865,82218968284568326028752923623701548168118575010747,309521907741522755330184124,3763492480381354750475570647997,658572011599364819281330178417845354784299131599819764,85080571636512317136627024050283910134,5959061106410168281236729944930023264509384043627886580735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3212767587384593381401610218230495346032242594962012140521974466700980510171751984713417595606845077924735480086202498310211767204760365485489421428344792144674497704769179992481753723579682120065627033397902557973053508881085889718858271529259829960260386662476424795784895637143014220356066014931064726572635787750168627912209440969076500109801247251012115353146544335700980257170657501226649361883101171004202799257124115414993461594594713903840073490768800174630373833482635306376458345598627833318620710836202467319185266444094205118082420849761605855911271092410573077659632101689266750713272946269788875744998214078234498451952015061794320314456609789866755254134002057448752989312722627573251605822846542590010440875139466143199143514590514850938999292059255954719769487980549287596591808555706080620726568387521017722754438121901298612827714011440812140491860789720099413173068025445763192424478136007154993890766095097827305884902782804595233972678363104186284303067614430636933859157358677434265228173887385295986810054641834009488580927056233869627662970521199637915439395558032571301442426026954601365157382965078934138173874506113527207808086861941532355187513584566385589799246330682978163993662318928660543451364862395651989032503044439069248473061242795596755201107439708041908469375420589772748533833113112275371432316308159063425356033635270530276083791599520459104546171811791689189353852618271599571195959536288725433866934741481897309544735276673478169172708422620053693144669133187573722263632359463270418971890043147915116140179884800572011348139390109618436480220597894635109651476531821279266364300481841207730183810117038628471263646591669212537903727100033344362327408502601380907177925668524396050544218051338848228424865266976364423657338840607801308635533210181184555623550031913840118395522635381140052634203682101609562000045181863980260283056718476735945478179666305895642228418849484621265994528112618044217101402354218576427552266054633706810393488709779178744347870628184187686910929956449357568019418390253659564974418052126817617972244225865438582184006238639480968827960242852914517740629235917086221455794828978473980208876264970182587992790743474943168297277598078085275002812424003316610858890242650533747950348772607137013646436237246273568652537765493468180987794573196047161881686214624863007054491299797258696271982814940493030710191184165048972013569129312063958121095890072038656082705274406297426955510348253667346387192818791741573150314607534887457979621155562492271141094786091726502482223984173255872427767326500836510133656290146486239614927211068594516783456834079588827299650418430987347413387752257841245731799026808711483950318010981650921395119876043974790770879574963402122369589215071499607464917760159986463658146867954990926554436601527928395562373551522231269709068990343062647627618862276)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2466237714718169757560147809288,2972668251002508298,257530126738967899341624375,2535602259293131206185735328824,2468265072335000687,3855294611787322518,28558900489820572764194748761085079,301055737060873274921718937,2828570663970149530,2179001770663443881926211048640,295012731510465797989471425,295011255230437562432754882,2179001770368223919152820294852,637613710826493985860979184989807271701859820009559335,3603145811899356456,295005647204097169408267561,305893801522573226440398130,33207976830610420045109,567352831907129,39195907389,319167042423459685991585086,24795162540335207421247,29517817253581004346688,29517817271173190391105,29517817271175069603138,30108185121534821668163,30108185147923100734788,39846372423459494401350,3134852824983639368,3711348761659151690,3711348765417248076,26861305980577678693709,31583672463447323907406,31584104822205959607631,31584104822205691008336,340930363327552033328272721,32174472690159508329810,353021097515452191935173971,26566410312165588342100,33650104160455031428437,33649960036470056162646,33650104151658132018519,33650104160454225040728,43388579648772437710170,4143711926126646620,43978947499132458472798,3351060798986622304,4215751927441757538,4215778316257695076,120960507811173,129756600833382,129757137704295,402469848454504,411265941476713,398071264023914,411266478347627,402469310535020,411265403557229,27452034198080779261294,391706724319651455163307375,33650680691584670012784,31289353326164871091569,33650536567599693698418,33650680691583862576499,48110946184425621394805,48110946202019418051959,4143764709665117561,4143782301851161979,4143782303461774717,48701314078768254817663,4215848693592888705,191337842972034,200133935994243,200134472865156,472847183615365,481643276637574,468448598136199,472846644647304,481642737669513,235322603574666,52243088967314674128268,508035851195789,516831944217998,516832481088911,4215875087778289041,20771713134087215073809799312283028,2047375332365407694500056957029581749097878,4486062474086585751,30992789678531565876379095108883864,38223563444901229499803,3763488852275532137509664200092,2069153403604909313644324564816465576990109,295012731618618168333964702,2416739460830457272853517997472,2476177509891185314930331719079,2535609505025602480425011156393,2386981745581888718978416481710,2416732202847744546635873949104,27747505066844585657975389919942078,27747505070471363116819277444060607,19797870205724148533510801257305540,49017520290318493097999774412903930128315252884600389406103016,101211411945,49017005383795962827627386633147289698786553610229929981253114,104429884923,609134273762813,101557443197612856434628094,12488896484581893238355989401732141638922409471]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 72960362243866703952066077299762758131181546012753121463662790175829612310063671972688009865036271086411867652810290231887533043411810071053209844902591128285140205880600198962393792573455482919644651733534037890639026390287161509401271972791833063133644438830702059477824005943798054072729511582151641345159690330377356027478590688708107156436793814300789052707600798951670779301660820431210668752525857022361420488428829934634209300213182089750743273890368693179412955304185344537269244594064389705248798908892943460123583408106158803854003598885175945928794745694460264417301440453884230769415346000399789003317426040292758940866739401927889225035427606196599607792330441876029693521135598180429783753434451733766752034106696425975544628723007949530433963622047868106336060002062347894254547341826757110660036681077205983932214549086561179174900190447984134156185700203992650649566035182113910561311737134344917172633539836548175852120022826191864099924722811234449943891426970191309651735501427659971581117085490141321704198167562134941357309828947488253044454072049183160393055027953120380437413881541271031268469916132016761676490935878168587837065025526532799131715211633299456305325510675598105286535166428185525254859464739166521785904307153232397395530174137159186116476319896619645219150054463980478380242566476259407061388293533460309266172922237365354005964361715228390286251671332888983263335389686265293291856539681515748774064731061333493951153422564371680476561601490722465523285771557304756666154619765772892014337961486172646193954963829405041326084325248250558306949135714790796856889477424183698905176742141481031989008150333367221275166204013130002874807564225093834631242181409648513161657586966478565413974910014500652849848530411625843781713601262397132772980937590247763916625771443832245015174536014948078114131202048672428016093485984573651999306998229319497861831532317827266145979043703011314467729904079023481475192391682048829046751244599532058181541077344703626829884742375659371471512070729810903982461967569363130861829892272425248938397361543926503350649452142784143362442730024064905990943094756336866244792349226824568265824130011693276093440745030236040295210278335548969318055275211454265976441292178987099153985971262704706920199750022957574010994015623345517771457728158025781293560902790463760186993259745895448152335669939362873859269033563953664796051982836137931030830040510346494525349318735458577371445285257471648742788476518642441402154189307500518947907197523962954988184169392646382593892359783861397120876456783470603357287516707962709751039475183450283314041719237859643566217529944868503253004602346006850700698971668563849880445261232964004183534097545583733700877034914726618985379750561998119970343878212090585032325018280634487850066789160028459280120090763080479139363465131067897420389480901956208367295773733556959866551098468750890759566375333830485886785674101597557230040825696359640226204548025321798168994649513700703601249685705696936248050725782813604963825720483649300095815559187078941206988732660379623833778424736539815926876009906061518292810741673938961939433792610809225974853250649200229528904408072983028566013)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3268270518549306768395345434136,14720201490731832251157668634328625695224043033,19798018802064361204413032713819683,2179007820014908451136674862629,123318403422882315544696361,37635699906033354151467,92082574893,20203696715578226576055978371225325,2416692306082340262381890442994,2466271571725911845520245135091,2466271564641497293737410828102,3773381483992414502928971339594,3050424501049752422387882792779,2466271564641623431916009690956,2466271564641497324523736405837,301058098604371898172446542,28558900489821458297997672529565519,301058541002038669656856411,1388517565720922941721298563271670229899102,28558900489821458297997672529565535,3763492480381030438512956446561,459410703171527897864083299,3763492480381300654490598872932,2069121502376488532259658396730630276781925,1125515574950397651098009421534073988658370132133550006,152215024104507052174380854883442563006,11374692338253528000999674354067571808320526280,10385851615283155049269660640614349,393640733710287,249912470448704741061580530212209956817,220752193902517006693712738431582921557639867991916736932668231723866967644159]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 19025143990960609972917696201279809875985019098696030192115935782613505074187312746741324866662063665864487026672349408001708163782820751430477037618170769947815606087956814432716440601413768371562604753265930836395308872994376421078874540764883039400016409084284382649956660970422738352794128806730771026370394287567060847044559176695253757914821544598297256134290656066330397854778042014994984099433952330008603652412172499170886809876570363592500568193638059916796231898577841412210280294509352946337724256140060193054483098446934644101947683970045969899425149278855953656156184182958944538378705790475610090021553153339191438501735330295146504441691742963661428620350811153959210697376318748194254764915498030949431278011417053294733462025593639019949561407760619090482458428354408079922824351809109911227172084986615927408158104203746071399925896130037433044925662492250671996253124292570852562685388538267021533121201389367237475036550333984871198791819522820213354263812861031676377789774119045861450865641860800077576415655444368464229134376366141365222766025003898774123850076627491546588797054124519145956508842754810621492979603618027210053470760424707015392469854499636120465747680601845189280767894589818401643825494512346500932185993803102056825307097443698960873606580571014286484363522299290331197936026209493531969889154988619469289524295104693227159625682075909344598577868149312920335804527301307897683601078475619826438052175712697031948812281100506495611780617219497020525782255079193871614466303010461870835914484078054826068836396323765831879446600174440116994793632878309536761856785582305626147457514756707239122671619675645983329265171873420821270064728649034497451617900432429413794685198201654342752872978200868190976086520343978633745550003173981683920037914725536945757942048355023507227008328035282153673997805591112822788590372609117939610421836420015964962186954643157730506258971582624443650424908335525167126833744280670681174802935545091897380176075069681981948911439849299946839741214883870862786529923678920634950897070536008905678341764377025281594092809156014090218710912421216238243194551904009796268886869502217609817368966746395786442286973645074748081460114624818141656150795589373353974304707114449054250890147738597205227383156060186204546547129852971817338894192420765878185563945145343916400483355409369496875709041510822813608447401191648244491964786061151123625888886500853775392597201733520693195969136119601227794572014657151324035895694411314334734587980000633435391972083747832873366214003758225961542520124775197287988879616724608497806722621379618364033923743405213322978499448683682035043445472444060247678172301670843311728124256291489903798389030930538472504667205907990579238914947124857407080777596072732372061763213792014561370774844176320920620737940511481445316405863765873692674405458330088085651839702961788753810942)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30506893365320402961618717065877516,547623098325030,218002235469401622465695805461166823466,4060598090105047969224826230827,3981650504696469691,275160580959274943604685319674409392317,2476113429001218344078231378195,251482546378110312668207380,28558900526089675608296515823442197,272039746142385536235870500,113023686949,3496097431305398786334775843110,26615735857470217368373908220725567459778474271611784911420824641648695592,468448596138281,2846466286233033003,94766930220,8608964318364792093695503382267157236914362677,9087618921352024811394728581339471,1137534236876143166746162554587711680593435369649477980,696982703574227489305465317472948042209632,1388496958548881500465190639003944322734436,20771653702083816029053481523878245,3289464025236919622027724194908741148850832451843172235131950702402023,673537788187014927498771551456945543150592718539987439,2069121502376488532262019579972065099389425,9679683183549491135212634941420743557280864760,19878910733006927731404794047666687]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12991085395943104541331456222986371836983029812464949122995324052173510223224189628785155255440876352433680522446585335739362264239671064121160175732872112386347242587210402029887507943023780314431046995138341731022622184930622448236920749406681536177981480445981220594882507342009453947676224052121936905168795966408496407695288005205016574910986767131280613894783894417377366301277491402605696107818080123934879454433754784095181876818760505715465260029901800412722210269140722339042222799883054043369994139462812039512855153247332582520928534713649935327663344833713898054014835769936924082929583625527109125932449743533130648054232517106991495206615258002275910712863325742375859683518541744089823433414171403340002440706503922031582600822426053539101092140995845109916043065041093891484233270095299354762097032620977918008334733924295069059625507954927698044163519662192142670796481886497563092471429152583939443651714706905461201933670579628364010472684715356253650380226813315844912362992430775649965029131689872527619751622732290315745572967822492637146223527266198229521597305135567346513084823376237501009863635052222545164636495231363284709641698798381407918598828457864623104893185166913932395542251350971364608862702077517292287383965744512143809502994406228655173372827774824287494659039600777809157175436172271929961003783321725646576889003268336555009038578809622955246298205567869336971372723558144749691186910635877411259042477460722359544876180040127148364311213076891909463467062921715802985862522937011527946351441687062777828009167697139459067538045905940287724305211560507251442528807025721839036673714476486369486692179863855419054138167871597360488728035790406416269458634804837295456509968730536437713512143166975680230376568319465677839645559883801571722237873656442611321313552494140730624024619454786676642369214390369794872755403276907655205894047702564825010701787915565666006994475303333401459967625401525316286028274104010799097044366221631529391867710848995835758010868826566582237573198597467753813647022026413334641230543059297723039587466761598713925935391365636385354920623096349973715084157535773204933831640072144450192476615149351197028394186633191982351647513795494167401494841641037814717689945274056719523992757922162428368933583613778246499267659490652651032675590864070569213959280362231700335512437171504839703464805750553055377775933187376590809464549229097569738603834282690867451184069956518252997887052012734284388757521478946968834924544333695705851785316681842054217328478195193136247459527400384102242421834394471143332143810447783249311087895934372549133482985592000418601775019000323797318330562139482336557635918875235589717147579011489348318676163452723522958946957644113496780362145802997747226275602824911341779708285061730737508260963191839328121779649938009586297785427937068862862658721689420908221685)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [101553901350693110162790912,20284846161028591721209543445682737,4219006047621419924979259284029,4248716608564269051576838265406,3405101791461775939,4233764126655847180,4630230433353636621,350531844541567078348354292346206667100832293222392437310251998133,297428516934245611226209206,295010370129103360006691792,3733781915305984529824146791377,24297018684409232762399922773791805965433177508877574335500268593979202519,20771713134087215127826616226356184,309521907705489559727774681,110339333088,110874172385,24297018659726664402581832141467268227072919934136536350996570643750067171,890609250474981,102284237798,24297018659727066235172611504453040652530214962406954653344320161709431790,2505892906537799543916030499824,2337513710559841927693408279539,301054999245190919690525684,221656819073946475294397916803768968850943024005349692353146559628195421101046,114634300407,3343402024345371466032727193357032537304520138478844113585927725784063]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3118280326421493264489054097244143113851616949838889795518253955902894300801252057941141015681224966940493640417012543455805969899028561371927980943741357745163018954944961933623528632681752130450228888239840926693030725554983222796198062379568081296193857028519095829346517967549972167885116209406034811280831008863056363908692930715400940348926448154909576064197293026058623381386463864667947645331240314379518939074747902379576382628399697036172407973255304964396781355762871835791174881028370038839777942960859272000431499083890738716020680139256973071781451264477182157083824184828175426037149450761988714227352922525561954793543425415929274931371029663026758530342968519747566314073698813166062146843435242815578397554486512390654712648034684737605616440345730705700490108879054321090278033436357749244797900768122955655043747811785960937759111818884146264766272702363519549645254851088461243649719091598338277183027308910237213298599648399673678339088091532526295610439500892643932783753618177386789204955351164473689994812207852106541314911756434167622497188417284336670112166415642128991599594141218303948490053996548840072316581843278109614613276092759722310169837097858941831163156635742624210127435049994450430733123243131062225688516926253928621714786069400106492194590695760341178229396847779846167401480025704509597099575306587980337925579968732517571419202315654462116734079791570820612650145947805991573207477747109895479438761956467859185837578607327444259359397145070011300985543047491767112030692532042219668961092554965386616623494062748085389178538382817908058431803193662286754994549376217169567669206821273376830611001673217886848021691553193218344676613850445486944577195387994253689137276574770769659794769436971199313812320881886510134988676666799223008110306957475430667579446777112425107630665117394167285654401233896295959440577306526294811554821883268417363495434985865706237182096997948410255225725266735294089012354498276796471745389942701329727315611541429429319827000779459213623550456663093245853598682263815050752347917492509532459344588207343502526461139799536204613989141897869370519870629568294946671753631022000486420504861231830153461245686833755509979654862091950883823327445556644294552326200468773046569929768118224848824455643619203571533014259497399148812682685128656308673230129057214639045880837043103266369290147012269938360571152918100003306571599757463663399340895116877610977866137590273039133754770563367009784118627730753151711039682280612225272227081337799676190039482160938479367824807936948625811511422518773248516497507791163822588363607556660520059821131875131739384513522094305501620507518978071627655453110322088302414877628090110211016115872390671551272447762888556998225465723910995675126385543180692556035945620949661340630774173257963154629138372912050301887616469374012259332811856639649210043554)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309522350427347328759077941,112487013506,115168025731,101209382020,309517775202462680950512773,37783526058004213341348,114095856805,3733752899757895970849162534055,85080409446555293239122726224929234088,85080409416844732296273599627350252713,112486948017,3733781919438559667069225147571,169494257635361510844028435956245077248,2069153403604909313643881680776333404282120,33588908374265346747397268000873739,277818063226805817298431785350772956431,3050424506805154587783772380432,3773381491076774974126438882584,231612119709788863677863683803704973641841287559651216630549708604044265004339,26612432974071876165585884099517754,3535711512562530955135843835205,2416692303573204730794384956743,20771693319789193640304440762834391,2535592584787088904005767175640,261155133526665655663467993,95841590747,237277583079404843588110059891242180065,113021459938,102284041699,696981373615926288814909220071280999538153,309522350427347328489659882,3783299521305122741461758975467,2047375331797450693488095628601432407678445,2416724951801295813707712208368,111949290993,5709671412661668187722193006384028221581696498,396609386889904897883028956127258706210879257141494461918788066803,696978713942792046971073328147257774087668,275167477691614204853775309866681638396,3773396000105323967916474637823]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 106283451976458356453593264613753325436563508198651958098131687013395818130318540448035887668759614061714575207632557854086586656278271581492165057654818568586480845058350750450545656232767014739724803442261945882377650916709926760233378164680122752714994231921122303219867998919998890362308572512950186171710869295347655950438325763078504763077351391776818396982001748786902667286704114094973537164605033946171834179379332987313574734873793241662090846741415460654404116416597138123685174940290538250163037215606270326056413283089259374723516531179758013031015299448403735268318480835542439420744732260739720696020596924800370407074726772696373227428871763291549597914991923610404497699767078600305492327559183982284312990486372460289784615262066551696020635404569200954227525957891491323964958517368580906653636638913091481646227264021637413263733356640900321405584095245542595559806424687123473589022297685340667168081462898763724056645217008716265794852457169445627286519087788038753725022526106562209767785840151027660466486133437926419133579381209561787686971381922562541544201348554834280253276476543864822988767458327349925246435400247512980449180229653178870829695271583782388037155851734492149087136350823275727017873187077510774533748358705442000936325704537024781487709635807349172450634914225481309213704649333959705732549315001726243197497812784813930356862568665862318912729002602088054671794065575605149287644218734770819771241758668537021291469168810850582690663207110203030002510662388675870886142326690793412018872923072463121945772465755008293739792222560132533192278427449851482077095291586923847903671234949999474427697075869489721757349255305259425100288558786555051863252505446036563746411266045638779853621009119087342339580667211792989460877438887858175507033740471810009736136070526433547184213694955644303727885182056357355844106589665500313713322552208146107008108846932356420641590373479574202627812755953434403182027172962119740678668218308020809103721779660485359846650987647900302277853345075796026209855748302085921988533037130878560703490984093490127364073890976167208449750184503599320700410359713429380994399908964652543381125175642094763393016666049182139181829014700791369501411603443610399301479445080514250727724785858772988137371966855424573391753697162771957320976657378449216479662131471823676779721585457391031747429068863790927580104741339163836341371516872202558226920024098664129551744456878110813066520760313578970542869214738032421020673753858672607457232743437485000950444892781677605805846248934280278348619504994723898623942686528567402142776489691337423810000000977147827317843615115956660983261907663799991517463243926773977905698889876984322522532536997068339793645203652704433702029175960768004212809123026850089611505510745209974004546795239144468941820439093568783799794624393161755002419088327000896042867240507937220)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [70525884537775496818356689277560648221316087455427,167502200840368185860295686196086316768,233964330687431858985564340726730333930,42788575494241723681383130937234510039913523801714851773292316,2466273990020326953752115191593,298635670749404501880971050,3083048529988687057898984185770714755973606425040623684081799431279022906469130059,20771653708129330552812377542401868,268413411711560619584593751,302259202013680962824380248,25256333554952122690756952320805677688676078001963790138550829149133315304000078618526,308312096280054001072414627,93181613401333134115239829275640202555552254435240,4575870552166604713,2139414292858685480646556491696,147559967137095173201442305608042389426,5983515176145553587961698303743831407216922363413180424124,1911588588438081488895001272254,33650194232446772453311,14814540134093923707407747290978930659709572785589949343174187065788775698359428456388,281628354733247403803245504626023270739064593857086702406163624995801595470709967465863007775199440134340800419591380915433381876,730415779317767694793239582545501171673319896719007743]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 146116809329978641953276674147552949862526954711770278066151372383198854435439306442960582442567925545565546272782704063931607162527861115623605942658229390400743523752564307641327298238290298594739920166490642739673004266708588022414531930989066697881001351262663599719584514750299349583280233778519417547160042002106392935592103034737367978080621566377828365928748599883698305959709114894964366701703821046411306321061442235559842304735788870203025895346434746741746626004419594447500062785138704819620585181845591710095134982078768243818659989171325077035217527818587103021917792023498061470636026751431018186900353726033778390950605835701408501358149722622239332546815477077325007799368584562739339610808893297005207220798878021296229899497116938909472024758731150145919578047929986542054724667390322866226170485404570272017303517233508472913212671828968481594256338772419036097176156946480367856713547472886595460654544312092565659153134773013281479189964387348711869902151239796828491180775659896296498377561490937760169089348649504094553713898971584746400409382006402512588187453684759982053201884950100254917518542875195034474115252691157223766263623795638562381143970142469210413470012455940375996962398724065130821621429211225822611485432342027882782443786396094320787634790613229678994768443641794278455661670471808703800805064536035039005701752581121051155187357097882418661123516630425516673633298924813821896689558044853056975669525301795191411241117409330235258480653542205710748252834121559721950146873853664708023448941343948199369781717268963875302863972020865182030512954353498298887236071287916325832391597676913432406838776816412492106690942889971703295317918798070774762835917617138103649402292410119248690048046438061638526027649620135710562930629890711783090440492417701808661055293733489375739597289220769517217437275615440832131603363757755493872667411991134282326246601129116225060427552889640159238167032746415189880982563919953960159063838312371442933642591478470429267698141411700545497817566277285765417873520314204584867681248406578866285028049187271059255414488770269077012398171151350900832116347443369082532675658297207621430518313151813410905215269222190701471433555037872680373906390314204440121544414941623987798514639358340479671034070390968881196905721413225868817109240911343272285281446479632773275403476904891974446869714320614263387024307568895055577281551511883890687474419423469972444499613514311403902714430749051131945405109348015058380429111973076074605849295897993172151880509791295473511481759586477322214397509161801692863839792264197501061288553820065202527724025234150724040356916642284824413568631474914268055791536354479066302391268956499647990851362691456083835610690125483872798558161858417513920793730374945141584203910243673174479721583764356395954231442845120752094035917)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2139403405146746744934171713633,3083076573937438993984316246040778179465905472031594939841760409319108796117033159,301051014243997462827770056,253898207106931418862277404904256020685,28640030164507824100883262135345366,36750112053307322605784,295011697808224134318661849,2179001774795568617424694124762,20762974029465837702807109372654894994801322952384551205962042176455450848,308312834257920928134242530,3763492480381408787072151331044,301051014243997454774673637,15543196623104456148915644604727365846124726397408291068767399066490311783767664369901,110876401902,92084543728,1911591006289756746950906421489,113022509298,110338547955,3909566521305735412,3441099793833664757,3909566521306521846,94768898295,3333000191993848058,4558164037853520123,115169992956,91546624253,111948767488,101211349249,309521021829358088429117698,2900667845796962563,261157642067684695001964811,301056917958749768822235404,20528264756611389824956225522442513,279293744178296237845061907,111947718932,115708043541,3441099793833468183,543216461881624,268413411801764561581711641,268413411711560621195206938,305890702523649436389351707,413470488450011326327759134,3783299521305050677269577539871,538817878434080,538809288499489,114634432802,3367343204000553657863777165604,1225158100005898456216515513644431410602282,2179007815440115920856705540396,4053725690921361709,101210300718,696978715159825763332973810843096483242288,2139419128709628192471013138739,3733769825604958437173826887988,3367337156567550485514051789110,2505891693922505007149987012920,2466237717226872897385677889852,642530211840993306454961979872010243285311,78930054121324919837621354413115837227751898227010,696978715159825769381883039969684073619780,2828601454055203141,2079929089491877701312470163784,2047364698541441415170121905175157940035914,25070326067006705085971742876901715,13738402495404286789200062148796603257789751636,278081423725371495029711191,393664624468312,3367337155829644656380692013401,372358007887384040822153563,411048357058066173695500637,2047372673909416101696358834950747172675936,3477168178373075297,3477168178370847074,4630195248981483875,27585225974511820179247453560250724,1050914915055570513117286236304709528461677,115170386286,3981650504697389433,195422674570632961613409718111743873880056840531283678366714158657524225155460,4053699299419365768,110873256329,305885389230775280165593483,249905248999749882156299348689385988492,3733781915305984538622387298701,18554916981897254793004451798469615983517802894,309521760131528172884664719,2386991418316611182935186612642,3367337155239348846021986361763,33588541916203553834712629387076007,9655298583894582734454872869577130,547622561391019,305894982708713084797329842,85078462236202976420017857306657694131,4053730104537194932,82219102192493999659364072259911539739536486703554,16771336546734197440055232848290257659450106310,2912024774710031152149139443429107735849884042897069545624066513838540,1377619223435895677189892305288946981675476,2525703575124884535462131933653,295009779743183624014012886,102285091287,85080734143383198393100473984323559900,309522645737434879845343709,309521021829358072054555103,253898207106860092090805680271099797984,308309292032646041167405538,393664624665059,305885979526585640750293476,1393962083753946938481796895512651570553317,13114608511665171277835957311699095122942873875384058114049908967320500467390369899007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 203121069687641352883678375827778174026343337797264352652494081239991232423458136894855576453108698703616343610619091485525663872018092899610125880305271394901067661765465322855071357368686979610175663324354397708957627859767189987201520564030058431105347408163961751044534135549060190125964491413332556294394003553420978152374146669171900396973203198715787154391035725518884613532997489235044587245386967622604231034460470455511979601023613934960196054867580446899795793358582779482242821155214724921880296341326987496248886373706700317561821683341964197286652543062142415711700333879774888534139506345882956784879317590319667565161951656671660803797120805035285152913338971850339207900631197858349716208249388126756573884567142531758076364544747874539452565375948192347944446239997117350022153693774380416271839365053577851781413569246054482814569975273246313380452148340797814073299935487915066238309499702892268276152840359792786725535892569253429704372253303951433189476888372335691576887461502589981897127664631341412393147229737894529731152013000894654484460207968380169915902195672693941581306408893876745747602787387491280558297809335904609114776093630175635841396298288263712965013402804557569288267608595459067941908752901226824136687635569363610857852336402483593188436851421141951333141271248441424700639026288336802081454136213508094990814877920986132671500948672541247318657443815006679966383716225107336021924666371111537924649163586767420631843650391888922705058664202648774252262100102735584293056696201278637649480982602230263896269396245197059378847346117527521822759937516593475954971182039892480753930301913453607444140596781662958207557935332227672634321664106180296136704205522514770233673013312050144896436674524154056280985510707563860070088057308296436230254442521576281438131664867563237444634175238659041038984672613960369720125913190653750639069061351381197004956986006238981827188546319743148401500988520755352383017797917531079306643321679766207378281443375440679973494215830351317038448960709971806345917288319866859858156964530381314540254624332109278430318097253191845250640465766565445582897727090551787651018909849995270005656020427802929133247051229161662285030868164417191815326899073889051696193689530758444388033263481186751385253920751515112340534323760937120492627978809780934014520150697395922755190532951119226470953465117550386816658440306988027559091802137616909839075248569749980028028585090446727781126022800905240275628767393021583578211302572187534997482503258808565285316733396806289016381399405328868330608477282606077794596695306914879565037135674179475378288669608459617170564171588022004830899141855344330566674802240729072643753510064117000550349759691174286596894116514981359151531181180432980245576016115502312758153097333451327900911957465518593453405406633662206611438206600848356862329569540045952069687243422731853579323005271915807050448836309414266632069866432685264504756294219557613136242605310222230386797523143311959955927676292254663530877303378753543211183404063254930044196224177043278055241847367447115807276548070493276893117889590039819881182886757988)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [195422895305141992036136612923674848917927790584343729845489118870121306792450,516230216621349077870453251,696978714916476474264982386933970236350982,4110115690790947402684741460488,268405146561409287078224393,327668424647179,85080409288095339661941498308821918222,249915715753162150311537458599251681808,111409930775,3387273555357886358417650164248,305885979526554850129715737,2535602258555117275268959969818,10385792148216774822712206363861536,2535602259293131199588933607969,1667601506366074035834827643604038895983956476826273225160392318463946609211613768,696978713618263565611306898575336460132941,309522350427347330101256782,3050424504443899282153278153295,658851136975565636971691910924628455465563,116242686556,113020543581,3763492480381246611295070233184,15659604967093457588579049094685282,301058836167914263832044131,301051014117890070554485364,301051014117843888650166901,301051013685478532941750902,37430338214933703005147244672810432124624915848113816268563269380851239843682497872985973141670103444097627202194,229719520333741153487626899,628619994813569410913279474578122854447455074192597653,696978715159706898119611463301403809292957,165506411576917374084186690055894606497,2466273990020489103136084239011,15659604969511309119721916924142244,3733733552221550857218802983589,696978715159736631650144885105955707691686,49820596957657412420562276757851135390795365615992297780552410,5296942204769813923716389674213213649960035224065244013278,23855145166762156440168729301133456901833374582983996203515241823216476905,107434751510755322644343450049911740577444248170513944439976157546826868377987391211053806,696978713618332922894503631139159767917305,27389014549143529478963116692637975134742248361978040402134993070025122578,93547211785441432194737451414709401635160091403039,295010370147111160102134560,4569133082877649292621010406798069233447755690874298844822109242727588840589388410004820779590143867793843009,15300155482294818951281859463480190628059501233508270892248074517344525473414438593354,2188929472002876404135522214732,658849143133859179823835915022408790713168,28558900526089675608296515823444817,37783417958417406108499,696978715159825771800767841024046118478676,146890079326416481350818090228814717782,301054408534926234663265152,2149306924870283436467314893709,11683935659683107566798729874940830,2466248598445738116050577990560,2466248599036051936410014196642,3855518929074496421,18824215531317459691448955432084390,355471171237858515459169798561938235718735401415243279052965192622,140245480879952466342168472090707633072,4125695326173930417,3367302095947641991225313731506,2466248598445702087253022090164,4100212171067032228439365919669,137390788996295719897672137028689649058737673774013,3723878398533872664338930377662,22717170371062338806881139238249407,4017683700299801536,2139420337929748923379275768771,3260977809439728582,78433863750121253229365445259921335239,101033417263574273024702442356796433358,165508845783009060923389862553092301775,309521760131561166825890769,1911591006289756746950906520530,2505891698054629703074910249943,115708175320,261158970269176840963728345,170161387157154585189711884206973068250,2476164204180790063686679864283,2060181287704392399250813887456,3356883641978079867630960436883694965707609821337160316916380646122495]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 59293930914699808565783603560970224808439919280826672177575859462257872488354856707791467100748645504491209675054675871251614727524704341759941914088654848425547613262271268037287589837604145491760432464959646969429855381953357768370026081981311831192699258209562670731871914273727359630453525617929650296303800124901081215474384986005521934577140561292444459419275407522880703759022601992686889601461703299141280384781106413264824979883997837495138044437503970524340203125023873264103889280324692237396450690675651561380454882230709595204136003898805561176162714741537459125665973915660835822753398467880740073446397683379544994713021666231212475299497238654191770856019268391896083931022349090918951756901971701021713962482661640296798657428935734247100312663954737857051325998017083002415551823996284645709614905902898878398066599149918994794865269169381472821789034905514485063239482357977094556172795729221647055349507019920834314357703587586232480152188606486065874108748022943107851511053348682047226388540542610118423957247451401636668376964213892347922975797783311636980194950442611001264737199033556215484135242600635630808353305287279426925331846254566074585701080065144179356350199727477760869019189751058876081056773244360338781093970242810956139423159235886091365009957071257414556097457326089962245075724990454767534273956165192213545470488340110700490540519157102880517208737618121207105312981911440259485953843897386154935091986888689540556124888877231343351001526084774898637326191187594655547187477072895004224568024733209808874381147613731439849583340466152409313325669443329002920562327694439182450511947623395961156353477665930396204368696988434647514283462600017358138056352581678932181831743184643703258182781763425344558285490324987148094760219969840719731286415200909690193142498900458501604249693915316243349129488004469205287838191401147388416436951383241532767488654556677220652887133574735852214220136874722026542598378990948793348962331254169835084802162970656116396043681316360612316316953980285238946074607340756286611048289790245359262392678224017505243368534710066708913603398968515715756025613969202720282236497187052958527462203388334240903810195853720106347675436452549010990130137249489553480952666902396515920179488035654279342399148083913513671342271426832685846673744900042048543405196347701530810883012515195753384186750922983919926287941310861872340621180683851314574958616333470408431467735056279555471321284228398598160658918103917172929310830082936748761842884485213419457274728668514014746131960169172653804391246814135902299447118109534908238810322760829001330607942842726839697288874072504327200744299515585483993996408098971990934401071583972759319701773617329021563061340761298792410177684838326199844619556809299382051408416407148040979208802444607843915973182871296547128616142617361334332328774098828643893286155373528387062920577233603723798765370236019263086671147029958373874795671438596945435481321955291174742988298313150833108434447637958452651038805194250966533293192440611049444985587914272)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [355469362427217700754945285365882709873022678186772022947490341990,2535573240645719407059767665767,305894982168248144163710056,229723652836803212342010985,2228553230421985696149980947571,203564637007569168826786435209527914591252509020044352115558031741675054081329,757352350530844814419894590827556395105180134502704447,2505848169197843091267099698497,538817876075842,24738770934961290875757133874916856284055360028752466901043070635845756387,3397363055092640413586631368053864904883616247635224572595287016220150,355458716340011976643046073559731939931006769250121370579340240383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 813326925609205504734172267789076793602639910336214485066419330689382707048599395405228357296104233237273411903523407517520453023190124768551380452424494626385207691554581356353320144761977703244479092167944519050890379124585819028944271728874363013125098909836537337677729591905257265015637266767103153449107878944212913254347148589901824497324717048884451789169230926015634251071152701183500570189004055562146727962815173391301025354803898131411789487901275709379867991074897834406674935064565418089741387893398548198900542118433506364926193033088504412121328490557804412811763695273188053068736642895688128297780268099369675560197556900143078941701571505752044781600682794483596801759442347295498261814147877213347517669377149831584302983412583325618040598975006358415688508609833600598507197511436131389605071893572865472070971802986273559714880968830354334627361834836266378147151407698447691492694518564572657736025435024756155083929448359052716724451714448044995384399326935816430092241992602741459548347030502715625908415454887625025436324640143302207169075147691869240721152190680171697217861474767254960512760550755076494601071041383447435130210751394935576161510266154736218292242076963730710953131403368488240845673749892513683507417063191829465318515394526509315576728024366821155001850809307217599272454561154922224884006631836949741824675602728269197971247140939517797769663496215383513769728423396758991700027602850018264353990583030662974369801289326087240591814165931792291111423207599468372391256562404103871983022110246174109994835216533029647134275160759765806019891627211811367656427367762757969419654751178856863186075766078162479006920968037839742470137372190402735513978138815366132615205428766689470637342817138123811899751165732025051973082452306724692089500670318418697219209790911287644673172128938754292356756465598765825982398298239554771406346608629755365745244438139997301665671063301640672632611119044469032737494964060685882615041879077308835240122830784845565273223911849307849244482365007606779448839382144863015547622367241499417748124841358881230888517077466226618452886987234063496637258547745920108666111965775581141736819884619102765508346362833614681503145918695684997267851179236770641383183753860763095928964160381685739199247240781619072316036301897085030473916580481070038337730784929741449814369715526736309190984530398562688125811348694598716801418623043440108623798270739857480122106344389116850749283844281467503761291903030834403564551306501071775175797442462758606520237196068077070698634922888138860601122204488370943861849930378648987337539534295442071835173117240242257895658641727103248344864041307705396091668976589266104146614469267333007755112571032599035247143549410928845352043814711655720106250194538674263482728177422840797368171892858310105597)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [43390465937445029340023979407588725842107845708756857913517811,15659604969511309263837104999999222,696978712888096815043700384670390925534967,85080409377229438570808282338099341049,3387150241382492785279350122246,4486062470865823495,551988664084233,40377457104459422573382800484449045962378715095414121347327931,305886717450398385488668605,3060342537476908858991554865088,5517633532353313208958694370202124086482348152186833512425,5493113606257086852554039545895704076489465914579026061299,9991915442258127849211827223178911504066553852,3045965205581614588564073198575578494030311135918556752709600347468774738357528575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 475648153332521338104429855591145670869315710865029763033430140685924748902620238304692741323492331110053812841853880499484092883020887135081268364423878161933221365984429745027519678739206187766331877144391605606709155549758841394162346391652956558717509314472955386854132433499769052862654777783112264985881219901918174422940998522553126650707598912687939382429410295787066966947754215926454515273725533032607418716044968194196743371256286782516403639908930711342868529887783458624023935822681905054739760009712138812417661609561459818145443722256830713411623178976868296313909316016649575735999408741717178994212696452637060325033715201611643858736147628237427112502335519388027711647355396293349665159603134147953735477905066106901859832267034879844239609425628045578172764081845574537726039353658194280656756970633432858940162629833032815317855306300746333676048986708834556393629348415210553367089515562256049305606813687376540493136016461562434556178567294960775285170318377957728588226553236021854525523621020533142287519546288244950109243952533297160755496589857063638572424612492524705836259488118470201557046792910929016683480390713256882953955695641536432024571848230646824424927623047668533274318598559439686148014799854012833588930016696263738836705137354961527003915524184764672003724537890334843038757223448876896543722584105484139969426062389970881942313153313601499710752880485421237063348797773847534328401209684355418161170958959475108898429749334871609502356334706030893977014371310175913765511058886581263273068295203051727893470365481032306931048817239146649936151181078659791056506462889695809679814162889386014605170285990314402225755816545787285380706004168844641181406417366708316339300681106250764431500138467976055482970850218516764648603704766079659325671247132472404428657452471461725873287079105784953572421975151227236666002831585978158080916469307603891092871325295922520572115138718675873056560649978587110782208021679731008946580051347612443654405173322568393266660581111186259044398870394828248969581441964248974728449109388534794631760208875600100523476350837436419268067343805373847908172444284516354361907411146389949970929123343394519979664791696158123574238275172554045184772210278007428388164016062482274420628918591848623389278486291921095989646315553667034274208601921928094841038632044511689277566227401368365533405118582737976901847896543249111461499321513935012612720088723063393011458466193753156900245042494240575702978088438558980336150510241753799295091800600008287793791601922322068787517597024505946228566679345394787698477920591513118814709923508520805091588921211269654549091703893568667432994747878856240099628955354140781293464751561747995444689063051859885173171487618104471063120682753312699246276413668927024348623434117771264362562216)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3138742452291900391002914377335574008364876621451360381016,34399838300349620723728113476446300,4630248025539618910,2047364698541441415170712255066095569479776,205376111140952779020607747143664019558,85080409565408419409273415886410098792,3723878398533872664343494797417,3723869935315049426208776005739,111411505260,3773395996563116707419159275629,16815404409903687393688016553646282997443995765,464033369696374,4129922732009881355036944902263,32470161110855148251256,3367343204000643734258934491258,2466237714718043645774659856507,3525793482629348993020049107068,461828554846755164491032701,3763492480380868238557358762112,464033369761921,261150115777978264850507907,227301668694507496554768516,301058098532389076026009734,305890112173789270858410119,253902021276796855387793544,2178967920740494672309856381065,1851340786573205404646491160347910930573451,2228553227175755047148752349325,168165922382542031209002784850960853150,92083497120,3377240671420984715371491240098,4485992089236023459,301058098586432271553439912,165507141783267514213567019254441715885,165506411458017094789034281427580102832,4120019211105230444888230471857,4630230441943574706,3763604910925408731990448580787,2525669720921750189614031710388,8609116764865172951459555762766826943852718268,3981527350535792829,102823143614,168167706273830821572112055185643940036,508976661703661302822217926,628619994813569410913279514215174440094128969337678025,85080734143377154207030551772196120780,295012731600610368238528718,277818063068330149456789276096889235665,4228943418449380394298445015251,2047282288190812301547500559860902143994068,241813648884704646470445270,276875892503018377040210136,2069121502376488532259658396730630276262105,2900654636356610267,696978714916545807370400921198742957762782,3774603175662829557995847148056151022549282798380749487407108798458080,3723878398533908695342758242529,308313424697861878548539618,309521317409670403855231203,3369037809536084196,309518217924320462598318312,3109892780192054758674024442089,170161711527160271948743985524848077036,3909592909584804077,32470161148255189772528,37783490024808610932978,2535607091159018465829089356022,4486128434318420216,3763492480381300687475947514106,3723878398533872721521858095355,33798488866542830004482,19960208737324494452344765805177093,2387020436816935488611519834375,5885456414713423216697465503677988405023490292771730630931,257530865419563517665388832,1393964077190173596047091837218573157542179,291385068013400438760286500,85080896432399607344244718279998712102,2535609509748473419240485955880,3367337155829698741366789122345,2535609509748473419229479872811,37635573774458804381997,251480184870609704674928947,37635663831053085714740,20771713134087215055784415351220535,227318677565578017557153854616320649530,302259497341747723753040187,2476109802223597352983478249788,4558137662456604989,2900667843649481022,3098698659208014143,37340551996411657496898,1388520224420105243942618254097250943543642,1393966072005891313579614427823081800903008,301058541002001273374517601,51428270743479997838819843187676236007865879743506146632542573,35274444571820121532782,305890847160848200053205361,82955774322,58490900147502390790198005455852808564,3367453216250228667713392879989,763347065630019418092984534629193238540003459373869527,93182014760280915377100255563712093442525461522915,3367345621852282965716307159524,208698694095027766174269825506937121253,170161873984538946456008863840242543079,6277847120962875655219191857390331363529418504176117885425,3723878398533818651938318461427,4594091650540579317,419654487614214982359320641331172263590662636483121392728337426942,1393943470261580477856439983553781164845567]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 488708334143460472941421855959878723927216946190754823261574746597215678838245661121578289293559620463557225240741283195374114027525192172082125993561999369043435358283691208386143564422248491061099974577794079415575463857112456762648023354009857271005808660985670895753445681750756700061308637557822040885147450051063858355323694886592620513227496834540418286466020935561845689699905197392692212276596389193679305540916371930761604835595742138471208013831725079525214052735224210702128157040257618284051762886208974832041022738704815851976777030685581519392859417738910258985262184486332539282095697664524283454056760578005885560257252289904019983822145755816963302131592677622544047902578096713893677105683054357565458219415727014762298012383512518057432426160517562781285016818282085832797874838230100562242020808005940235167016271695478280262696807596077468335060017307861282661462503915331266414399508754377479160709228040897739722842946458470797577664700896562833718972765756012373798961969397111358219428610296584985613479105516337991371625166170763984232256464025523924787757342577598856149279701701114944132342952930688656450100427866793112130805884446375760259117516620237052031695031007424053175172278189868207039118392200232404682349956552524552037626539893806193077351004155178403657577359271402767197946339567510696481731120693057329832522496306277420481999086842481327699862444245525660169436137417637486730626546831012260719033938261561130407284364230774497008857674431572482934166231489272807671838140356562489563916493649916464229019626948316403383012105617681595067121441842334812752120666675148213504794976292760878712534815469148125790435663272354354242949461683315353459427911236379582993455173716098171370667275413269244379117427912445997053621199420444523658842794798383926294618549973626604028897241447987870815207651936395486986005865572928208502055323082938564752977402615283232834588629503150034887496763417898868191044913933495273589848892406540702547215377932199790990742829808188772810592911556990314867621755219954370032806482734772947165051799059259375688180673052081790112777657722464314387433247719708725478148232706316397667682176285207163004830451041414150361763961530061444299950112979778682230671381588807767778935940309429119426571826552832256366001173941655505747188082205029331426855907931899370231968967828138295604670906300780497820545971514039651900442422298612849310533068514732310138989767699241812582323775007545527614284960678445769862503444260860460743155669624614101155211149156042076928179193216678571125418042278389492957003751413272182231101959573166450552290849713824887916670462483645326078174748992108017977175342288324886913315702284895205813178869834024687811785858924109833463356919706087920081574520572616106509198131731458188340553330440641727371939721903544000223147545188990966827202973292788181800619257275832862498432267808872714073518104559339178433429587681800379046287503307369735116247854917245082326454952714135391540991401622359691560075840639689440407758459312297330343814243312045988467903296126667048075757002747452299266087924092715883748936344436213071608119672341758325657097038276824237809729856247894115913663794024456671336936)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [763347065630008483196929464869096269256593120294742638,102822357619,128159419940173977735015053,15165884363526664913933218418854405305583413906,3367308141019678125708655864467,114096777943,5174360963117194696409208404110017364249684697,2436534410725430145578361465562,253898207106860092090805680269757623013,233954513109755637540777629268199647974,1143497889088565393482041514176965710650688576665823976,6204251408000324397819434540088873963841783298061612493569,757354908203175513637917530685531664127978906586721039,6204251407998584809020867955858217002325504147354171616040,3729330174547209001,170161711725259698357772349279891401593,472846642588538,225993748123297664182642430146966596481,4269801720039975811,1916598574063458259509621684160089956559753,2535602258996902140193845062540,4558164054496521101,20771653705711036570010122649643921,4486062439458417554,15165900697084577683212991300057834766845225879,6204251407998584809004914542610920870759607316790482185207,20528264790460131840080213330144250,305894982114204948635266043,68332204823197400901771163509756223108967694117887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3782672562673875750436786127016953823465745645039830810359120000327378259304940369808478771588883211400477625096702838744659201641302150250144187267857145452097168814915202502433988868356801709314807063481293859812309350506321833940339978244625287513871253163402523847376097828087694228820007213773109394116118375539664237205215303859607648275381092012162876995870925940143609388331860436039103750297544302330593972734773509531150043402083471675427667362803766455858284266559600650894356337367752230258067655035886213062824195202004241171957838115768216678543467603442111096904846279349072161036347187496966727235068027368449626420962250145480629458405460350928976342578668845248943518918619405841205956316055115858812678551928730008870172118448187699869014060808670202917388695412483587835359788487387255760031428879135494497081107031360581263635752699002000769083214611056373339390954276402497994903709156749665428660307872374226335501127040438093523406534067969029336355889302465671816666731006590052305809331680706146027484419567082709180103052029939564072336657560551939422332615746747588656273266932840570064176908167832277866137910890481434679421962182540699256797927676107371504117414854721862429740382799600174273270901174007328678492737502260579282768344993540171949301758640155876962013225527751733693395612030893837744416058006729338044631646560521777204013087130526384625450445506269211827259205196887104574359169334946662113414183574310346023382742697815988683733014990605392101265902283555688915769863069430906991102328258530071695913893955841226294134341067517777008260948632888481766626122491101264033940792473845538265425778768943297698656031501733924378791855165859659022852622447643244280783155901735717071275427954825551643193376908372726059898348399824219077414509616845657066556223894272828288963828133263835739507906641580852141954576552693150782225065489665007791844068929418647156626218778914032153249794853403602244424905073189893215253193835206081128569068878454592976862020039589698159493148232793290798216261864994098949949838295132012754669312082837221508249073084591812293411980406900092863236861717005840642824373916972699150192745412820559692906500323295565488809653182008413346589273320462684412409561983117889770717321106662819650873222476013782204726838252569388416625596450734514719899122017639653821608645146236728464722944362644690378540231614882230165218394842756945145488173580198029370936562644759485842433811750303009878134896914979997508539127602416992158876080980880356739182424770888685209377510055513086762240509610047687188963736758422828453808856427719150369043405049130417852089352375300795714791831716969993301995456495833936308116772268672181488263585374137582061842477841233534463595476671038406534640681154502473713076632687347478978227682443509195370569166774235033594540936583685223215366949989813996306506139043941)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2476109802223759482598521220184,20771653708129330787032541903137969,302259497341730100159818930,22717170354137377332263135310556339,301058983327531287866420405,27747594227541633876106269963267254,1393964741804221002479084519859043618008250,115706866879,3050424506805154581182138690752,3387157494051966750919270116545,3152895787706756291,302259497341747719458073796,757354908202952247190305434375168585555258130792590535,58441194949686898076872,512428528086219,163513948826715592325604758328233831632,2535609513438380744113234324692,35274372424054317788373,1377623212498373719080254356883194757393629,85080409446566175637804836508893457630,4594223630059449568,421299992220591011485236829257127408317579734532641404074104597729,28559821554692257059485352786373859,27747218134252147846373,3387150244924393752633693908199,265991427100954327112658153,2228558057861086761056303721706,52243088962916358270187,3723995678507222218809292893425,2079954478262363281442927652082,3723878399419406515649801628915,261155133526670056931208447,3733781919438559667073520119040,403193816899512793454501486281000170188648950969249710480799706479,85080409416835059856608916077070036336,3477168185889271153,696981374102783347463882910898697907350901,2179007819424666690570567658870,3050428136091370625695794998647,502932032605588156948688248,85080409278156758284847949072724274554,85080409446555289696609179166680165755,2864621454982065532,1388501613280131897312077593726989168684429,85080734133502651802055275002784918927,5709649635920062280552764076766525960737664404,30830530399284500837738250574933397,49217995226967555538626048012401517992391603790119398690663830,313126546044700558807412121,120903798879048162997317018,10151633632257964753967335595082892006427267026009473559970,151279871043618473493724145106590477321612292140457,85080409327713050205361769213288132012,2535609513438380735317409574363,295012731618618159744036316,419654487050187746761391070629758564890804768386219533394965310944,20771713134086034446171294494174690,3377255186353266526451082472932,2535609513881156660471224085992,35274444560822589337066,3723878398533872664346716024299,309520579431803472500272621,3260969004756774382,37635663806857926159856,6277865081356184566142751337950961747344009166211897372154,20771713134083672740419935598292479]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 10875428023786119178455893370752400449349807967984889273666259231448269673947351509788926344387321376489390952610096167150640923199574358988429232733882556704227769837914456420988332570135586192266723372487149986774393441813599440848180431205932680907393177053777008822235913038216844126883860956380293842461407439849073803060507420911250913316631467731847010174822826802613738022185747484848275219966078423398781070833467001704834781744113360227167945409677107947858757594711740270995167058138474842127894247846254315834172134046418876427764763229668064913258822538315047607081430645597744853621446335569268726958237893539813594176699776765630940767321966041293118580698907228332864199684060866477110140910506310035309632554554109790313119216509870726803566469080144999227125390232873870396970398774835847115509316135372000009354669252759793069708826878149684090038067055869654891477405333944650491956039382174501055068716313199166623345220433023777113420450389210504643213662080257575166466375553119962125788009223563471809493476648087663694918144303676909483174242876770750465213918641184830382132816086124887694523625820867938190387323874994342450204052408162153091127350366357542961154216186865235509574379622406741768308085074434382813836049268010828886309445325276570067219938039605466872758370785637445894852761500889121242549828528229046309716221820047153978899800468558099073823427751286479624678681848891018850520179947047993800264814669723279203927842093174490092028282439741238153036673470822992732581049558804994606683811861370593646686201251848422461816202200470355557771311034623375084917879924658713172268321213584196086739085170139738226611404136229181099683293910629777125902149129401016694420807808287256209711977767325037176747538815172161505794607403872435950200266818886107139789925267706033148755298516145904610352338982769989185806017772817383009479505903017644702969226846695601575563901922438544126496937528661199434213605855754010743607709520690233311399085235561290669935019390968567584692778401935613359635350712145864420704516540776706452613738031583123746514402097648120258236896646234275336506601011572516759440706397835505479867819273955738477219581836811520367684699008582558682826335440391501594828108415150862221000272692811240797441125401117660033507003680867157397607157453575345412320840420924814313237746642124451954731525010535315419933718499235867073179852043687006095396324489020236743032804798504776938800668614392822610310214483060412693899648767489270293189286218617136999329067665011024578890118267511727827092678319143585685637560211224688255729623112180874565988533387878308667431394580281493217971411583382580529311517110502815002763807603337731946549253983109473850317272621147914950811474241830867320359510949614462832396262674152503564259905868992623025013997125871188621909111981462020568408534858888224852383761682423587837593878911820307220879277471329749040734446808494262270769402639484981215633522378250687448995933887684791634941)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2228553225847157128276899802624,2228553225847193157073919127042,1388501613280131897320932553352704697347593,2535592584787088904004961873418,26947451087342188430002920065388031016497819485486391321662094760634363409,275160580959274943604685319674408873491,20771713129248412454085742837116437,2525686645587860679074663116313,1393966071437825365387176421834016080834084,308311358410295443220344357,27585225991437814779633172836822566,35569538438201992588841,37635880019229707382315,4594197233455869487,309522645683371894986714673,58441194852920746946098,696981371668616879535610481117577068817978,2535609512847940792173610348093,3773381483992360453135567302206,37635699906023689301568,120899075936034172304502339,22717160465124173262914251028999749,28883300214535773545686455465160262,3367337157157936372267916504647,294999742732520198994538059,370281917947681127654624985112145955005719890063736914977359277645,295012141214655439283826254,295012731618552189046369871,26713858069393739001426,2254113484646190218856530814700524784463449,130939343416618824950044408346765569626,308309292032646025866489436,3621195402294603357,327668424519263,261151591571659518334742112,29856974738309073029393002677153380,538787542871654,20690543876752105810274801710050920,36602664210315654475370,3050424501049752422387882274412,265987294813891301225672301,15254164748946138554231537517637238,2047343430893508856515712272018072604028537,204710523310068134973398582521862106748,332092512808574,272040188702045547884981887,10385792154261403776670171677896321,169496123933995178130812131365122748046,35569466310229545758351,30506893262560675186602127021321872,30506893262560675186564740404752018,9679220397536312097135554548405518147987615379,464029343231636,464016995135125,36011575443127452577432,295006827147071980487454362,3909313615108517533,3909335605877943968,3909313611885719203,295010368921859365391838886,3909388382436470441,3909388382434504364,3909388385120890543,3909335605878337202,4017487970317315764,4017421996933459639,2720464469087760058,543190959206076,3909313615106944702,3909335605876371137,3549129003306856131,30108635455094245338821,30108635386924524416712,376348697252125282969011221499142657226363286293352583458278133165191103655627,3693384928871460557,327677014585039,3261533665542217179735514631751822620423146612561507921618,538792912629460,538787543920342,464029343166167,538793987550936,4197618765568028379,2416732202847744535641564786398,4197618765567110881,3909388381899206370,3909388382436077284,3909388378676408038,295010370038993982719667943,261158675986180504375537384,309521317409705596817256169,538793986895595,3549056431244455662,4269685152475918065,538792913153779,4269863279803903733,4269929250501570295,4269685155698978554,2416724942208124122881864773374,4197601170159841025,19797929617176841428231210399313668,4197618762345885447,253900693057180352771141384,551988125052682,309521021829217316309446413,309521021829358071515524878,20284846005062992234076530401062673,393660598136594,2792522055609626388,3404848873453006614,3404862071351160601,26861179837974454251292,26861179837989486636832,26861179837989486833443,340889142701860,2792563859868561189,464034445012774,2720464469087956776,2720363298985619243,297428516934245598341312300,3188794843964256046,1822441184408178196353467166513,3404994014356582196,4629973125887438647,3404994014357368634,4629964329794416445,4629973128034922303,227298716170479831587106627,2900529283439931206,2900529283439537993,2900529283439996748,4630107279459364685,2900458905568948048,2900458905568554834,1584749446703605406305039691606,2900458905031946073,3332927624225501019,3332804475701964636,3404862067592539998,3188689285478362976,2436561009454662877050690350946,3404862069740023653,3333066162691518311,2416674169685748197033971167082,3333066177724297068,3333066162690600814,3332927624226418545,220749432961291041791451524378479775789964064518719154206447742132788213985143,26612115992504192394536138495111033,7181536916689012798991107872011046213898776443,3441027209422122876,4629977526081433471,3404862071350636418,3404994014357565317,3404862071351422856,2900384138241257355,2900458905568817037,4017487970315480976,2792522048093433747,3441091004450418580,4017551756753842069,2720464454055374744,3296967015181266842,2792359320372522909,1862040760768021310176846819233,3441027207811510178,3440890868369665957,4629977527156748200,4629977526083006379,4629977527155175342,4629977523933949872,4629977523934998450,4017487967631126452,543192569819061,543192570933174,551988661923768,543220756852665,3441027209423040444,222465965343991384744144829,295005647204031185825705918,295005647204097173703241663,27747218096864454389696,37783111678449780797377,309521317409705588227321794,229723652944902799149248451,20771604159083880686265386021040070,309517479982482315373719495,309521907705524752689803208,309521907705524744099868617,309517775202445088764473290,309517775130387494726545355,37783219778036588031948,309521317301597208548683725,309521907741557939702280142,309521907741557948292214735,309513052187373504032681936,309513052259448690256654289,309513052259448694551621586,309513052259431098070609875,309512757039468324679856084,3404994008987873239,3981597723841146840,4630116075552387033,3405128185109557210,3404835679313473501,265987294922175630145368030,265991427100947726281355231,212794558642941571084333024,265991427100947728428838881,251482546378114711788466146,268409573888082164520529891,268409573888073368427507684,262354761052225871796809705,34831632582670418063338,30108635455098540699628,267204780931709796950388719,30108635455098540306417,552017923551218,552013628583923,552013628649460,4630252431102324725,4522135253719855094,552017923616759,552017921388536,4522104459341279225,4522139643713368058,285334240503034159461445627,4269929250501963772,4269929247278510078,4269929263655694335]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 89049628349487623937216424234685927488173563230355713230736777305657367056301970784900828286182962667336891884358808710849120187258715690847201956818925474655535637648100206137103658041958804577503268778497322691667333990340820483030336259847520634875950513321832760653403277524064801934951610488482709204784700484808849249163306208578778366009741033092531170774521086915855870648921440424288844424546463822765243546632362530924231860128740415975615079253626698113820187625454119624968303130592819812612447696195083638123088019461005471117488072896662866006806756436978729802051855140019258655122004359395370288884671938584989787270791674211364629101977346087543657417998954713589985196057573368814687725156412631876569658204906539277869222174649211588029237177638058935704219766732731160643889372064308368815790303137313626329688921084354114029963902588835764283103591010563298517844128506131387234854015176003444151163904796290802993581558934132743314956554409873332749754185456285711641967218148124655642593044927921932188267358575450843110208727384894855755562580625271789108567934516214236458573750739231554516704215173711802035777614058241412721094966069322471255343036727216981341334006289153621824920986389363169006544953892548621272887527265171591118155753366767305108686641426786824267764569535840289990931400479951038784489542089061512684636730787640321469360185238464283317414229136307583055047355423330360259456920377545281735247993263318889584766011622839687773654849244530620869272381192209957025485343926886149317125448874858211407072320232851786767563966633523776561304695537032596638034560762456534769496525131791957559312153217956223108122900074544131421491156080702140343122601638365900443912833219936594729834695323806557780940799882157066453402336636740932175109852718184086447583632554534970468783475050864377632771546320639937954595301313509472835351692456007663565324874697904098136034847241385219581083105145365238896944409427464013366490338459036487996925038182390937115501326067922523125096405700068182953240973079521921002803365867646755978545158205516474503592021033681326389570952871773764021968081137004176965727193334424114562459023495480394583336845960436426843996579739408197773333226169366186463470191595704623272862975078750004900457801450816406372154956661259163897844711913211046627370126987565323150654645580593435147235281393882584247115421824676108903011626843379976627390615915167995886642600084332634874297629270659629324255342943554267656106747101838884816960355453785956303941592832192509203974463759771013391168001537706030052972107948706374817634314351523706111414453461388004843610557953222711359674502414955124574977608231483860655525929311762882678093649931437766923595792194549433458505814883731539431699977640450820077435857380123564360112473120462143967822681133889157169612287584074175832204526118455061404881124079059071222383476986548389985281232539403388693386676287033321994538680043445052898415727088302196104193071431417205547202255677952707871576385130529477345698979351358520192072898512620461562480624172313209647930985197193978912483866676482896694976199358990143157041645756544471440370573977449550490379782008430498199581802509107185940146132027112687168712693710888312028347152009475570170822310000455726995779753558886884170857423915260346382683725544547135912600368063016719036899677111124257737146295389695280979978158582477874485100024700501495495731651343120527122857288287045879262286567040418182132991359772755282449010654962726794206795962273692665594620612489465119963938557534259110707535369083203939518837635973553821824467353289513293668306430520421733796714392853313998526363638722281546904444106972130)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4269929250499735552,4269929247280345090,516831403192323,4305958048057798661,4233759698275676166,4269929244057284616,295012584026615990945001481,4269658764196851724,4630221644776747021,4269863279804297231,4269685155697143825,4269845698623713298,4269863276582678548,4269863279802069014,4269863276580843544,4269911669321379865,286545526587043738820194333,4269924866682531870,286549955228785302863786017,286549955228785299640725540,4269775323435249701,286549955228785302861951016,286549955228758911361658923,4269801711714316332,4305962459794518061,3188794838594629680,2540322667446677553,3188794843963338803,2179001769039697793960267755574,2468265085219909688,3765255598414245947,3765220414042157117,3765255604856696896,2139341748600321390945778544708,3693261764239568966,2900384138240995401,2900458905031684172,24794892168196845514831,24794892297952102756433,24794892297939217592403,24794892297952102494293,24795396701117885362263,24795396701117885100121,24795396701105000198235,24795396632935279276126,281713661005989285024936033,281713661005989281802793060,280502669871779273676959845,309520136601859309996355686,251482546378114710714724455,280502669871783671723470952,2540322671742038121,3693261792425685098,3693261768534929516,3981522957050458221,3981509762910924910,2540126954376933489,30107626648766975094899,135596509685301224903184765609305321591,223678138114762764062601338,26861179736819384496253,280502669871783687829598334,280502669691635288582140031,280501489100014571170836608,268413411711666180753928321,297427631382417280946876546,297428516934219210062246019,297428516826132819005354116,481642737184901,3981663682459218055,3981663679237992585,3981663689975410827,3945494130235158669,3945494157615575183,3945494137751351441,4017692479480082579,4017692487533473941,4017692479478247575,4017692487533146265,268409573888082166668013722,285334240503047360043430043,227304030166014491901702300,281713661005989285024018591,4143749286165000353,4143764709392560290,34386910944130993795238,214005550966207418919858345,33945342142012089970859,3134881389465743533,230931693140550125918073008,3711348761387053233,288967807336567059718844594,4215751927169659059,269622632606906276981485750,269622632606972247679152313,309520136673969689182351546,309520136673916904034283707,3134819809297477821,3711348761386594494,4017551754606358719,3441091002302935232,3152834207538491586,3729294959841915075,3188924607005864132,22286062947366245019848,19797870205722967851824703669186762,262354761052225875018035407,262351219097215336421568724,538793986371797,3981454772028715223,3981632903649833177,4630239236962791642,3981454775249940699,3981454775251775710,538793985323231,262354761052225875019608292,262354761052221473750298857,262354760872077488655479022,538792911581424,538783247905009,4414004872534044914,4413934498418929907,327677015372021,327677014454519,327661982068985,340888605831418,464033908142331,3981393199377559805,3981632892912414975,4630186457182515456,4630186459329999105,3981632896133640451,4017696910007611652,4017696907860128005,4630190858450252038,3981659311526523143,3909584125302157576,3909309213839208715,3909335605341073678,3909562118963474703,3909388385120825618,3909388385120432405,3909388381897634072,464035518755097,233961733657485314798940380381366464795,2139414292856811978797349843228,3981659314748141853,4629946733313405216,4629973121592471842,4629977519638982949,4629964325499449640,3909335605339500842,3909335602118275372,3909388385118859567,3765255604858532146,3765464512067809588,3765460114021298486,3765460118317052216,3765460114019463482,32173914188804359434557,4197792511221313854,4197726519855427904,4197862859297272130,4269924863460913475,4630212847609852228,4197862857149395270,4197862859296878920,4197862853927252298,4197726517707551052,4197726519855034702,4197726514485408080,4197832090420261201,4197832096861139282,4197832094176784723,4197792495115186516,4197814485347742037,4197862857148477783,4197862859295961433,4197726517706633563,4630212839019917660,4197788104585785693,4305953663701496158,4450068853925097823,543207871754592,543207871951201,4450033669553008994,543220755542371,543220756656484,393666774577509,3981536154948088166,310712679785004512639496555,269622631183768794732409199,3909531332636324208,4630177654647828849,3332995813542211954,3333017807532863859,3441165780369027444,3333035376365023606,3333035391398719864,3333035376365941114,4630116081994838395,3909531336394420604,4630107283754332541,4630120480041349502,265991427100934532141822335,265991426992848141084930432,285334240503047353600979329,285334240394947768404554114,2476107382894164710101504373126,3405110588628545927,2900529283439800712,3333052994590617993,2900379739120742796,2900458903957942671,3441156977833554320,3441139385647509905,3044734649991180690,3296967015181070740,2468265085220172181,2468130931916419480,3693384924576100762,3693384928871068060,393660597940637,402469310050718,3333057393710477727,402469307429280,402469307625889,309520136673969680592417186,287759176700890805498818979,309519841453954130643530148,508035310170533,3765460118314430887,302267467199971058545209768,37783183744840985620905,3188911412866331050,2972668238117613995,3080825021809439148,3044796222642991533,3044796200899719598,2972668251002778032,3044796222643253681,3044796222644826546,2972595670350180788,2337513710559445538330243379638,4215751927169200567,288967807336567059718386104,252695900208876776013214139,252695900208841591641125310,3044734633616617920,3188920201175380418,3044734620731453892,3188920188288905670,3188920188289823176,3765464516362777034,3765464505623523788,3765464516363563470,3765464512065974736,4197814496086471121,4305900887143363026,3765464516360942036,4269872090124399061,4017688111767106006,4305962468384453079,3765398553447903704,4017666091199181274,4017666091201016284,4017688109082423773,4017648513778921950,4017666099254079968,4017666099254407650,4017666088514826724,4017666099252244966,4017630922664784359,3188858635233538536,144901349133823219849134191889670353388,2179005396702870815664835015150,3188933395314913776,4630120477893865969,3441156982128521714,3188933382428439028,3188924613448315381,3188933382429356535,3441165778221543928,3441152570391802362,3441152553748607484,3441152553747689982,3729422548558623231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 11867567479146213564041482167259807503163445022616207072829166655204677648999677910460626631006372565205523087815340366738447353286446023368419930965657979078111261993031827096644298094284158925612462467429303358475286193864127583612954746301196457305028755367774553978200351719968876711067682803124463101281824543996788620079531153105122161195708778695688962613763963521338840846833927825339005762034578902726294473372734499320195643002111711731302303694411442777200927370556623206345792314729319216287655115075643992452806469855870793222501076650187862325992813863438786506245233984236007265518316845770009312206969999243437861942191428293068840706171011104318003461313017680711846000617821965395045507699618144622512935312349759567901307435669912402560627948142084810779407017276282304593064510857403118597156103924906147278927171376698476654984438826353757445740355974744177782583139211924279218277012770425184035790345732655102716019949403669465053007056629827041212905272740888249806782665423334426228765518329663975905646280249193742502847443736892725928860538620961320381552948496907008211425496826513235416663610579972281211213889763328989449606337297407282079715975499754819763900383685776608574009774081147168303444230127282456525224764621488896530229030808390218843916229530076350751001794788483344688285226813715872754589780987518078794154283806969674116321762707289603456276333757381469058380285001218416110864717300518248597416407202799071103712031107372775502359810791428684396190027784304080623291074608640387250509222542365703262263672749218339885222290779482111585298320728269689686711258481167806168863149116728503183519766559786320949747144678444293429682240446195235601643121026537639143751783092486075749234666216260924403333006293321403709708732717983681654383625506667826363335486481283761674818798618197788812780828385197741545401406453352540938857884114775002292896119370923290099764578908493179650449360605677586781997239236761591257728805905969632872267438158135910014021717375664651238939232201762911232163324438808668038864198581789333693954347162394723220210505185809466623213493130357491290624748358661135811122130598285479096615876423043755746834206057757006494149379060853527664004979880648917214692196961399067839798691370556252503989553591991119144730045330000067857656161747917279186802798784591846492925669941095073318847280266825218074792930985883409941374675492364279986261463490073599714839030948716426104065793098375073786426297712485441761405878619104714599570387191757612015166404522757656009674355501180237849018644025146309395946457290221678161091695086185951870658251772074508832105125022540497961150408421362356122155744998399432098361649116391151544760920844156087813277774214223550967971176213354963908136184988336859407144340920319145180244660983532039282412313177997918726152446107009509578446868930149658772019900664907707073816095297420504544024890170221276825682361742180728796199538889077363540177952504248777753267840174565146155647370721192581460498378669170392896142096824877801117022486992108777888062045010623323844153126957955272891364163284527209570467097663459124173335982015014689917830102198531771053051914224205897654709896597490626373857610862735801708286529233073663902452611306379629132956787046300529008008509877249745481348975998966328143308210058881187733752783655623555975111342137005537713939952163310491253097954990499105481311072933470428209432792087245515080867197143674457439954628506529182654597015593687763928879298533818772932054360515459327205423615395119216648630511511773961775799845924699816355864871815087650428802495419692240639329240606899135926648108519551673617964067359449995329983412235038188539746139995187827705562173029425311159619457130561229513511814200296889606666712037771839741983923370860209825169496114479069667004810167726045122295390884126985709806904824616726077622826378756860243972508840660299140565501)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3729418120178446848,4161781306925265409,4161763684406014467,4161781306925724164,35274102256442300445189,3441134978205757959,3441134961561645577,4305931677227495946,4450082049675440651,3441126189897167372,3441134961562563086,4305949251964776976,4305949273708507665,4305958076243980818,4305958076243522067,4305826106662466068,3729365358919299605,4305896475406643735,4305949273708048920,2139414284150363155545570816538,12982267467400806311717228552008220,2079920626715704056644019040798,1584734937823747352389596230178,2436561007091750084027724608038,278081128469113808173675049,297427630913880183925649963,288960574339203587943445039,261158970269240612908380722,309521021829217317921042997,2139411874859382312565744087607,2535586537648440792181857595962,2188929472002606168336065114684,227302258882196275537261119,279293744088092273029689921,34388009956585591943747,12982267460147251430062648569311813,222468621639056402794033736,227299897410698060177748556,227304324917506126621848143,253898044223660269723977962673650905681,628617437096413976125208966921281306320816194844504659,253896560878381844193489494,261153657138559822728278618,309521022027578026697699932,178940503226575527728788064,215210638998255837792580196,222468621639056406016045671,2139341748600753815682359767659,261155132806010540784628335,2139339328978659500904604512883,214000090081355298722165366,261148049256180663871877754,1584749446704686358186202903166,143569605772624238988365413941470868098,280502668286327467560153734,166828499292906827820227497280958902919,261150115507762287208280712,12982267469818657986979681966961290,143567333845580147722294597092966445713,2139339328387931393361793921686,170160981231656687144048347234068345497,2060181287704068120257170518683,261158970233207414619779742,295012731600467404611924640,2139414284445511014554293711524,261149820359863701973775016,2179035627817570763241108288171,2535596211121753634608466637486,49215616443672878830425602277420995303233876355909622264378033,355454698479970845678211539661247762413804180440953643614014419636,709458572396252800792399646074101446956643868134388406,6277724370165843471061116714369653680199899152738939450065,1214212565989171554516800363926843030123219,32470161141624292913877,170159033932141251440337205470414123736,20771623968550035493797628031808218,2535598631334360073257549312732,2535603468218824695829374120669,20771663611648611601989458031817439,309391819490207008831277179664984205317619881991122739119406854886,193440528647535644902175467,32468071220708540953327,288967954964510066754925296,1393954106114065040293544507804626042172148,15165900695090572202071140444275536405828612855,2367204931050850553443844567800,35273904049691459269369,3723985993964836054261940630267,709458575161567023363306744340053627825542249139024640,2139382852079269301783479726852,2476109802223452991498623005447,2079954477524385385892320916234,421299389471635987807568585875073810722792037668943336407252644620,2535603468218752640433017271053,6277850110828690433699075037393116337434977442547296252690,34536322565486465266452,34536232504485276037910,5811872652448824060516110550791870574097408662850054533925,2347304792507642404501835002667,34977260795473318556461,2178967919116730649118830900017,3050356800613450082207563690803,4522067079435596596,34684058707055683253048,2535552680641041085551484875580,2535552680641041085551486448448,309520136169463166354862913,1393950783449644545547652123200559959683909,2139382852079341359376980783944,1214212565989171578701220236793348524651338,227316080436573298571631918611824423756,265991427100947724402307917,12982049528298380028404998834238293,1916577303738237712725997696316850756924246,2535567196014765604528758207322,2178953410826303723212551107422,2157006383066173950959738602277769743807282637777805181571272016278370,4449939106989618019,298632867258570470497596262,170160981439526634759410255400004006762,20771623995146403237001125813039981,20771663582629964478425108410545007,309521021757291681923478384,295005055701117575633974136,2198842661361722366229431202684,20771604179638571621174652308566911,163513948826649093879038051512513999746,309517479477901026290971527,15542766739536462782092621131843077357417997967831064919403600576372522721084977853370,2535523666421370264075031688126,37044827386399963755457,284125609867331494414267332,309521907543375366842168261,15165454163532204073131578925150573191020295112,309517479982480116350464969,4269801719767413706,253898044223660269723977962672308728779,35273453658931121894349,2535588959633141468272687068114,43390466033234039081585989692684280869090890503446998236410837,24351954225629182440406,20365975776477002337445484609942489,15253837913429559394656975781245915,261155133094205713235588062,33945288105411483808736,43390466033234039081585989692684280869090890503446998236410851,5174088100542846474966731721635408481579333037046643438564,332092513104869,340888605996006,2337443590205144230533671564263,83085188219319142924822189584050435057,13738544073474069125600190647202798552849462259,233958488471912458624851263858265830390,29856974723800044570442618959868919,1101566310586167159049048335248823559473906469047809019,2608795798127035726942528457947658912499131831874952205556664550530290332696851455]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1499946905346036582419520535852789990520775561730917273193682732521038540836779485378665871655256526442463610788363305935330122086180074875297401558467311411526274401795804162322406014462804083149631497244779133935911542640065884650552572397073324134432201469741180737824326956822067979178125266894063969406447077996389666697477209321370822781742162458741569703025387512199015554455074198284035957753281743688637268191747260425826274007247237255412297082851680311358542719474897293436330793031723186117022891750215476872262151655516981626446135114928321991806775262726948735032660299452454987628945656547312709207604141104326916114260049740700354286171903462197908266722391477809901838564985468485316951623335162623518543904846986076503592045525892167917682953742224992076693379913245347129109134478921872737278569728182810793576860596556846634802513498776545711515878427328002637201438817821578785972537932850915747388776896048971119666069329466225717821688635041868048715928398651481649600256668673957695074818053253986126849344357809540397413168448356044263589644639721322129425705341619974389930349583269881841121926191824005042486531046224811698841801404577456234816552412670405212921196317154183238886809527441883871013971103653329085887701400562811617834692315138116224475055961731851787167901745429651942618795492963351845528058350446866007482193364241813464717576123635190036094142471753682018956471721041201641800661339903981641376040419783854348679964102067211247489547298080909597756541064020154490889011447900885375552225531562947355388451470866797368450826459142735889187466672414179582499548630159023918889190194677483456762268588481550416183907748040616770116249627532565707430939752505557128917215076078448848040340403641346232621275417473946809283277039889561675485392424571215913012565109131831058297996452407103733241283660963570085241129234632130764879814592595973571149530514300704109589756169063044020745853701079028620162867146902046397876752606194687997802965898645606411094866271088621372021599904322099534564641380188451663190886440785872230588032596655459676006839784210283363254180211245594054447690657510193522272448621174805204048411176109106199493556922865932590123687180327101659175127053429770816608660490013598982118610736961762164566488334143274688563874748928585473463962154322986648223364285973068908265959629885533163517046007182871095445678510759949429049603256147016882078751405293982048462912031466270276819724173676198388892253357762013065454974241269744006613687470143947722193330706620450631853079955638227194077692024074989029478158390410835097441374067406348072277021743876680532792321591030630576944759989772310213803235229696339556206313915983756689556253892957355868254748133240545112268516475101994942705287376643755891725558354915982077809655050201188483020521719051281046338306205559049563977192377455327877286558115297534654428404046329186421313423951395024044639496357339559584695041639451922307481509665863658554704106451938544072791282191919353419707605478386855981873208882379221009756903746154863290909474542343511075983892376752537069120160376811535847930878234969088552524653365393229695844217588758425731626282035827899057900635061050551464614317558588538713215062754360874863286566043262920492208297005212133299029870887719236368975025747846125659453094243337213)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [281706577618392367849550897,10385831768338971542009828029903924,2535598631332954807236491752552,28558900509164714169729300489090153,16877005108871725987103547402499235,697485954417884962790712931617676081155576443226174702,2416744296533735573023362299120,3723878399419406515654096598257,2297877871589615669211180840178,295012731618629163450250483,28558900509164714133691718383449332,17850550866327872476104103329412345,1393940811561922637386066330777558029448445,2535588955499953958034035717375,36454964027177931060481,75730094260761243849551115246575363481278797402637342599820576,6277760305571625719175003537745202733490287373746946454847,27747831922914379166236754385319234,555400644403646428804307893589302266049863,1916587937562055419904715625452750540649801,28558900489821163078004112812979530,696981374021534855929304634939154931463532,69792412859413776463745675897662667812607152371061,1198452906013359217077702767998,85080409416855611595542364773040043391,2254113484646101083546334440602290145604995,28558900489821163078004112812979588,2535528504486714880682568463749,1203363411144443282389293368076417704146314,227302996751809671010334092,1793047097233901338202965564041368116367212708774691324105628380968399,4215789310565004752,86603829964920094075601389447665867600396072924635,397755486299115418749253084,2965903521993067404925475444071797642437521961937787752248719407101410,309380570850451170669481173287853849086913116127286925976128075251,11414395229493532804801525097478159331076642948751367198891869173206585817218809738751]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1407356088809529436860365559258575350891827095552890867387304013415206214763742020918180829501815113282038631245447450684330070606256494827868532381011682610168763637002723278178591099801194773732373177823918237365946109255378410193397179893971795144566816281169048428812968840041652611916144369675640355015043347686149525045386498654022912955141994319057711568635765739414504307619347397597613364729469004324609850880325634848601130425968377645108884214410748082594024951706091636283927686260060546971998451874485174914868647747217614759649070045701340902870983788055934041854406667262667659044627815994577798905093080877190524062684237525302708364628998300025924691771566886151680745611128166615750643222856427399283653601963038282208221858452655168931705359321017855485191641125818949549381702796771443789489412951339492353861684182609070170386022064752145104173566187596451566568395548252515507964966193577556349367521199015651482278486104365060386965946690709124702655720328444236096135325454494540355362345567690814208197920171309680588719917967992089701056822242068921701341882577136713255442961744674854064686926512111337805063543570366971298891879166558686198643673493454590127654671362154753792836716097836419790483118743498849591794014930601038435519195357221269623079981037300860288829806790630436328634892264537489714557034829440264684049841369869562066932579552374379313308050368383251591995776749321671369128430925457527503760427229845021365871303075214084032312785144625528804958960619295014571729390714370104482181223105531779748452819156550859835696430477606803878651591209341416662610929299616507788872087697587839590400827891918021658320556973039161166899514439103524606711696481113592621396934685870001628195335692696377138362655518693097415587354785887678384310743021750389416542432486025650746136913107871596532002724474849605988870942850744039128128207308000451682295278255963413524448720605422107630793127947161368179536134608972817897297861566485825806034077859626063898296932513705989669036913278712898942533064062056125787275107999476956365699533290535081652130377026588369436850512046884336847349347320928890618469032478332900502451997182426609281125697447539755066571119579696559544892432628748496889846007330333913453350060991008796423512875323116456348568557790998031659630689104540671300680022285623087978873286780927655512744125003094684131517243094968564946364928781970114889205383929495978453406875445202532469316519854931131084835967588278724342654043661916466025859206222492927884960825660752838230486614855954175577022110230490355607440404298658381715558100201398137206787668768995356147076016010542905760778460793103696609696052276563500739270159720094673525461631269750707793143636929246778230744490583484301793004871700871883750201592338803963043010006212613532422638917490278607808386968139130985499383975052460802208324018771872670374363185800)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1053684228925361957267776383987017323435209889749186113,309517479045548845933934147,3451185855823133160940826193164882669770872964733509752336571941041740,1203383350537975331182300942282685817435749,2535530924107241687664913036915,696982703249530646889806961069730915399284,6302184444848712812431662079537586974060630027070329992902,303475654573278418782074572,26718483728258005231276125358167474123231715492562668110624523,28272734580049333812319200846055877428641490696758798407232584900447451054,38483109224440473969203524253006224871991162789418737071834232385644822114417765181583337589910656588814762784718,315253028879084542444115226655621589505460809109354208526600658463738163799170286148286159550961954788147540410120191]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 17258059669964133893820646757905644041629586149522987447069946455628178768299906584631891741762174338885247900053909660808559919393060284922119654530346512368518751869386140853017574187334718375627038533554354637832977476862409194647387024884708291840728952409309774782212458330238251339481103530804835441252885447008803105402638015456933177125613202696471636597257019866625614035194428648187894193770686129347841819386371564762966745711882258792989625485023300485007449893708940446050242217117475800469136842696756727026082454630776766470383749677229750690358677468609976010131981851809451550377134907972308794692957241690313563366228045603761928010056351703067902500772133634994106977446990655729150330893758540740093630674835733630938860230958597669161281316237021272743698956898279994455663047318598817098250390997835056958521158296313563599049872304838748223794400406128087987339341550918530179549932828349244615867531714744614260249504688746218723729076806469944323692622603678929785151237607133571930478152603824223979973609587718311135627161642697716586867953190327113909982558368344079864770291123274919545250126493471447365017755617261042170559086250294815386331083539993528699577885851286362309760136736276626221657873945354767109592008526940823835130382966285414386395308359741441016918884800412819961702093543180244953377790602163728564116341711960194533696857634994943637932794293176856511096854290316917190992925168913686814086845558765034135864302428192181681326606010287208512406764323227678381012614182579533530801363407401581031797363359656460432259260366091428638552618631016217685601305237401735590996069726460853630614830686605561532173931337130425969441473416547563392043324231875194722719686980247125145494414408192216635733515037723516386059554137484150095643773812009341068614065826459134849244856802317136307734714050964489673978915503386056791659123693175931834655072399236738660127798305241885321264621670507349682739165689212400275773620088402169081567139653170845266160924277902495129698327956166051370377548010452266190491036427337107793259883100059272415718916818958893008449850259162518738665052388948516665532039715326215620975546913486968704326813909046980201113888187510459313331066940723798604902769378888146289527951823992348920245397537457722247912257776509942192222625502635210138082391061354171377375741402458531141365266959551358589956334710211992475710105235903924238549750030273381826489341518961685386802290486555461243741361271105793510649309148838383855366697892876843458386188547776584171517549659543984645479792008804820622690689746911052591043526690647092581934890239859880429631382745371109600892634540179250717610581107288190782034077029817881050448066654137312789581520761512337704270574404176)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393962748367885433997987246779476648933522,421274880037041626004646077654258505622118734928023462881828157836,357100202301514590360602279534521835927792036168313848211232405955,15603660420616804793129860280927832508421840396965052120889419731951020293716408416724,1393355174822833360358319564452307019647227493552783938115016311192118909452827110,127823486085848417166043895922700765969055291375907882868314638245600148674908080566581759]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 17869547259058672879050092890559481339481736782649789568226527270584898041624221208839309190677304567479199536701954356103060074238553092013667397778987970775473967215469425718296881631237028282856537894087521392182501777681027854684493182473352913366180277949251624086833722766245726458833774796295047198900502413254235799593440342888374707373819216191503081308759483623118742428371432755892838778838485924149812144069919115646185751220373944260406643626095260671413436523661751368175369213387715890919594267449404014177507330381938445211993596009768292921521017040582786488928628222133023245387210206167157000148359140399239002832527811802329731270862090003867470014166432980290412928078213686249093226493226746112604047874234811939609258893538902786258842424553217725403161697386961331176323556621643894202014147914273822219146406380614206805621732128702216405698389779820507163060815915805070992168551430372740546131940958630370064069147390836706754332895759958790837815482979899281533266731088278483682753811985707224508662903330143751016703621881284948363281297820679486694706550557242578592099248916721768392165822004801673988317893584878574050267877956072818456597802466238112659930913992562305746417609958321108203108028441541452450027398677596472608806323912483802770090827749460164776745506283687920601021748384090240285989995410569822808987188102578576413204931497156836863053850243626557005166116837867553849588004986207210191768616625295168292890852015785763160228367340688074209415395504301501065649887364341220947752384378149169552106715434887471144366708685194734976534304207961619797946015082634705017219721269509262390247836636528872812357691645577268993448017439725341385572408775036219619128395952589721277528504759368740876295251761189196991415921757900188309534215730694201703244549513743246437484294561057480548678229602882194779276050356726869807705833406678571093631593966062565162889611308515330525489603329265570934344612317847918155599926002493930946607474827140886571418283858995065806614405858365123424186737375258559050093931069944369489515973590653950467221864086347151993941427012633243418338043835376940359572336399374159391408104180393498392050628212778032115828239212426434776702678352491713544318167569991862982636877024474576627093204585277633363208313719175988503802839025440300317270567385834993127868771600239501206166089755206635078208425601323198006780818492179231930729032648701761172614942824454467947465005689241312137584178652148737541823103052705535852124532231805140557628432246766169195055078224094877842595658284703281730136048525269611161538651901989136894341712799222530625944933082992882113523009656599444516748195280851759355129128320941337395169104048488237541211625090349888930555836808472)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [25713362812879212973966919576776346538353325827017864584247844,10385851615283155139361445472123432,1862040760769246302469631130154,17038771241278911402116750635217791651627547180,3783299521305050677263940303405,4610165676909312916635479964132359643515462585941194750528,20762933619164918322059140605614401928607427387433535858151288878970321475,1630542601993725944758838138370910447001261931916333432706889872348651435036392086,19148912316904749350100104012774109,85080734143412216745436443131925773025,148219307322186890113778419954778913506,295012730825764712262679268,9318339220644875188706648558524130890985630257109990128523,1897363773656328751365454030937405756205213873119633344707430654680734753402436508,253228318989209752806616308317693295522,28124554516984621722375342188965991400438643112122611841514486,1862077027363117149589393521657,227304325025605711818472443,1176114233660762127469067494392275195935743]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2292371814102538063852754225665728588874420981737450782267409681602302521694931379148487508430745986630950247198755013970739723880212476642649314527076178420197216850763594118987041381589515737601681839171919632342952024460792479144729998786177914159555541881443725419462106856641016833479694122216694985183654853142183972655774134546631858922377741946139264682305125447867458105031492122600313181260842623218392098903402934781666153506409939658673901534549545645052005410374027799437905508742199808026794759336242828072614095146905626567608421439903925882607978292161479381369209019442196101315948781507524163185011507882596533398133068761479017732345254656413172221560506990635111373075986851723717789529739330326192017156667268697680172750654495857835125157802387597129019546314114177075755844415930404569474873359856383003882529506421442981254126633864484103040659419514831917620608579789825443219630760380186248743227807300616803807029291999022318165899767040218504069524810683684062624311468299636061760752631213151618698087023314158920634448972428104636377288390539061014255445465990024522778305797318927624468561694345784674324349447396702846547102242305522063000031027661144597285904226474310698536597070473889491355961137759977261300409316947070897593083726306126533755535351663061816372731780178027113406454480273162388183593314860328600151520289362317552788218794021381065932104043918517334783234130640337932721401745945157464951252090000905960273344830408186611916363905486981814001413128400512765521593796009752628877139897674336934374944227998764781347344530349664397082086593028687752374718981306743928949512984013805009120220817399891683218992519382855671838391056275728109291553347783607870105443399456775936550611680731194381642679188048510853836778922070406188237595188976509001064801410832872167060257292697877415881357201485129242593713765607421575760409741479133807130754490566357040858621273368224008531576009478801468281189139296729205078274378679121828280623661855921787181322147593986604628961295638129053157533222004423682715384082128792379214168172323869509704609833429159033690896389065127906892623872764010086222687453218120150626144289836528979812651112397960438481642953115107229061346146488585392831442577010958165093731337321919026456994896730135280669517303434898854800909135245486046795168156637177661796985784342827667179934141403726186174720254750989698995727171186039932432779802383753480980484669722457231108553125396220436170862016448112643310807566556366362262152935388325153761316819479591489669585193909882108232187367920343014155588132512780616923185909848571725156014207889954365268986978120249299250929818677965813916842503624383429234466067347970945329291632092057098613549387444231788161037735196204465711685912140008051502370831230120284012)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1307410975825811763841018510338,1916577303738237693382446640609456393436163,3268315252937081563728144907268,139582773647307166123072249124260756808947792231433,114634505254,215211524946524076824804437,2535528504486444589916928031839,2535528504485831964019036929120,128623563362609897829503705203651732124662151822436,2179001769039679858728206482617,3138742452291900391005572995645856300090720923737223740640,267203747914057069894876386,2265004514635143648297930482963120938237159,696981374183962498648047078115521352318202,2436553755900015486608018259195,178940502614072778361289981,18743006656268116523824427928141056,215211524946524076824608002,309521022045592425207643395,15701118573203650442364221067878255382579690759,696978714916476474264982386881187235282184,4209121874843481996410426244361,85080896402660028639841881043818790156,3525789856442185996880531569934,1366659066207492733503746379583384257019152,114633653521,696982703330590948569117677810396588457239,2436519902286258062873483033881,297427631382437072156179739,2079918205322091903617055210781,85080409446566175342656931329540635934,2476107376105762890976389381407,1862021415593724234675228917024,2476175091301586310109243391265,166173459780890634394043350048433978662,3585247971820223783,6130643719493089547006949089724327213682885330715355430224,303463109778391991545773394,3733781915305984538622388878684,309521907561303985727094141,605611567831868535036008148699592690417246143145771672422046252420,1584744611001624076851811728773,288967364398536516628856198,278081128271184132114955655,24406300722905002808526153276705306551090355823482753351366022649434488305,85080409585234804917150802399112740339,2060145019929479540642561932788,46773226782778588182942700253644522363145855221237,2188905286107191951920871718392,20365975771641299059039754670259707,16876549540894263308899413710618108,3397062224620361103849827089917,696982703006072400959157962771800731106815]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7346172288823306368935948548424888050411223085888080252503848409876061332534126996765025477428618533504903898776494281507266873150349089738044351849127440430634599620735888690523551133329213861390357852067330969703824923562902884783757358958365052122052167297515136361842149583112711540310209514671454445183684225493557877356136249832003694655619652986561469715011976197400943690892470769337913531459256889332827877175550838083800530277030070210887017797890493671615930928597949664006095198618555949778271373031539196061211051152893663743118096351734303185764086130517070848081591374189407636746305106344517146185959675512113498422366453994810456857247785237293647344614805287825319609590585654245540789843222899978066172013186959732174148299273372008414993766325636984600528754037879460416027850208910516153723182971313283403151403675649191599208019455197260026955917496332023501791031470879204711265552353995912560847591289530793877874042975209626660602873221028188249978558801808113498432784602180598247826560239323322848606772729879843804063337048229551294521174443110581229754110342139445363360819937451864317629307519451691207151586862236307121955243436559040967436921073744142185101734617534521933429976772841368991549674986231348917777537952032319189463291899094204505466943880412585110215522739401577885295096803874507583437389662245613012975214939700798329018492486082473066513465410538085303730341948038268727892129288341869340409534480738302672340722158607875738822920462813735215038784075019096673008803922323806985247759670815923787608686369257311927250338010216704436090276020190876675043337335383507548955305291596687007118295456724659900334170038398420785638336113986340389351885846194292888871708063550478674505070554974709347798699057308484023456874133226346757636336621969136247107345426690036986224105385477093859608615951806273312986900771574274214078207339277496460261268148765075844556961536998544418667059478662524982018069266358352654493999546761683087275029655860222241854069052592768983066965903819930619306344839974298851994849311029031587971029914394606711296546361494352657093796067598946455770590694057394096861159206650364023242001299058142142713364781646027218433885230714335875256338910461817883639042785834207129162380674262297230620954903939142813326964456091961687755054671510543896728041691747887391926798018034910612966569334738783308391690321396157971949213439894418224436055627706099936095792688899097485151158958496672537834383689357154305901687577541707211064827148443635830842818612352838143898923745241777933678452242342068762436688262796814287837668913301741488542316135147983076869654613619397140510312375137411247304966544998956883645950020344617338019757771654548664854547189577458117923860646018503520157540199674080599418151852085971306425204752968774814972445141607377039559631796143736641746212081222537133081137214088161526242995763605863841316785883588)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [822207279377142393703076369439114132209155,295012731618618142563155460,4149729768505872302190252539455,20771049441046023515519247469788738,2535562346734827625166914174564,99064266342,3496097430124626995241842916967,261155131941134673973362282,3496097432190896545068362776187,696982703249649489134168797501668012834431,263574018381736817709792924,250273620558495683493510842,20771524928510009045533165497106166,309521906696472113339318068,1995246702862991346928811116096462311736557726359637216017291611094876,2179001770810855476200010039135,25714049370881520892175461457626239218329115342908881639980970,24295872776418233987082952684993517410158998292598875673908304725768814529,115805452541640195448159533340154669001862421003699108258395414059884166397918,288967364488604090190807007,170157735154665437418877463789403127788,19482031767178800021490,227297536119247087384543220,388376842740651673725360287080623184889724052127900597813127430139,3181616009439058333113571905767911460011445054995076699113631387762686,517439142440963707045167103]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3296412809959647571863826515153122338080629570081589394712838085139394652600964451814267854804704977527838371063134332348197106015048890521307377932210049608377010712836157566283387238970085072037780837400664877986933998846009126632670182077881858876953434703404131025500806260931401665011041238356068215371024046186755606862473117709426904699702276320866008977995759376552306916141938704656686970847113490520737288297366196493165155360303123314367256671353804836159732593000512721060805138771119112772634625822629392575527476473935161192719126514153638727748448560392536814810117290554954680074272957479680874887367572035458828809476358984812232000432655550715557909986597502650064030393009476232833724310279008743417973846234230653422025532033809487007853295954672496414525648876696659148241830597247835223889193250380036168368873016359486074077183255777767993108296037169904070422129412643821533322012143649250884196487084507789393381342277383070445155047019045301410930787244453081769556862360763963169249301940907724736694743562174229620405158070132767123716088603576391001114961912682820296060318030295144320719562072732287728640637899236666074542738777624942613796529426226848619467679716562804737949643541312250842928281429984673963088535754746477477659243021562868232392954340920353423847538082337035969139124593047602436451501658463379078122103815070383645135702403531479354912551213065425495237486783707085861461886259741344472401809360630513222968222293102610640094679430048919639726341191597981419797913178960048038408840850023596288594352484482821503785907106873955860439938965020954219271111970426475405592906338902655300771958665791646570483630779176610473321000679926938393953158983638308716812897692838951331353253223189141835774152055198369987937763652690597581415428785039507474911382478913150805278660125026885294272677531330775922020805294343792514606264537805395090777063216973105565218094707516412686522215028680818944960560262491994707308762107834356004809205752279769691200616505405349496177295500002129751091872703634001012998113396277645247704758575872771303090680877974275021085890497409914615776479641203876858841452368038577006167751671324500527162821450601368359075168989647306318718179200511867582575822236408358288832170005620377196256206245952576911450567879585873199810409209518155956087005147410056103098803846347726270231914142403451013553401929123904368022962658702901425461871597980794304351308608810333321254537787409609162173388487448166524828979606574765164266108474461497220628849073948674818078376327753999585665479742885718752762849214229311025748200216075377248640055689024434738703839258414820941821611733388819285132536740890359600251275473282227371812627789174447227235466095628182629628333763044046353649506646124217463973149395668632056452032225733830012422878324120161977110123655716069725704)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1916569993308789352867437735080220267430018,395143280257683154815965019562824309797128449475264650,282921259344760264836661395,253228318989209753544558128860113289381,1725643944579572281759712496323432147027348554467537295116846575796439,2965804782277616354726479500264700272715667163376134896407339344478446,843988009397500809115655253608614115295475,2076159454562699464001039170744568310707354705439543998011812765810941,1624356273226525499034433765681,1624356273226471383263620120882,1725635715448646148979430953295041458841820337536839990767200875463112,17670263694886099270878345779271842895007992954794705732776727417199149519,1465880602580131108274844877266,2535530924109241540995827778003,1725635715449259153182818944613947662675235319539496537611818494214636,1779567128922988203761130836435836523075632808784349707238780493513213,137387755692004545326010309609054499620673280557567]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5984046482739741896731746958561961244297914322734630758982373789378620603975201344041176117158162892257969469883617406116463106026522166499587928398462983483698906369248568627261810469431633952586103843300987470414929299868475662880825375646919670957507660454830830990327286533348810408746342636249515441421143416336350902521442391747177134757984590647236426800991660957155019925913137910315983728438979787776243409904942755459209968017061777137049290286706810709321496739094199104220685005248348275434803236113236507622352875438881658589192470124494214094114560669483925911224556405267121350986612318287229541505139305251049539708051066921686898613055370562494374514357358374718298611936278921665493159474410840977724805265345295286867154656727023768795049262234375680431829002892261077924245006026788161790527290950063752698077775631764097663534415777184121975217733967750241125017452180265568069934115296334103465229575530063082442687789612263417481091611652887798902850678651261714063742110577665192164241099339980694185578839839037444036456097692762317713912531797565626359370023649809350033837231446645817947404438757950429932603463118240257319317584176250691456058748044539550911439459302859075573389223789627520229334745721143628680509994083431743468049417669409066070616430888182306677563690235057166543190748657207078067586445902728065771726553987796478436583552091882007416367183390342689551616914904090972192804424246424482159408409036580952154815853848463149405120382444922272243311988140587839836922985474141442702016318982048258940873227127132293229178149096177878873572015885222162515510060548452439785615540299481581515407690545784649188962978485254755164265409490730201018170944820573477611958666410198029451177643432295620639124160573033137486057057993395327539579356263458494067405731233896562747516971134298424932613374682460325828508199364636143413476631974220609595689889615154412762420308953109294608066669634589998444235468815250093963836645403916273796890852843485888219940576386631152161179508466207324239134086439410737718780936867416520752212136909612096555459036241930792309453702922114030232669287279442088574049204985045436039358221904078045107870498051981777080712920760066998641123576585156053589231002627855185474645925850173745503074821478858491295107223394195646263015827513320303911202982774161915376965004883268094209026163632169210238909747721005135847614934572098001367120939747539457117905181620980547692166656699935971091477183083225664089253023486486976539202499043959228413153521658911266434709234135104124426488647832633064253511825009019535351297975487159347780791662176719735215783344912656107916027930072009439148632261315753522975870321196692171373067056095225686810379520325344011740172069854241754357574987680444)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [128619281042344424000567982643467833382310622544403,15416493375809273989673173392966236,25713779651666328495736390388549460763912798444823377325998864,1862006906713001397262152909585,26718483728258005231276122699549203464693243813326946912584610,696982703574217583364495454007518393516963,101555229588330609163977636,51626023414272354502176535130837223803787390216960235859756025,1227308434265026033778542655802351096863443905976615935]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 73001037059238477516564792059319353944755718950464708056307214878049361944117251542220718069339433923240996148301432333187960685524111835679377659116075551787461015567390452880332678582572999477875362143496826408944621992642783037846713358892600038278144046642831585013630981870737531394987759085076260764856151325462421479400022510316900318395586810617639807681235753479913874843463045771697726036496793951066961632481674209068337073694928890478453034437781050709441977439353058471832269225705108523585491588840203932925429582997719054697817350957264901964005558596417889492175887333312002212615780210383496261337441672062156726677902457429577185817158096754526045261885302700842491223755485358837588089817313022749487053272375562406527977714010776731036555873304856986439110855468932308290977397868955557929737411421075733460397535534494177557192435061780722681102579505697750006430094132705045664477068843983541136181946369822601335400071199682888241868551054846545651529295237355722868686544041033235586356079362069489749916574344183987623498480587092473076915656727193436552198063320668843714074319201931321841024128195280757420837899892629198944041009323966002615436066201687021109127440425821133526257155404538203195195137770690350118477343527691057993776533874327093556610646935884563562854055752508646827622419163827012617202622982847387577542565181775919438386736871242728717888190242926903620038633298979366400274280578267138780457386877042770964511901248398619654173144806225927194251141454233448081714281633094437480877843220184055685897650409888664368389401082342814694452903740988920803547571958325456636615424343547022222879567414428141922135086830896763284054591171129863506791375475105598295744520988897652469190560867989465804129856450607162239036110785118316392441171245375032052728360627348537683824654541863958150680077718952394819635170809096473330521684402950416020314340490239345413340915055984324130063532072094408667448707434266557368939634832172975135163689391490182716407922620184213559323260763424519945106669623685006804006891158258445770197678403750794345164120919722933116345535797331855748013214814451851331378963664336183355899663035081211384767171581107871039747732555248990966782708915675669658515518660525252084273300627473184909694178366988847440292238101700013849347501369895155195144344153114347011210988242701474679238698526736519090873131544487739266896225171649686494756574673737719360122927444691023546700831598185326808293020823044714963857084291908017278053452107488509205597597305399714342558130007283672866441544489066109368702926114797062196535016050078169741093725423404085922178667868712509752598887817649543234429468756615398572527519058883510557485140848694096197115661754466242833132769303572375485104526198311501)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [696981374021416007640461382470852866131023,3138742452291900391002914377375197761619041688016025699552,238176244948203254122693857,2047282288028364849369097157541398073591013,34013828203631820641084797192578756441620701826140374106923414776252351724,25713362872743050879084130081919803321628027384572265019884781,2188925842863928054217504736495,309516889110017677432472816,261155132914114527249057009,170158709047117440191325819968521389300,27155877354625513440504,33913100087572523981766689873872122,85080733846266708632088552369308714243,26774038560525118978765806822114565,1725642294253685972131961834442857248295107244332371587034646753723657,1862084287410189730055487112459,2060145019929407421476946593036,81488440516912331826547758967668107009205654570257,17850540996659252407963183596750099,146231631844632595875175642670782006549,1393962747637243261255917841398660347643195,1214273716805753064185319942016451041314118,282921554708838226303337799,19229903306032594525466783772099920,16551674418184000769398235051115892,80427056746302973590760540080161867141,14136448192907357351063927972093373885660831231919361219351047991741269476,11419272027979309335485849679804865292444517865,93546676540340724245679851678708480390840759207406,19392330962053210693746513795270128,3387273556539072474077889086963,1023675710514405512932405553099498145334778,36453720791757076973053,27748544975168081707646068865156607]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 79194254576160700713191069844188822322357199483243874314756037419836484012095503357947349811516939223468131332018026115242957196255308991385945543278508735397366559145577909028509329141184156771532737784481779239616316649823733637380784480939128550737949982817763377359749176074951112598082024486728690025435925724800660485487730228460858448129418385143652069049909254451568968465584162024132380050556856382139288006270099928985447721836675566010701977765455753243628036334127195505257741418353083614093657793211294273010140649542776077440328739673469313052533164482510425504782824974918227454217906032915153303956127168551818462644838145219230114618380027500075366187487308924743293228002397227285690444731976233708935179301524344615117363564310985776218133487891101249747869277171668070913414608730074762528375381552674278994624185389361426268496334644590769857643112810059496699062193535866422924289345944772339816753353066577485519455388639829482231653095655382438112682845587715756978001698522554574729903909446901759248161959721801871270222967651024011327276292466050875124093099048725454302537751873608610488760934098409380031431576023619322442838073481312667727328540811405751200470048077683094890892458516166574445907346436010837894693412846757469321376784198883489958016313501563291157901355020785512276463716002866155594158569291801736580111068144773942058005943302823372966122667754428499426020268767657215122024453545592641588162181924864986780846002225583000750483780712094696440478975146479949197136142014075105448044087851936919683064129494775522490095878743176828119153045119599027793491132151450244113863241926497852731747662516108228800288956131836820620647641571579577879942581545039414351134410663465853990965849344693286213054837578252523532849610381586940481557530115633609307570939041864105723948443503435948165658124219422735502370427260435916476984019220360725173246511314868713092576637849338062774246312122004086282755625489764917981260668492228247353541222469316525174418014903152035270383956112318256658438209459064751282375742566969208552669812734287856580527735253547993929478318161631694444826799835880628483474846619620373208235391551716922611631057551456951070148303778287235482668392975005555806466519761207415325008497480878360442619089864866635135972435961693689559849836872016310838702002766429469683569818015360441080904493078929623398405546977105299289917897772460217943941137681793226005654132681974336669396396152980397293349068781657890756114847597082642317930087629938288762897613535791573967833998698400773397312198167762748325670217023430553026081014594981848608140789261251446363347891775570642064774194658092854095808819597832503633775745600971472139246544034419765399788739424010168814489613020338160813482777529398083226531574002009300816583794513760194844445357946901582362972893237951632361078090655496686577258332)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [8251972706159904779941908111781124901233640961,27747218061667197404798,20770772142470139824442782507386567,20771009875323865203289469905422037,288959394504172196780885718,2367161405736433252528250472151,766334008129285576809480287614196562318130034286053089,170161143778169461150926210684360345315,93547078051767582522187787124387058048439151380200,51427412423214623895754581127555710809243398301990649949210351,14136070747070592427108763076196769471902449332074239909740005037506447205,30506011840789780536712614140757863,85080896432399603802361754343008126870,20771505126306263556753721259870105,115806115217127634131175490288565682164218960268673212040681193733861874747306,309521317247553995839915948,1393963412008169172878099115097922611333040,383169927915438325887851871053598931018802057270151095,421292758792245038309502047609192770012848119590277064109910181818,658863765047480833564429114803056401860540,1059689901629140391963401099589171803913240115777292238,2070073923553399467178153265107,2020556327442670837770473981908,2476148492572930182307738699733,421299389349075267984132935474863579123764506285719335492242917346,83086567423172195223430199457789429731,231611788682111690472167035475340537616209507868230252279372480724679399458797,38482907369681229742860753869427216458337160198552527764300289670985371254345725372363656569885114737970295425023]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 945688177186688873830589000786069122150076738739732679737341834368455033939375195058927753746557536808234283915953390983314438677071440669868254725302006399122291496519017190784537408415054353399074622415464987832006496459556126836223389428651828876113071095754638619163821425805223709637170810899751789105501892494295419443594553384628261252250660121093784047549622663790713270402426504636460974334106156872219441399798344252414227620637261079578380035035341717530711941501760602070402168476029767531621764380442873685185601153281787453393751815436164520875857449993742777211952474345807519818909111848088872453297880369815840044361411832600700362049964826839296552573126657489279401397435703817247352693006582517753988800956935979719744677436050589234688523215569514100109447878509025660388022179573565036541470357448359964633204596953687192402577171483966380774050710792339642503734714120794524544352375590766262230457830613576246709946095530290593039279083520615841094999180910424216458128550261949350368843130568916637773756378524656401329697255373598908965151000963744646306313713833287357599216986868428469286734708845955508459715807915420916855816423706224460012213399186456753175949762749148197734751575732146894462024951700498103721741055368990919718459707483584557236866374026846320405088938850793648978907270228347985556003741199995905428981005900618376033948457633991644456297141066684430470293876970701094065615980363358299361895254705112418751193210345783415445685403071241888295181401903370730407638182228899188008951268415128712605910644183068185413557960052055504135385690707304071983865254508638183025846907626420841437841170379182226767038401478600468493246571298984813663329338560893066744514242256897196706715469607437527155862069542484010711888072809484426309496322240418394559212403423384505868010118442123184017678450781149072949944074427388006366068631653305558355452710574239545255724511704131978229505468385629676977221678642668839156796563988513220090308003829864963298725909193002597134650885286926678638809929911827096104419732648384904103771440583288048018000584739114092177508634541354903923397605347270720847073989315997574740880027266488778818155129036364707348868039189728644566500818437281753116736527800332338360253515231884735906436947948415694392378781680006244420473434415036775894796209930798291959588996933267382089437412349051161379938812552146971617646955489943401766538710690427470665234315526386771962793760784166386750858838165686893556030793851187961270628915310418546633159792459658165467173961966215373216100899053925233918845586503882299903470379548022271770629411107020012886643367323774580681079051884030712554960550299659779214464783100564920534618857054546404162985105507056304486757327116430901892173612404326544348876569148282600044390807375234988441156330938770352425295670)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [4197832094177282077,309521907597321788165474341,29856974733472189069180194777516142,14136407752987356625104235971570743356214820776202727408492326336325896453,1279545450722970522794575584202046189521175,1677034467512700373543152785162905922914586,27586226269962689858565979925825879,14136475152854024501703722639108460905291504869063783759923529095351519688,236611995357477056886263443175060720073,15879399233780776829841124157697090933061241290,236621487644028318372981568469512669644,29075095441968912058829,162184964378315542895138662998074640846,309521317193497604560931286,421295773174319742518889543741860624078472381569338778373040261600,381800650029537304261350033514410895606622183605529156295607503359]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2262528656713091932285095635427847972067620897816010893823418603186186126897468551516828910486666074503126760052500290502154095457201609562914671831859123398686145835480188192074424332708304431328206700420030064557131978366582857021058366223562501011112640061066316896161459330497228890318445971664289918510211107428982233268148909585057449912850919665094706115245519579039355660631100789383558820460309140321113732143383352847923995141791826928022808084129981033101527875646362751442337183207537862823417013008532555128227421063327900584053111910756593202423941839887478661489137303364356658073259660009214263662223155646313060841158813663252087137146480491965011551881929920784746193635148845457523274662391767947261181376864771803645307289196492266712049030691666147426948834067314972194891389342154036726905114016746403179957833646759635527153755758751560626274111997738754634718193774112332313150735172673674442944786562599514233206132156997826671389029367674571220036211988998660459212100406196586742629458075141443004053974644395881301948577985204101140367260961896548884760799944937209543237031921236936127895181536447304867251100636921062786961808390527748857366301947023628650427694244879047289784041702787598539298569477032992530585272858813519636172508397314962589751060020318743324381737872939926994788193908846974596297580843393923134800584972940991622269387883017294393778323581090405724357987459696353212464624175316637354239454060841071421380962822452061262416163554317716225136339200619541265103519038332319942530632468158480954758763044922355160608850548078158325053845041950478805608685998329989236228590394623890824648104944805199108176821423449931466894007353197965158316290242561487759792738726605605542488542160760574914162007689879225417220701363830829822920387172760859070059839403726531566972473653491290331771837437284178020116003867860214922810452188892484895700545647612234529924283695483615168064587338679501783080063723969643613988876749429021701813284301655265863199352300440477453326113857621687113346854389697459541538079460434134360844837568902000178428120620346028610096985090749190382031955179116561883819731604108465855214664933723181712717378721084384956492291309942534106208704910369470621289361701292714691919944310383492892291805123217433718726906148221151985667054676303981759210596314689044099578232352067095266268011013692052038091661684319849346006020106655659982822501896695756915550890759887411522531333161169620386467655322339174065372588909849701323390025354755197502655205999392738220830933168677304824211243281928009789409480513111913184993951122517105528213759804910232981584970765616713239074011014082070738001164564685942859506014810323622494901444082348613822233662538032770444353253505772455593875366140703564075256394445521325374775016)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [5689177227842784199685588382411881165428699847652677667335,1725594573617015677137300180199798302307331203254635523160588620810847,227305210901653616742779489,309521317193286483294440100,28558900489821163023976310447590053,5689006617256674869731608087554980035573076694030583876346,8251972704830270848738650541472343243308714761,5689174235052806355339772103938527711880669031341453265677,51428000841639209242467271603807067230763402508902674455120679,51428148128849754853296865421718295953497141749057260765367111,1366696284591364784653412115331547983825762,34643504541972847946087474830396288,1725634065726391386082311899460179678719450788915410729077308987427808,275159607076763946997125635692680596452,30587141450186330066371035576191973,14136016815654507963168706517558099076932291751643610485451871455065557990,2198774960039219646396269218792,85080896432399607344208680686349732842,15603008218955439001173765059901956429516326668918659388399156083932515384984942824447]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 44582919889176971807309089677811678620219863380891319580095935987329924949297384162647118209022493820132579089386667303984806059831016313047133017545441253575643523352701098142237092868849839940811965117507207907590473168178981719468203964859028009459496032320910325850789859670312937395895239567097318981444788960096840959011401240554291527301898706225315211136348228408035309416646425734450911014067889911396252227710506745434781847386605054390347509298128585735344021687563086780329922167025365686200910375106274707363003372578316659811834828569054301580136390196611995386667320591850301137036906258408429982907625870438641530949309069127856630996500314442035648419351117352630092081158714478562993928516480709275992451183392907269699510275555109282046581224543534294338170038200306747711153072919591808623238472003092698589606871253638070636964669667272419640244883654465697985794597199722995906686087224709533069295178501748965224789106005131341998455150735438248170944866988519500949873452282683891051567709015230674259363466112418466203637050077521816086453550795150366458781189321659837538157301194425326140394633273062498702681577513943975740827981856222888360285881158431170887764452690174737024720946045229038888994989923109293910453308786551010558366485460916037431208461587839267682182276343564085260990718396863809759840485397360895069928192363154740864239766431064513005923557856192514841063682443291015368495730866709386825086160775550009885611203986845965268489950653618215211408636781139284747551415085667252306746623416499267387294030195188847109621886412750673174224592802152524596122220672497358010416162744968575689412221553816372721016950906895160992616770340118570154342766642298805257550528619088116033427180506245552828877390771814163402898076671789207119583242124558979502191271857777848302197370777698247781722936315429620202230297835700097548914127862755754758151365126036591811225409310563642449901865073708544631855470279375621540101354194629377154935168432796659200016807519531442057832223736535219477916271871577994569890650346664385155579351659771139596404269162848823684597251339512359856037658807535026679267711506916357509485779404211335410731024682681855562848981348273440949714799030452039141708209324167773247675136762315794443196041746956872100429802005308862876716316360918665849251394789607934079694345128505689911099937856534570569169487565782711544448824598156713603619066370719440808676009936613698615099495245297835838639723383112930002253631271033777454291135207918520004226277736796324036485323864455894251845769900930720019557838569832439180666809241304407946644210218876125515998526323616341987868681510418221655726524586505660598076026722023617634773323841690567676467302595507520410986389279307994685123473525777396265408633020351461530363050989926582222125716603516779412845)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [20771663541514236550072381660646486,170161467454786049934808116672653577309,1725587990192200679097742494819103891227086395464307920571993220861130,20771663597138697861373962836724942,20771663597139435731136911218789586,3387150241825214643048379272403,170159196122080137613480484889288035542,3763492480676610742041685413079,106350248156693229353967225722731285724,1862147413749195516107245573081217633111264,178940502614059584221760799,17670196293368101588467499614413429615855011954424256051380198365353889146,302804980446915141045474345911788121611397217428782544534003830150,562759980084556590592736363305061046272389307714588041,20771663611641675229852597520715146,3496097431895766654288593309069,318448676297449982866868634627646839657769451485253382799733223019753937358243,3195112441032377090959294149130210656138904668251547888471330548927937,5983425351520514654175731701460566053508124490865778150865,11414365586718688065338761005995938461013797082150304163473373388005474368275394121196,11232003215971671265958636090664036126240079641505096957435056837949807212072792542702,1371142997000327886898867075275674494460878530691837586368505426947805089735691775]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 3461519017441514767773168384758268050340957575506094363058614996859859362195860199626874323966400058327707178350839344378239450030336035832622585311211083417629659355252537608920378406476498150778769341329045306470515443238243887314621970127671088812908004463267978010667966004583189834086257683294345694472856747001722047615455674106203156796920430208028789160242405782170421341359530487345665032337427701719142210247753477275436652213694703580631709882895714370952554287092062461986555313199184830433818942205619044309085924855085599836549739607401429660772629696751701404759149542815654079111353219281651819494190870725895304753178313010352218729841585979897475197289547139603771300871046003279764228541409447865966942386386355738744901625432787970900756486844857693224880179560881535185062122257698859184052498038158036634767993570577348566932534511750630023252945195276844242601100232218369738732425946523437444509182344929950247113449851143233467556724253631300319148839501595117683352259829231070760245396321985365782759095217486026181548702324103998706957060178300889945858152636313852121191196553799058842505336698788922957037400639712767620472607058738791482714663439445820065332684684085085735426134111257900138883289455139128967993739483982764737877394243557945129513855408907282781922322056799454254153494907760542763955994104884217183943989527455114211882156910347070140269272632592292847728621253565300437842300124896354935196569215195858057686039503932332966535081445506155875968086846201468735621051172191427835552604822461349357452029403310729710000009633268133962411499532547685523085296744455491300112227436558295993941891675596329140286349563859158922777462996762523613329526516248861312286904488938037981959694234784962606247576416488192222293854711660827744524399984249987628828058793183168051202172261865246578303472740186246435052477308956001313102976244927561206711244314746961701160439041473080624048245794583583999983765886267324317222898960990320294621691293879397017938350766870269034298673558653524847956663704222386904379897932709376793128506324658794134639739866111392920369920659416345216780665788320116062803669963310364567175817602672071752254443893372558441229679795946797029845776565559319155646574774132361026220166894914124890167320244512038131300137751648577736785319196163228968150406606872051195670223408457124439684885712865341010389150638882266821558405575599999228230836221931918175488300848743844943780742465346613850246359147484022611340130555201219915585274503255524415582033439836907043254533367077041149279507129565270992724814301960593820710640051372071837102516098974418965090907821344115121405135860236205607992808940329702258761139466181965212756279668045127349513458289812866581570837193738602539268456778866898528359940257880856700848214514372)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [210643065209008871960173644383774410713407759739158925584720350941,2416739460829466498525267513066,28558900526089675536221329599483627,93546988843340275389030909641097106570318193413884,5709682299703567664070817273000123159995272958,2535598632220308038011507199863,14136488672320471789010226853257478522790967033848232182286800613045325743,14136488660801939887761784558172694244889513498969081122851741569605062647,1143432118660357444349727765742275932859284320897421304,114733543409814760281720818860822361185878492205055]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 215150688396158647457529279764752090536026038132669326797992347600062468655364531199109550036678925618552381826351629830124684272249795661711193448058904448849835199811276355735614694668448226933504031969566281547867858913784854415037934938225970321085997733107596148011017969762285427056887610567353971989616765928197630172558240390002581534779250833829437863290395208291611036332770641877126614776781667602202585167458905914697763659271268662619874281517946495152410658243048215148128441667656856773928001045783655514195916939754790443597362654916272295185409351144530764897507945549525288998143267173599885913553553487306976189033072095215206942346628662587809804389898318504570496789382262579519265369147797413005311483632073299641634274359342386094013509120482838987812635015654290815550284706930070915645182650433233505262258355804880268106092484348630528837414471290468036374512927554937726008797860842304305583872889795093905812124932439485172714734979927230870177764736188762238121965573888092527534803461975416098951311872924182650674062148627117649009692675335886144055745953567155270613639179376747627184279502312149395296388449704106368565806581116331298700095098785006309640882166918039634960753503467318725978903312962984473501647397531750425431411249064456836763874897557185105889319053791863776900109338672738518370367822897537854042148973378297429229733225920306238099616521317393027311697012086224595881486510505681939108251399866877857413614563610078931581237134416641016065478716199006048427822460001510557770270648866466359005300201753001154399031355143721237095407841527254195035409415174664672722306599364355934408659437415363957090733250741464620000405943959455383780252487634580564316824143924143090616836820812675590913339195810754834291902273619488220591074010105962288801569209661147630036644809630569585762593502333575601717427232666623399904296699601982608707765270697168108304785968775491408960751550653128399628878912331593260559321280151260200318308103852439773576607487496691371030027920443694264531782609367389793465223389717139221085791336330193024790330637288559419446617404106973482768878825363835806744182820549140958812573960402746264976946372278411390263990294851952159247776064154698476524559991450903940626348759149842571141513833527841982524303164178910705264993593406120766748155676480726647734653771860543671329855530623206366044062155563840251211547179066063543005224844284231510799135331316567291688857438216102908184652504714113193977710366080548927245710201316615640435968486629754976314441758128354575886349077887412577686301294163422819537112901377587232459846301601532889696747694432044986818953854570795291929409082665021835556078684645657948516323316046589202590103327173760336819193191293000388)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1725645585262628912186475906458183887886212294642847035250597949755451,10061125052635147214813601842745407,14136488677254574538982967721823887694321361794905405652319906986461646962,696978715322273232442685178436080498790531,14136488678900079096304173763978856876878712299888141517953486849810256095,3387157494051966757516339892468,115806115217109527956197831782514272904860965150227938681707007555944522863073,17850105091843567815125831564972526,28272518989350921693992408981033474053740804797798880679280983563091628538,79292128867887864663097267575026441636491765010943]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 497567460189115094042742499679335409313749932513868225534597357863819328490400230038202755530140836558361086145844731083903038215891476518037469274289833931086954198092348278764886645742546415181427107554563733295754591779660428068912992357065284201483328118804779434161859209968629726322467914863762478231244685093023339950206943935765713268915570157266218690151276884583830304346907519809343548601097995593245452153055614584250546888910577823683564772324660741629569016670929044494499849674888575053062817935449429069396601815025966023513589952861898441291802942748382897528309314534360994040152941929942572611765305456426883798204481663543959148024157410150620590369795325109346864273217784801515661197271913462208435665625817429333025734392339550763843181148277183518203720894917398691875111721606847757309995188642925907543207385112078313997918160373786758897259899290172679117133435445635125548595751969911446979067726500060960618033759012327295778129946226767860289840406128952371711206773274539755990120945790302029170524647020021459473106288547834136506992567128360875488608261960143445604077301307835803525927609537590216147852530588111706903249223051760708003160844386903301720643228226459914539947724008011145621178787288954461904152576411969597549229320460100447973453774799435800901865515020989957181395572335791738188076267498529726434849238324990889149806678269986227368185870177441202395028001665635139901590587850217896690387732688534741531125570603408141043804469155679918597607928039201367968731290039155058070965734108854708499393208723996368440159204861178698213969478529928815379794133228810984061700207679597980874495398207465588994962296651369049902059947773742194528698391030695491867920948965136799347735148476767770488623768574498218333955762637946545509701497687984589974176786339823123273029125371143153265811382005285588344789245611442414902347428804724678568651624487699525050106616687167234382524049054311226386487925797241463414562959111288324587661836781742259287131801319592210039632921200168022873909501426426198877993138931909237585421831020828454775040467449281351502390331138912576992226315129255154807968169787410967840849707863257622891001056836676115100869174483852418682056741667343894594881883151795186226400781347250038578104287775262252437203177452142239438940607251989725743147629497046192588927064501195624895792205879289354387379146274362576141177277440226210758749883992851598798754684223134125919690310368512839030171904850358725569555804504553204901641637597820894567507573155736781506089105983593915158623113769474338899119186638562400825655459910036674389346328636641710634035179030269313276777726558184498236261176916007962649712339038622286300590374077426209162800904924676397393575366279957880)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [144231542195280534396027303168565629455,1725645582851706921309218007959807746229458403608720167617381320249980,93545918293216596827508197420268712624887538700926,680631866995914133150873128832839021384331,231608033727660340671626850416709205881682784048034654936123976152358985454231,265987294922151439010517729,696981374102783361977486432549151962485474,30830530399284500837764638854009579,36454765969963087647538,162184964378315543928678748691175363386,170160332115212391907878313500628931485,28964152526570973050110250131805086,1725645589882575789431072948641324903367054776894180642376127351247849,2476148492572930182280358286314,117873378645958625377700861514635262161784800022611870741318719872615132824611436093658102,214410426717148814275725968395848676724298429818225940928340269583939502756863]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 39106297570798963996373397008619082042070030531083333731598855595859951771367664166559579591630900998776920015754595703719405623385335722213282125146725147663761475799524867256873241131694964362367213518213495531018157768051314074440904969104939669463692339214129694958973404487614502713545215656903328848099076242966730230499117668730226905057978497153024363047589018467788655130685305911926203866582713389822905966918042671034362431025308957489856190764065782491048293361358012061097196217458153613751582536070131768187907526622487344375015763215163337041674302285282641495461143494140203386097192099828707667200595002317442268746112906071006006945627991405525040896897926222456932589029332963433875157698712636998244781782432775056107038364893937124034174380729272411368080248820296011789567336215044506988376699169568507978243578294472589249681526845219521738038110127723075392174903626164714162681065985082742614395180334962290688331914556161276641777011809569614439786826891909311996171234183214015736303203515747317630753925508286023095380895553460373660603189562514043192274088956116680481824535962657030882878994927025198105232913167558246938936262431107736716748847893854565152561065836084128246835369162061068987304600911800758472477593280837720931688835915136416598491016370420011009143825870852382776404827704480392614061454624610847660307244612479202657543323231730227947938894878746888616061090818618052385840319954292433906442436758160635384394654571228119475274929898911975972170666204952602794644230025605586780351796617335302322969637510555001657835244916023706483582581638146132769248553954215435099763404128310878462024480867249491371174263776677213964084881448072603695791226787043642523225283075579241340226930962303797415603908539972382569945749042722627030504151804049080076875477128189406008438598876544966312652230704790241118482328021966949648920960182182574291829804248837599142679088814996551776137132250822231271407898357226408547205685189489466111929223905134552245827172755256897175677438928450420962961967275753512384783701923747839900026163375204031065342696991974859642661132052954051181454679666785866622931517646456277361002903884976913749630019882151039667550785649446751745678009434584354018999296837387733263312458666477232170644047402103773141955590412690996632658310587945170116059756496650353423293765369810511134464479227806531372820614870426366155426787944468100110592381367312386515498763797667826625396947840848785718456418477081846214551583718670046180267881758529318475366308337940362681314878821106127514824610797426589251320381453278025067441854079971708650418752468719618673786549860492996823885234272442214761253580185717565099057833470134393965848530698255560146356150786786395489271659797406136570703746541503586924682860534212551130089907600061)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2179035620733156281831045223428,4060590835221856577763650655248,252563705050749298268992849781542278205,24989077542822864854470064651555956,29074608980639240213645,210650095562952505042629140467928403299793794377256725303374796054,1393962748367875472442148667154574142264650,866419994678603,1002340077676399148151757280367881810009336459990045200052703077989196873393109968802139755878,210649492961185907921275812232143775363817848551134056756061558234,214417384499830326783789140376245248227356680014074908441503249148875509224953,288968249103578110230058490,309521317301526822622418427,766334739504525105825954843736197988381327572954043903]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 816995627274305549098944090960353358299218712721426885502083012954104307960440193017387008098535348152526635693559282769967026277983115588692719316897176632595948540375778590688735646389076282188515904006312030699180083133650852636506025561670125221684177694877538317630188260890190686696666268827174425721229212518169106253990702144241126291134603187812755443881340302032806773697350558332986318100008401466150587588580456604492674210307582393827606622447278814713311763665922672175888026580766027165269059656391861528096288988550402009272444522343837374418671502792205236742737704546855846263335195661024667011972724145922161693598785193720011200031629620553038882088601698057389277382953537004052400941671240245851066310392884493500911925227530957932059494125494344703335279373183300472722392048475637536608734043630380020233054249524007601519330965204634429038264744456151479821942097924783932416175478892840244764893148755101688855738796775650345797656663396289674278496073474393527832882586315782195050928820741189464916872483582803896308595638608882665493428486149789005642041397384225316434566930261228467684118911391208244984303707561492252770712914592232568832712615321421994166736117912996954519949396487826524141218930591185304829676059414231038068633719581452325204119477750704697902406184296489196309632478704014540076998835090595471004912329759652189788902730029041134823628741056486563168765122974290674740441135247766494459987354675840287108045804074788873234497215207817111556026799148883832231497080520340078135365667307204064504598488507791712354659604637418684967956799350487948778619149713563532907662583565876188987618920554072012476030180971467070082446217932616666368871230436978323265528189180850842416269914931317181114574482521758334168685715466341757983909349261538202445611250670502947965757365019353053737158607209383563792479317014220850127784879774941119030229976692642223778367924635357536864779922184011551502039587580111103585670131671613305007609798923943875407777029841086293935398122253595814092030465571978651272403251235898124991897990492579992924480551020818269293186760704136671420672744368003512613659223718456344051641354799592904713629176205837429532187548235688839944069738067859269695774541363659729992511479981406225497617251864207060623523774706457035660254630089264532848740393813682012189416224921897389213765067211786994659862881409025351157337456693998129712437859886105257960813588130902823836927794335527774580835685906625521557420760662008928421303599172781081930011857893609369605232068037311666231046146873781117328040145219733323583270239635175502029057310618456040303438876819715328315549286887376864898741307698035143045613356183185146668915950199217833367371974771380814925020910368590725213620004855400068005195431701815284781039035662880186638749657)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [79291638120817755065834043360287882895715547535062,20771544757308350255089959535925137,309380569869480399945711734166630976244083261590645739953395750838,79292039664907070296948356084098290285405448755128,1181545458683641757362024921431170514442173,1897336631683192104270787368229999036007155666904574230788734335702015900121618368,22639804144008078445345845159538457191275577127342635724004602864984283110,9679220397536393276309708894305997984924194791,15543085440985452310021205168613898148420622607804461270245192982004671750872161540095]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 18185453640513419575018790625227594851727655218666972259461787411774121273373893764254415695948178157539714569699384108371132512644811315223911945518705877164725824730894138732746548652880341850245912143883147006931899859068001818967471250037993610475334655355323992810893875838598012489489260887757614131358504838756472598260063649697523984857172854262704382566728031806265010605227869940608743255945611983988110449020642147180157061235283765413066816118734919735663855563186739791989521719015568810529856529499441995196113993769247733193743714411525976250076690423280517305496891772725864373355514839633524873792780483007652286637106316627179572465172612292595487992028155801596121546645109899700365634201555181043761167273823389899661043579328623099211718564209543525954957665944121790783353212264491590752554407542755572506740568091967040096894946305189220217150492709851940561531053770617604188319153579623167847150168161707277150127382963570212660480410633002144529101402626444137001462134229976929316836775072792192548424348129555118567797860851857546205186826221550154826332725571571555025150412987637844752089282509595839985671537328825831210753240236582182687634188540749800731580571085672672669957138363305636262210838967067376483420563246221150709848098838111766332672630587342090910983296899742775779601278045257307159562345142481108056811724516129730264088392561357187355041119200503339790777176421777325710615758340795879964733447293144732164334569818072943543351209328864547239864224226400447541613849847710879572008128801863896945813277265170732606979379772304755961388226875387732742438381348635925765020960053142966110311542883364846148024135796414284903022205656234792824547470186613635336751750256748222893500805182881556427627184667721885753682866033833601927095402021603414889822399099320033562545343802801645200647394796223731485103922329454145847932112417911374803535288553011577425272015495930412001868389529486219688270262454173359395828617565339405859781365265315225159174968810140085584104099495315031873372528107722068199166930881213279174341786080493261505791636494268127052839454898948273368987639224937333204800668170562339829223138557758547931681722971393615998695034702221135407241105111612959729240278691433874556902576874672044837757165860319727566824575400909629058853156331792823500721350088857967050916397494694657405913252260983600932341791806419938886309772304500019688525839068661171634694054363123342566591328011427830984156366707506918532646614776811472336538152738083991741890106133664653736603854505990620463246245927166044699925916098305412189024444591737956536308296996727591935456586689725215927021784559044529274280591762650761159488305646677219606180458480332293036926597774674106501019677894461544244636022303164189018157)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [34388009956583444469874,5395033893104598703617467942593711546035294537277879638162,5174360963117194666684139170815886702287149204,20771623995141681014752196869380245,9946818448224076266951494919852163209087473921,25713093093664020577527845849081307328918851532725643857254779,195419581482748861449627081214206278323705500746486282420377439158911724050828,85080734133479679407415410038395656589,5709671416650001142848737750096235078928357775,231611346660263307202123371919487850099646261362385266689683727276719271729559,1197937505223938105140222443771181164583342,28558900489821162807697973338233263,23854160949330125930071941832020807778065263389716904584516019449135258052,19482031696802539788741,36962713820272906142973344202310380865539252009724809868368326,195419471108783161123679648615457374284609672956354116854444837914005880592840,1600894401603995974543446359929533336708155434497089112739679343300816910078597580,13418157862581562520773338062617720538920590858289073962316477958938196002399207184887,46773628239752291816049915494553602120683389114879]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 382069247048308411059493421792910269574979319877770558652155859686163946912158114151751879191552373139642288973833579395081031445800853931720461136703540442146950456654208455736331805864852533293138969958079119606070078613555757435175091451192359613304448525465395072824041379983283275131543443980422347568476147694326439276711672902757497867990231744908615186672703381095781209908181268458363348650130070447768374780540033407084644800349985297318000827794447984120799686434338336625997407071693874710897654449187319009807837416287408899836325065301466448696393134103969545415580106556248937713075034866578613508967197467868393237840200386334915369315516605185017465256455852981755761680175748366057487836897449024094681996472872094965382744739640773675652842510285441240701044045527396002799400714060294685349847288747020262152791414065390687152232631507636941405815535121883355139908867863407930044156760552859204509452763232472755147165393024789513913754051581527531184358293689219392572470890685210891863819020154784760716178778551260001173004816913239226716730360227253700081134075195875769823495645272122561698433414730841115098844695263873895029714921117631930600743788248424812657068089761177409605871511857598570202789126483667023949291002331735924907545394500144720931678083400347210915048386526714026962970552545185433813873082487984473961145769085777190705582616642797218092562349379113811331743248702322441394495952540339564214218824582077725694692198399660403461845555202799427297323227565005065959769757559912468880111726819125429581347932806412287156684851669605287110013970831632805519898518197394786160098614565449909341920493129344888484164677984679863041126911776540956864024834548659512176147828002815814026887435157111300827616281213618877834608789598215241595601431579622173812390118428455208303157375845764334907068636730036252156715490314904286319961172633838493207832711603012817821155582371586530169883498895919650863728307244337774469128560450168378233640998048006583317318270648564978912319000437775290159204831370064268303646241611209266020734890322676671043023209069847268674916709938849765021560621380437664973291706283429323634305030978167491144837847478524554695007822223323311446054251648351532224061854775134746143624302518973633678926431598820692910773631678728680010980427018002769437857137283894402393176502793629570791901950428846900751246985079325614209519392964780708874409806609829613912023874688159923536701551342478772351440327237726794706236868802486549068193715889146044598987176238192393908999297543284647630290978529921434720212472049125558214712576196590231973986843519812928880410955357836820630025668105796125315191398416358732724664143543916555905048411966934326150328092241670846144245486383796962654455039765171467335967267900599724128545857046713043837744939376143053513815249171183701113224768)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [17526081796417994928203347501472298,1053669611143396757917007701444640738124002889399327280,43390465937445029340023979407588775369381414156852427363867237,1608236341222208568224891506894311430656260403665279668703003375770135967467723378,362048768793507731675373964487865267520000737002055981299094936256,5709671412660775642841675329738924394325793473,253901430926938898808396483,2535523668783436422144662133444,170160088815503791401106830765908253385,210644069716926034406075410246216990980868964681328821514805861128,46773628245196810254692401023944452720708388117258,4100244811620358978593323834159,210648689786402922272388702055900233995375950704435076818895526731,7181536932641046921678070412270321456357727052,210649493255425051767526473036946404576677211805931968215313177455,343775435119572537077578376753535277156102149159154332608676100551619400588144,210644873308547807170484289895930923734194960472324842685911686032,2254111490804156874202529509173364601478042,12749876325093588273426451826836401232558956869935195565518224920816799499488233544612,170160332352998438664468166226475539365,13175279804984256186364939292430653050978080066098746433781166287094472240057666657212,36678877987122115605992860961510916883614742095026003586131843357947273901281975547531614170736562903945132268487,1630542604203039766146067498946402820591730621914156240157328498475383647571074020,17670196263750023378038963951971793308779536383761946909398165872326368255]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1750724164159021117239573770784055806747967615909161988596663917539927596806898774126032384995319471968022237970154032444924361958041223740556490744672457000281686867834604148001323420763032581586504005741076443973624180872930053221542967830143347253349542454306616946200278798234609179435746328563965565111248834357495812418259957537825791565568065736886733762062876509452498189848656006676231661700050915949202837934038081995744702089943407384155406731454698590423527298495062550568746891137416402381208539320857146562521901785050953925847432287915067723970454940616188703752103861290633231307476037260009985661034188799974560947725278602537280741310637669074278435422924850368038824944481250696177222613911674009572173816223644453154657415472110029198740225867855640127126823621266392888653620540241599519757227373980339461406030949579769157273768556240313976146487895620210344945585794243678525819306738961558380756867352728664026669073268469276728170154854725223439425931813929308301014272205672908527611646082771110076837237598100727011082230230888684276773843135071015859674293943081956033158351115533230565348428556105750219902504830206320891987402066852416956054604027556556781907508047446405728456494322442840896608373051882889507778020988889753664219007319536254252189704342460252714886792737743876479771551387771501559363828509162460298045505694578217077601527969931429131147524626778051132663898870627657698325608165357134598660900785069033194101170245098643450954325199283529275814472773134902764389534351758522149584588256970252821764151157751140975244793607569883452680742625354779866617879637125547930025143317700333145685162588637387137345070571899294517318862881561289521007345763964833995541158475945030256522279849963914356295599764584150751784679771314107508163461167680746362878325992688195917071248365067776860099816402976350759704944095410709663722267558110354312035136392917789313554629766520139940101974257568517004690505134516749028805492558750212537027807958482307429063401477717342760725125242172837229863262840479766583459417500161221171979991024047272511745690736048483541854371439494128781614235837799226805999609379675438667840817055080563624349976608909009586916948820385735117448699545835952954835087617185773815592596960939322957023825819431263076397563049153273245743868191848564150913309026502873766641252958873412722131756720517336076469945779423839583753310537510823225478347082915121590865295215739658181221790324131963720653058254277515818621860000536058615194725769346497963405232283627107160815629245828395628675597102988244151110623518261895771748917260504173271348410723866615701700694958684065024586067682946643385910554688257214072729374504428403384816627121292931161503413262614980384139795964440937382420753890159331819528721531332459107446767078811407691575321486163080101254807384)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3138742452291900391002914377385101281933324717020810730572,696981374102832879576696538417925685959762,10385851615283154761030480879705203,2535569614457565370476894117024,46773717464514480085734663698425381218877042089134,658570182937877378986816580942228696264553105737735347,210648890629213355606990308726474391656521626638984498384474627459,1725642299074598121766554819584779442517727239839061315249629800324544,120329354184862876808375859384954011747231494252347291655104845764414618885612,1584742191379025358923307441646,41964774794869694467477829192253332650339430423970523578346992428581805551,5675751684344114620640120206479247495157320824089416152381693912243711]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 98777538916087270289869463166853576415990575080273354495647525269322539891625313264108885096250487704515420096187667653030894799849541904098239560868265694461356924336455151924884623253507504586031314833166619524566246265610918811915554347584258024700664708683161085826201723202293866800827712632351228628389046051190597219892736581824471328527070138037663898250335740775861022784542180039709421858195137144822227760416530694359457441524866555557975718734569892837812436281058657155074461582772603955506649739417268308712199497462743697870955380170131771108050318918907453171709522010194925737217031826336626284081028248223048537790830700716428275054092010844285111470996310697117239561550084331596287373537909493539104949888704245253010164917445053698119652310777132944226402064308487454982264420365623528387759945008685097941701525742884874526166196390069454374847396817349739747539137600913783632516822061131824144137109619018116615280344159857479322075959433371815672643041671825388722504536062196242127064937455366062525496103317901486942231344754566923181926882793581518496679372152290032123896826728878577051733317163358010547226746133590281234801657570881852575435839027870744181565330876952137630927863657313104059412110961181431539647864877978695144226192139238943076231956121186948024240513468757248148485887173317733163700364603814035952845705782005731257278466543695479007994975068506323742924689590711398831232885362524763441926778613488262877747362792802431694353895812102347840499940370357265963230850828005673335260820875170197764997604756958892183880096044043244545464084018472682274226164811181643713514710217043121639544669212661481762481608187171567771230011350793769527404779962453400504794804488702528435120290755264494569189130825916982311269349367579539527476753702708559803920429901895525025276912893634958070373101795099580804860148857664361392125168111985755942189411121756279979811443958330903380135944534362065328534024046547046236802866065603042382401408896200711059303468284835291626183176717207705928907439120414244572675797393602105379313893396098263275350116343858529930800550228941005655210494139880955964592697126161570302772728179459634900895016682548465012430781310050466906878311885982336340851515964286442414091246771892214751764217918013266521417753517744030368862736180503422115567644220641095567113241565128003632545596969860620753272198291730502223277127660692285475689312394814870605088337740730553157846326253008618186997008375517495892331066119922176342590911023727431109465615604472881279809364425552102779419959223287198089636263938249247523130318125434684658483973064860312452678664208623963666271789769708854059517590704083182828077059039023042023116275577146696930509021154348597407592205291360590546161708911552659203255958)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [210649694711158871833812237395136437906369938610569738858648723168,210648890457499025415339370931293357115934416908288710444633710305,345587778496272257620813585654909237964121994875536441533557971537513318604542,210649694416919727987561576589669194695618117419319923869256933142,2060145019929353439854069309214,1393934830117289168279579051821067371831085,210649694490479513949124241790869851998832958233019401734069837701,115805894361246181533707666964152532087414124262667169007724122808840509349811,28271278678753223895974455220560502765751198513762231392708871275279704001,15542299816073385183413434891859098887912052790046466616256903567154443120595417063375,28272033562197221843352741211086939453733540875774257736731796081333395429,2816230980141994361817759875099594323092295530856451883393026924263703403670429681,41964397355616354480988635499452295440999026510805318607289735447484719094,11414128423712765836063705030813215101910002555819566512162414436522895685869327769595,674733204336521149487558309331676018341142962906755200274181971967]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1019508736382930522032332468110587362680926865762815755028477618278802436091025583827042093070572994759013130340220872985817617134169717082106226520951776731292172771420034265697813448281472629801966822171783717383365080531226833257250757543027341657297038290310451403533391820852874427960871058009627174532322392796911292168749362053744433965535864337474778185232601029364802934390962341006108729172195255767721042849341536058045940640045981354897487055101483267085327106696028682807123803679039688365412632549201321622184350700745452045195163136946218508606300540607613450198409993668884786787700534617782927432605305532077052029911256009509715445011829389862689409904096570240811139377292426267755476396438996889281189439876418448787722138133040062777416400770189476193396459978809811532313712150207476548704162338246001479538307049506873208591006409009729896673272553333759755947927673529988054722035680904591925186128936298085623687443132675221164188681756248954451112122940915048108337841640595050042855207740570508047843700055495640816653795194391222995669298452663103723823604059060337642358460573650217168314662871960887514128043544783287047191137874102346602837246951049802088662764798748753665248776068654478036323654785805982948250248018719976611987679128975822736088126061301536530109084207328040996103129770376775948253697756397232801743171769906666620299529886201475258262090190075028355983196344538653419910551566957292912180585671844232765682891271113841094228828111334519868999996827132533309986600252325043625870043125037992934417128776921572142041571722550014598616994009353555873902821981410451531225313125644936557998006495466601042090714517049216505064666158935242016356599116209398378079203374441661694103295140678647659561833782134318596905049445348955757114465728722088657030900254403297487447406228402520949997908376742381136852333284762373375322064709881266056651618596012379094134036905636300903692688955304333847979303886038497021937719494364972333868064853279770092836179789432553572477423614749787345751603342288759385827177504107962583725848776522970691796705628816917225656938734521906916702668023591144218831486389639712937679983982274697852693943135646879336978712807683341900269688003476264170793005203084701103713292725552886411826976667799262534606629887398136546488341286721924235332459793191772249223301062037272710065209168722248792707349449682064726051574692316154278795179239273286491052270493744150061927320397545982662114454814005044209217111268334671941568145227916444776518337821994766095118864403597612867518319373964415736325146425370893455040714965993333935369855172192823885139641813210560634838192702491544380117950727188266741982284982924759570773729000263600522912753314846258651160835036937504396227908755520302276381883679359471599485)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [210648890457561882408597741833633600029537386283188695300519125070,25714073890810174746397197849796944283023450741585186950373494,285335421148453955318243448,1132582019070772789593884838958237592608890,83968790560857883665128205353010952274606923972343530946846854,114737691882038942499511123993601401563862595952829,25713951386955915216850536808512017001771154373228637547028672,1053644765793973547315362121225319403101574807970930942,3783443383625230885503444672842,231611346660171158946913384381127171825423049734106233481208246804371749626191,25476241667431425252390277324104017,344683153068706837020228805033833735160661645357332734234770247926988923101634,83968790560857883665128208676405539518717547222981931212235205,3097804775083774600075650691564403229553780589876837078735903888959693490185724385,3783414369405650210799482790370,2003737441877826417766341115988331281703398,951995691786179113450978549312006074959094488387764918442784338092364076470411801410836393518876131222015]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1432697900978112337203724680526669800348982421908849154633681116537083673156133439246615651179391627367089929604613937460727077763120793678808973489302547652256327658821614147076595393896329078075665647064420738433815063756261027960715717836550145156274345920221081502117789949076211357547453881274536793526958422369583716032944645140549172890203015342032376121191814576473233771368961409452792584969394965373073021825900178145806818054475498136234748117084396863394662542959876397804677718017591047193705967655059675817401946213249076329958089350627190085182014798471681810737092868284605187618476784720851941409442747253471237024159060786278896468495730736382981028629273208747779105330850857698414794024710744407427794622457020737908435918207282733765213468441872814497545217658150655422679639903134214803580152331804178529655382582272122457581024952878605752081358972303893272951703938134687261886789048689963480495634423450244662220435079785220726113566240275716162378642450762337395372781431901696420524905985957687657741331160661709871380458474427903453558885001797411966653850247932656282461673869682675589465238043503320161598891655822436439548697933102037514231269739234294585894719756683601477975101628638732616515845937645020691919172396764858405876476195644718486114630652704899370326315266246743617089215140010806259165986706753979573258355994477827531384852301807457669213599545662679800483086921049625019590919554061773776540303210236639457514360478357898343412454115062014633086037121326914815829234298778231070040857385915501715468765758660554102593031539313650804513711684373613815435818950893041695769533382052589644855545634130770451816222955907069136035459465201585165107919483896491804110275318463471900811063383154057669984362947325929932859017544738211687040485915650860739379660235077100099677430885746469208879885016319536751745889216337300605293175836332945386559330640801550532271164616141872917074809318774874961115176802816952115632764879117865012015057762233248901473669132849444403025581560169258341948242184474181525947149776372352700497835640250716299697185706678415074662148714446331489010304914636199660821626055914759931601296927582203653712108556735209235952601571802026290092561771868026757308269725253277056991171861618634240671903943825759192035010120162811882997247173248216066970918801739034714715940104620347208010259756898859157113860618295234635073832412836220044621398142059138721162126036499685736244907954671987180120769891473538903201000292084857652375352853559738430272859238405894566734237647297029429539589257637074408179112443021987525515326583721918736444476588630098921394855514191123228396515995590863670360483743991311583429131271448033171400682997137535795074420463691552315548308592449002571645169343037825534335691923884714442571275398977068757384882032508)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [3367337155829680722554127016565,2535598632220019807639113589398,19960030355466986186761991059464858,2535528504486714880661361877659,42075580175671683744189388354147636152489123260943440566074525310295368514,9342832193727102974631672406507512054626492092897227727704,76536456906851589942263592389483601785915447481822236602098550,42075957614925023853146513692358854427318554180965356134089260760838857666,2823590110077989199524563443026995090955847196089293590102681631252398873738896332,1871978128940227150820040270815,12716840893568443342513288226075340865454873226091517696646276632544120271186095927476268250457066,31485635323739836910340594918848150904893631533919097723949102217211542451351981850508476385363197175942446561791789586867199]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 651193301907676768902540884599813402029857493658014560654999617949485402689841067019034295220400929880003769377334647353788520744631581567566862607192979145054276025171185965993180525903294192577460035710024742606736862128595814695842058612533216603170730998315266190507095212638124524879553663274041156617027729396544529468849096427260055229564693262295262279898598152532439107872052156642969854736364193282993657639584539832603832858447707680260147014701766561185073075987022252838223487511545018898785713459359783420659163560555069693339611149621205345426927360877243277029355143686065710553628142907242623748558905216841284027848678939526915878620841151128073297107411301455182808677993950374169003120547403172001529435643091857664902638685124459932494966476062296149418462718777120356392756708166269147701156675735776119941220933549146651416473988799061463578843886705911885668357977305616307673088643196578673577533230125105949384815214976117318217798810901298507908872356053782087499437750104539698393518306824781021146186475404251390226007453394904092588429953472328087499150771535605920692327967575719492825318134399256707182031239945031437792748634924596193008795347862358838794714101639886370545024886183738563423860556812716978472649734904269622663829827316908462176290777078549043232112294678126679917783511727469984313153875656705718163885275586649775365208419650092141474759215994274435312006412122767266524020383168950122057009377831923244122536927481791479568256127106355529329556378826305790058255985574444851562669826936937156308073837926664448437204081797743787929377692327431683597222405008253462916583106729745121222619680303327539862358693484093428649813241105892966134846256618396393929996613396677299165574472664842501590249999915634690830267606385772029479054954890056703752050835401093042113640678171128407224136490171570482258416570048917658721745833120057962830049576371638686721037161402021376630827073688367274177955508255230792723058251350420220271277026256922700829695169708097573932397506454140944841190308658797273662327997522502974559914167652468960626265652722575180498567666019639945514224807477363220203208892190692407235061347263781363065877666752726581920889060905807266496143005876397402887653986370408820948971688724226719084033346391214664351967087893510437121764986907204466111920566619105167161578551647324214561700497140003401453735848751949271190979285244937739965688056137322528717527254637647348070731857243586667024333659737879546210146723098056106808991387838889400353788426873860760765912359965940024475362790252911330346597650019156480522450854310413878857492910469295749475284829580889843341988161714509743432103508883780137256744884160324115621152126766734819756698900893695336845332871928434287092110089357440648375959805)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2535598623364970281461831853400,30992789678530975202189394372978157,3138925035499288909472313866110679141454634707734843778543,1822441188097977417226865108464,376363163487786794148836305965008206218955428729453271928133563659794713994751]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 61317044261844747003748545142920011116873680314272400407544000797281808524316218098475072178083202249713086625983696008799847067497912163912600450067136176091583201767398570662808277976507302888778056655627137673337945494253085807988368710361915458569039170433664978278609725898631734149386349695455177751884620262543610551389852123448414253891573117034544908471842300823349245485739379028889888886441030396897221022427664444896608985526796800961744188155311484733717573939338493307535385829195380137052517822709030738280327304613197834577516689800494204415985338046244744501565489385046552934829470574408443895974440725709756085752263893062322393294278545039922076653333970297889135601928628635965000011010550170915131178195918572349206519139762361600705573222985764549112715104217966682385351016466821593545587652926235734442162654005542102945087804582155805367193376352484311770244828535200622486041610733118509637900706211183107184589516977268772400127042279054754685961993151333319974277673871146483496389084956616076884489764041925986639207839783917619963044447760296332213856115947231506648282858824141220673893701372338181468000791120465205287980834615581201736193489109784233518266017786267087089323564395525229935665926871243000040346685381926166287059850339786851078935153076822690820383305147455368795030269195821927139427049543768789466318940042458565269183848347772559408562320311593351457368412524536388556684382838865829049081510783771257099751326334553631694939829811164537701881171952256833867272835584891908713067236856840190888858616090599534424529841453415536353697796341087819830867218175454790337791178067549465837889264805707063446164820979325733473647224919266624220729034662799316696394670271457165483969785639638194020181541629332926798379226489583857263954062686973655350748079449065361170463846080320339862573557544040466270798137128266603322989371677931233718786797059789538051763346944605883267425054719252335867525631712877019166679629100521294963592964883780055283447234407541680260601005986543767768717009264210732740142382841244275095154234349613892710159610683025103999318274752375390765025260799607265870511298702582564035065902151248327447971389451727759789972478537788071271210554299051429285580936514844925213136103446038429659245136056865020337293486673291486582481860607962462800845249067702486809715830596661548549857305561040201537651224329031210409410743691027361855205494461030708784282948727353748349002676494206909097497253622629317688203675153985670435439603420097837274814240135949300736105861030338828095864358122956020458679336760971584028220342958013420667343463901975978662061357673994057612596374378410339716256851835860180908741520583168269246127077530842533065157956159454012)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [83565927869654366254693435583032465133173774312646450940274180,18824235340775347997534425465775627,265995558306801545015485966,295005056259517751550961168,261158970233154638063101458,5174360963117194696409209141979780315047683605,295012141034357510748792343,309521316328595364503643673,3763492480676610742041685419546,34977260815278487692828,345591312190401812982887006099947725663047585062797628031483806722142178272820,4129955372563208105190902818393,18596551996449538074223,2535603466890064579184571410052,5174322840856977451371709639765039052998993590,383170293290853103796066174689722417140712127477671632,139583219716643022757180121281525983346585256879830,2965804783280751149897267929865136684085295619087774170632468570728255,377182886458134060153290605522074959534712563228501826,6277832112066457991883334463282903981228464064354465933157,696982703006072400959157512361247574583143,24795396738501280458600,35126762262324090005355,1862084285050087471287615645548,15497504150216197642629692290262893,2282660128310595799843307165452770002195740952586882489257709630528054234639132584,87048562294651247594203052,357111451652632730801841672458676847845641223175481520917311809525,34536232504480978462711,2535567194687464722361937258489,10571811055958265098151942842342179789349382143]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1105872844827394542947652436684568535064034696622973709340539937613808678076600119439229233489659447174280349254821602430543269406161709949598068027579261968739929044317876995607556984117574824547388428825039785613286166303841281323243881620670280672295071827939751423077450857038788615778248758324095665423810383218943927559841234057014774115500311195791731092333285700503208076188144335022855212837171229905654439823380988219096603610170556578855821591962480566836247852127012684423688377773549853431391926294931412005512722718013634315087827601008810147171799533012695535186243813255968845517575050535701418619983964166604432633311248326634504825706835949300797177378263267931412791125989094183634113900963511739182128742729716404193428954219032090795585810490264019264995094327856978819971132188379505173456821770377323045905508634212702035614988807604959040332043063224499915437811425472885859009353156696253460151797070855049140726523682954914961336055780651723868477812732829273833776258755774911570046651963089411683345734698473775330781212854107053477755772458505017968771355372030795947552653009613459922467982384970979168417765294642908860777171815682702805401718046486368869868651188361182437037598064493817509066667741005993097962112833733682742916176940081654949592593174657362125767888348687736476370704312634461175649575033823611499082861268629460424435238254606508207634000071288453309441030635961968306001159468462435512985516582919274820420292942294875901713820004955140879770955966724435405556921463329192333982914976005672461325835018830734996772469193137885420865834034445968050246873109880230234598618156059357077502811098528161981711720194564294655907790162991042855165010568740745756699965035290859282899339433586324257596411998446005735495604444486285797270796124006772820868839261945550324465105529383332066763459428891782643961964592782203052210013886740279688681327807006417349905758102865905169437830690600288602249129508528629236351052294214196938843901839815557920903458898612601788250010500528198144298220907387856429877310636993970471527323397990676700634702080123678870593967676121208099450883084130056894006327077138648214814007992757854762835280508344592928566921098825784045484346555919904285419355093064626726500013774873866079007083248506624117759315973812878819029006423450202643082357528605276411964937121993950572957257579487950333577652477136343519022532917298938295500911459422175178673149343889796743080303248754024847388326142289986365585212220749446519214570263770993093226640513245160477686389788259628925807649095327331686135752951025333749507558912758451198946068477280837033745239032737170817980400001004820999528635600100598310168955841713870935998715588533747220108143097959477631068420229436670071920457441562954074342487727283965837047546182816789955924440041696690719394448688797374159082537164)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [85080409535697858171204295729114802186,32468539656637070862349,85080409535697858466352200908467628048,658540951299449868091886277734930964181363800974846015,11196161130149509547426120221242460339930949733,15254035992299359008612283017783398,1393921536620168840063261458843944339662964,19481311094466365253749,1465890276201089980684429846646,40640852871619103051616832219406006203455648708587413039426705831609526397,357100202914512806706957822877860646787916918541629111713847994591,7700179582706016511412253341943068754445467583043720866034,42185199317173407004378601839772713417727850732435368178560711314519779647,357100202914539745835977149507424497632793597703262002890196543909,2925364863281422927907280877783250284373399209588558597022142177896876,1624356272636175504723382135213,3289470593595415338009938045051651505538570233223828568084098039835119,8544966784027652550444299231642655498981845729963237303484180284081796394042213358594170540288511]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 21433815369187894830109595701413156987286182791475235011280243500032387553549322344009701171434498285249432180350025500381887294789634167072326562635650815628242690589523388911490945464500511616535539423278515712743575741833812485642651527063089666248433494568792466595451709076120280026257275816324466815255682137246886421424315442679053075410694451361320899287751994878731118980456216381537131700666680093591656707776359870252317965973556234829353240362860280678891303701228025920393047118989118785432555017072448871854070803360141517991380064819298943917297184918226428514913500416449153034528314629482387587333485859109672032774919566499533628658079751269802340454035997994109949790048923993000682617773046812950070254518808913537124652565783428715662936678660241703416287075757047610576420588266097394837362145978282866752751296389827509203110511368870908323954359361490773699149008171325924622343743438925662397619059097036905860722231453951702193793599026141762690963160389351969636065449934097843074384724090586001094026555715194384557422891632465974046591559354669092801998173996158264407741002822092782599173320123876296791117638379201237431121475405429282241773769881929747525433889215471637970755481668983936247379298530199509996028546843819624624796476101425994913165409342326733270482952236515296685479452966069681172453316637080301444757513607344480955731786260141192932081169539273439070888518742219125334602677642742165438438490297340062681663372477886895791898236015538770451421689105004375563595735887119203194926952025155235667674262450757948343237571693994040511632676884626448351055766049973747531110916133625822512414312394536831970146521179994727517496107904402132125358368992362672076858068700919303707118553802476212047950923111304243472495510472704488914183964725020114093277599340163607178428934441083354689519209426013117638010947013757844816989498257444658350005981907285061833549806884596489715497458929941205975467344997021215375731265140374986206003791043774291063173209154359812365977063728454073380045302278504151956509716931774130757813074952961882722318912189773600999403484172618004567332482583429663334673093921702907054459717131401881426277513435473628084630561264531302457494192427881418509615357012752195674367182323076894683373448165930948219848109921547079602136940845010657301500952815913270869100893495915685509295420555380913400973903025460318034759511640745169255144208602051768373231699571867910278726052093384749399611812451668538604216239777913806830191338070479157371165834982554843254561013805782180361522352250935722157974833733358175604328686410316238138026080636445351166385320835704569820342361422824052897681695340902628527285339407671959410886530410014672876797685577555133269907485879880619112466001340126825586743690625351891992381)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5983572038788865088123161797606243761160524830465726409455,43591333363587989099970437362695560122944420344044591109270385,10385792179650617452506596968000370,210649895578414404207596680139733366553802795949492058177612966842,1862084279737208899713297312699,1725643944578934763614712286558355074664063929367466182686416413551559,1725643944579547830674362606979979106680081209588425266607316231678937,41634785248433607364545872227754748872990281281471507306655193521776520180,52914243006853644752086192931695811803309576329312342794951117192587780845942072948018254481594800636522022857727]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 13681442252214641087013675131959384501199733326441320053026500266022833474177252294281383555409056916713305555910537353575980082165907031671626035613509944686003568931388398569420235861559428388990968389910105331955113502927127318678078707472557256853131582397110278536452677729151952798807390194560840014974009989070557293128248936849124210320906089757201165972882782430509733791055714532850934576689846339703087296632200412074223654093279432243035849252845409387798288100500993911990679654607882471563415969702407944452025344513149592936795994905424601960743092984053847306411395598869471080841524885777818281326662162909026479731122062864477662251480583534711039966436291364618723431422263849315243385861427858136798126281294159153865114940258766509690961832249191179477768909500288226262950142298511970195123249648194869264427312581764147839525462343313726993102471317900687583951293785323423780237185543390916773140692722553555568613588088514043898809425719059777063378292450727135140769303285877801784878021497937707399481285185483445038459258291243469005747083500776091786293181391590937743238055428870619452182706112296099895704741251353869262007074760635720875074963214506805648149785911993588497968642465940379100379653728536639549969054083630102013830544051996465341482309713068106114622504453088049810456692605453398665228573853545687414849102118866647857117709482705878641292764596249770112966885495893824598971520435324748895550654395964235800347682618680467420236048030865104148472581328079663383875704375990367268797456705843268062202156090205485386981350765529066945983408813916951577286328844585956404559432701995966431403554529731303838565207800750615062101792266149908292428254804626751742498004996631644009477718043140704563573612392456115747542670173354140659750051096605470219581892087732422558991076368200690551137185494301613625694989138285536218135930682833316815348535150288943790971913249164623139766677688556386151492513277157026004467292329620457437724863343295860062578898438731558012987639560555431956930477560287621673751808275485431828546863583851719784948429287319236668298385548655772253381880564137653824391751840378944856487330479472921765586472141561263298011266240311944567090632181987948295674926264157543840194194659756609856684301944546495253283011783107865980106460581217073110709866886946458591843788367088727002640885817325357565234547040749829278210139106138001705608912645372345255585407154959696382274778427017315954691113686016336486390017115931992557322673311473607696068590670045349147325303985893909646806692375517815496992032252939864280466896600327930447622775774283021170846289432489882986746599406294726616183403974412499025852596340457482968827784457973698185763722585232488318629)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [25714098581349414576122641618295257359991036238559110941273249,20771505123888708074341511910157474,20771534851374907582130056791616677,948683695858938746578189769201430337757898490268790419055785676850259096204897466,2535528504486444453575875587259,30108635492477640699075,25713975906877261473671743538504421900182656133045590052728025,297428516934219217846889729,25713975811095559329510262915587206663235699142281367199837588,43390466117042388972689286634156383916373423982596793980841365,20284588605422479766244762825158066,25713975811095559329510260256968945907008615926475415043337716,10152016779162188913195059869293601358606877668979820359160,11415435664691648247768028806380540043774424360219101477972890650587030127983290739783898378038783]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 17691172902267169886425059840667172001561190066536815798657043703177524814387144768106398675384887787321225339507517661722870137511149484125163091793591720319611822352513908312710833900177012789364507064027085744628576076566507806576334872364705159012226435510199469236736233389795933537592814343597697958338720122659854841825567861944600110288081228199258048328377746844708968282508156343778224164949965798098947892868610319682580118387038025104679879985457546443754603344152497648469439887632705021662770866634579283073699794667914485241566784142695107667106743836460740201129608218094450441387479574411701474644895224482758974790613396382211452761855406093714113421264225901808399784365282947832589901888548785386099431144177319136203300355465134773564779383838467252459621165859358441127902646242154283068360790881317876844033910975301182445601666834129665109491257272099807196589101147865952420162724421576684958584738737316602305460942753117170169639653359171472956489235765854686022747542747987785152592143650954987616096362442687161082922613684266096968328233772878755089782375432273250045826691618368000181761372320286362999381764243350234146654721640595286985756947059205208011841754597240792488057957716695541146091490803911733801216368068871322574880057014125934063182922883555797510087677884883369925532106985837479563834370467339986758805289259165221707738717364920812266473339338463974582258978790333137431363680902412166836684611486436069021908985793370976414803566451148016363973935572967567689422893744501617688848179815334115959089665773365520267928111563163819623622874525017309117506531055076246637024697102590991837273040585434004394895179030595202296567585843773041553045184402915010353797474349476980202038811855348593885533255867939532686508856347882595458880127725442726667759736039331687911031345357683661031850767922459367569047187457314506897669612530154800542976637919321236251108433347008557666007038333442535900976111452515268150259481452324719361179899552887615164721939339107784004567902642129723640189014550829359167723339782653780436836687584182594061977137098516617255060074352959310352322457181417599407996802667335026661032849041689521301019760997827575181379844282077777103880468971917645076907078781789303791954072861720048220292421746078122458515614860806058532122193467933512974018606218898641733971657135989624440352461483478105317763417182065741722583688065273351677247488087341462942447062665595072524302269546950142367647778845003250444198605152958691491851704572434557411581533297456396738574817341596721755668873673507062238008385925705620144434452150123721617702560685263797510689396733193934824460508450922579062690230791533422116939778375984090118309568823965027496032261464275674978580901666787652976369)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [3138913062877875894715607941524529529664137686335451721331,3138802316129805508216078139102645620602040238391075171987,44193934959574524477794963112377617426869598869565169369247415,34536322565478410055352,1339498958115557432478834268451795490369222,25712578169175248003117653980330864713863500090312930722475751,170161143213603510025399855116448657235,46773717312048705250148520818883957131351186796380,43591333192977403124466724669131420694696689531090669899509684,2582552817688678262543592507159938603022993974868094706388851622362251574739681983257271152265900053384855700270056108031]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 11780589737668560292986119279850832068371751956952390310254426736215494658582711558130717027427525815439791349230831384081098996802229120867078379553163362615002037901903398739926431620897673168325176650638941808685320807029379534410186482817628795574596352156254616987051851355066147926909485770628908353005584792487949610868703487532199750561134136562556455487762097241442348570254189363075463264825368198314416728730639648144048511346338986885607138391120160104962663242572104123733771250188133459474645352360137525777366688898167280313142383861521754686060267648202779983779171570446243920047112951919874635168418633367729891402018173280937162940398283576466234103076866121805659100010334105083709675088440426559374345829741729610136459559696164057681880144326993086504514002860109757005942400931016802372886907522899853261476720865489688832447987461058031163562392159589185324936983366126765882051823771790370245113226297908296300007721664952934610905328563688255334369563513601739084872877468855190414182389662804273703111744279433018128619086905669404255736660008867542637307977922395371176835740489984861887785522657118740501637377389800349439348909568255399525781628455963272266555637701538784019833308502500417389053687509698580970021464806841545597963030551412187044504269717514479532437914275781651625336783625195103494848804967485510564589115884962284483703375114522073658637331732303970724306607414482733785872447768271501668448087169237567892172883378753383020221947563197789146586258493602335902562959217063886071234034390514913943565428558393870377664603437309825653375296960960670274352318816610450129887107173535684216897331227689418651665589372885689975079223003451428253884506079075775419264412997742246520071431633073162939739182671380853839071812373106180000277452403314002212378411622955067371595297033154283906956483304430354191280515117625262319700516319327360633207578233924447910086459952115493433452050001610552622498678557369534512421796356903012630052859423076909920334857158379379235548799212829282772653966532813578749456882584563124358257650577163041765455758724935032674789593168615959637015920389064570972315712323038897599856653699058061161150507072032907771121695105217036533628688831615565104607189292343160539801660403671046302366161170973564306852082764913945547943229758554071445569858067445907154617579014911308200955547592943153533731143188548273055250730812175155642037793535062450606881515571359224440607931285594052492083388005124579033767951773031693412818748796276134672142409452480710291378105545014220878367779502332391698605851473722079411355077632520898640444556879461530881966493269745918814065668738086113234321952059648061674716625112140354312620033256024792988006862445429487977052)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [383147272008288621948597946458142246329751552370569332,3387157494051966750932156608643,236630168396481928782963299904695988360,16714448743360997212434284463812745,4340533261757804347915958766114206966422446640137790451850,4340551220689923870051017652993431384108192172236878540939,565753132672174828649608155279417366662553110789386380,383147272008288621948922484820050227442233735951839373,383147272008288621948597946452096436567991298954784910,4340410536542314397336111366291434114704720092170291671183,4340410519004205535492787378836127704444837172128239743124,4305962470803566741,28927161102461859164310,3723878399419478584238955851929,3451235228192005753576025624616749452774831838779716909836134848557214,253904972629681872006574239,268403669200385184256389284,413471373767621662277955749,3723985993964926137249604333734,3723985993964836027870440353959,28558900489820425064035816133423272,2535598628087192530390775525545,3367459261469784698387616657579,2139414281789306021509197721772,45941003082534824286924009231488268715293486439439727134801667413376397485,30831451430294897800409577956470960,4745241893438545873956572743234002783399162585827866363539978629574833,5709682289068445435367653928243667139820318899,696981373615817339213923635121848692043956,9679046146374939158731400520604048405415129269,25713362872745973971572664376725221779711124437282553069990070,302804980446912144599422940148037169734853349241210205041653608652,34536322565486464954574,201745666943330801656406331448011584924572396080004246243204675522682975318247,59621714433636843155688,59621786596798494798057,4090301396164705704361229644010,111947935979,4169529558678970041954773594349,873017064452334,59769360522993985810672,30937186684573605237287984791925618482795653372538197127885042,37780733498543997513972,21842746636452204703990,411420333265261085063220101494144201324705452771333860283361161464,297410510623926146120347898,10385831803405642486952454503821563,1267796893830773849479407366397,309521317301386068491071743,2535528504485291532071268741376,1725640651762235560632986509748099371812873223710440541845989873840388,2535528504485832034396907991301,33945450215193973846280,210644671632128642177874754374597128188750591499594151114702123273,28640030157249989430477396732702992,309521022099574049157312786,143572526677257799496838896751829086488,20771623995146403237001118296863002,412262447948007033103249691,124239058352607228393562359410718467345039623876896,696981372074324498775601407787229225447714,51428000841639209331996924799563935590616830055913654638670115,85080734133479679112177364690332021028,411425154079573469624190843109615404124502996556836939997584453927,2198845085706867772596064842027,2198847497065253061516075757868,20284727295819214663316008589947181,4248764971648702724182182490414,25713362878736669182992035438442125909015168534852220563648815,2911884889947823135979086765477560562742520337412948539050235435315607,18554916981897254793003240806308420325017874843,649561485373487827235755832063880149168137998030139807,5709671416650001142848735684060898821847708064,3138802316129805508216078139102639574792314515730771374532,294996496465969952686633414,3367308141019678125708656046535,2179001769923538232430102606281,249912469606897050685832703600873992654,152332475609761617923699155,2979284756414832336253885125131327269090068247724113141332161631515134,210649694122743441134569286684548190086083059771826353155355341311]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1784287447496351864357665668186353604404949136451523671480587474549478056698058411865219238864994938473450644744052872907073732161303313743627921794325899390111041369628349244182554058805711312336116807844258457849816768568623454515311294883365457121937629604284534444223565947460621482756821694054681943661175744573605687498262929701684506802583556805271341319943392353685560990112889886396025384328754615061088964970350977329035370511100079593270379603673376483823986390420558093072982192976536499235210315218796559426675200252982391409142756703818564436386419008283476751932106601115030341122576188667914062041031795698340837720833512002461330485132525060449112045894843108471198260189749209690189748334091531514356605272859507497221829155844613809706932870460432298625203655025512996339091876664713969855363933687572304028842951689180165441455719288043772484301124544795474265190930714091111330088292167189537604462808419379688020503740014400430946821009025177652289421718111006689198941936828063553792305376494981416532269909315251002685234631491102947046090733839942288937229976187063278792706679806121443959580815384841452823354799109981349145754993982369385412278927748150990711500907780529761114483316456685218554124709105519415109815313426981820717372676319166380860004255537570405397349839463118780876404679899540563510390911960565618602600508203832660873956857248893597944901826536538531643130325337773406226131349704729833691743478968878070882544705536874104620185481000607546638270826798444155250603010545871408634372601216714449269663195684138774754531011809920614932896306392201182164880687231309951156976028927050201110477582295124685863176517274490819963960542396748669653018159166531382102162364623248485701812005638400151223646488603661995578108457236987130875321069802344697270005402336935265988130484348427809481619884486651350805718899409045544218667657791550947057388670064972373539280416509796366213940481706539130481509578480641205395570917375406652688517372001195104699931062939648407145704950094500839501701510129986920372703811608066291758158404728270259254312650988703750122661375767440326152786118695210027542269211661053168209598984489721994627486317232648712523398972860884297919662028976563209338700555398029284647809021089898349881521731961460119068678483875248922312517145205033918015227816113169448926221253994991129578048757088939000977667929454521831879657547121544450177296316546250296079324917201549120380098455943443444784619420413455621104790852868895818402450253312193669237104680108155571016066252831428893574962063666064501259060716853988463440777757252322952971014427119675314289717043392068755867489822535585844659733672543865153345704815470542722875979391827326134589759472113967503868807646570343282262411908188684416296147771181536754344722328679794113834222399562094628601039326760626072703365208214086165902016591886281754048952310023685230565328509184425168829166141477868680792961242677363325273516465597219947744850690673149490871046911832102060128820431255648443126308486425413406932382522895327092285072743627371069330267428464818976583041179521336957825621698995639048127038291487043975942552272592)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [25714073890810174746397195191178633999523094405746026078433963,5040518369665793692715454110888896775879979717,1725645589882870028574919199302129705996218108984162320269771318653832,171899645273911013416563970713572787205949046649100425127455077436155861824411,3464563796824714405263600318483295272594836184180822498440761259226031,93506482738181996591337674663753318570924999154331788896606626847534894399758744068453333,93506482738183808934876170263993451748945173052371953322571482854980931985544681261265890,104449766822537609620325734922558548518565920702592386174362779406208791469815834828970266699286082540,187506402426311065784152636020540944087000656802649193162020752055191592099820008571827199]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1618464864204234036280120670726304865464629500112102251562313408159883409783158200330944920611031496987200276147577464481412062910069754154766008887423474450734760685956215723710654247439521434508633860624383250594314776268182916610460648741403906516085130217394998828478416238270046307698449333094772103466887624543470710626106895130746197673952780938488983561100996982183078771227066958950316867575880086794857009722585702926811004676897640881160391856867868774302938201120820409426693331581788996052314200868534849588861898701463612554103795542021725693030603182679670285975188155961619761833468482130206857678821883359082462396492447688489354257057648880571730248727173369545701607812946178795038327495410315441507040135806637836661603944800342490805884545890023697130739862150279424987477990948264403828002424417862571212174115220373637453102665945578709725164566815005098223480697110744510951564755909829765296403198602033231650569629524125308472796811412768305716223094467012032896876664269274715605090645724292316473919023105984876982097041770291653252139901789175237730859211152331838556825329965474198977345803014275928156635569606822783735052216761505254366391192410616774758912493697903335330545665069124695798386880696307266198866148775629375371536388893298091399034668589841720255688324788971142987511018211428673417900656339743327560867182260906931231807070264906874968861777826114946210699577993760996484867339068351399950946221528949605439059409507383339404064813733108168210787295454322583833255315132293371864309692315467264989970556162504431125448301142390765917548826332791747804414240471118810896625720354294361113998986710008139943099999465339917428654493716427955804467186935895605651665918426266860102459679107023720388142699885026898169557091840789437197916604356041329011827792344868448297515053684442405089224740136347599115821144857302161665249151790204434788840067719328044397013469090279570086556413227949558750501267651743174449755882236628921782689934837962928126830631851228781946275776546948121997951424068665118659598717464172344537074541087498204310198472626731549727906532446177445726512812263993098825201214399821856508798020037256382019838793365849215902466680291304969236875482067427952560708934005896219305870070977490060031152867392420228124915255431536709243351729341891903388209930366161456461931383404959072188128048104153474816403387317714707986256720781391812871567484863739746232619724314358771324148915438168198434654203198918616793838684079654494330700994703033771703328528906257681967036589712513401071465362692244458278430671324628862218226743279753310021899093047515435874561002613652183347569079380727559451858032688622739622141835904209458502553287297081016310827132818569976550175330894603169499506)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [383147272008288621948597946452096436604028892066772005,30992789678531417924047163402220583,3138910077395495450886160749958419870331724194902018782674,5419287402429832294963489189862814477912465226902872421848,18021082011320260676934967690538844770524231130,17670196293374731090680356481310393526234049752813445709701290035574633979,628614882796516930912976104612333001991426129934434241633249818111]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 17856276632526353243367642365187767833957268959807966088538570315083618861329153218658707757263326823209217992877366875087554817846623334623554947290833100863941240852337512663362007965784714216104430721522039404598369717277479108261335306685257258885919918295558651683768861427933245893150983197144514629348803722523683724418960945402714070550594527773667294453845392444432628915586302662505300427061739135709374665966566485373363292666651470608656988558524252689918193018831855896531617382187328830216323864514174099097473583645095055546173193862468614379726269843663377307440288741237614705383331706377278268257544899501314268601751257660098177815583231223115536940242444390364588485770735114082560620998624195090083031752080352721499466283462058965929194862194449487043108137563494487620406785213049675062316154075028665061836744397203770598000562100884313426109438886705611405747761504444173432006161264474272081297840747913765998271094184236072502163606222629535978023528067424867789737982582107687247583474588389331935369630626741432550721320730281911001424533574731766004271176002560311951266854359495254975538417914286607489067849066610903988168848263425648911329940413596109605835467046208406599734963733488353797505523463033405975913896629705894571021633461257961319234485317176240851437188379560002039714375499970399883246993197714419580378534582956425712484921325486363370480003026582345633023881375290614237247414832372765405222110484669585200956536890910318631581948979923946297077021648812438997020210501160898107784353732526791292293602678816383238022092633446283525054695185981970944021392814700245622066462223862387688514497577081431521676513456669788412899826367553898924100274692770687341855175475548253026459747809550200855394351897134201838361352499456057906869914664647364910758476248536877830341869737608271341073923345859450455407772069767920769847796514403328602631077007583516956604032049037866137285316677257299685349836107671637660502914809653928276472736305780214029741367494335166743532683016662568348435394646033876166002630342808562374805862986718004278443830997678474926944770547980706404066142812026857409685609472579739734630616886009323185427815746331135597128560406347523212684957669122200621633653479442279421054329509475678207044308067480846282846930251219887918854398257209958072914128246198535465754172162611901394129460271665195092235004365860442838446262843240693389847509428280515327912881603229027210027443141239645356743513539029584977734970838255516450131656644728583336175063761086763464428109281940428150186494676305151600429805151043086470283669923015938694157714519164521389603570133385422908432402814241295404351212243864315606316304852576992489681512220575450736063361386572025996476102761844187122051441308251935777669)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [383154944981098481677887526885885861540515468785645268,28272316755177644104743714701858884170206295628028483993255482312739944163,3138925055960401045977443689973349171337321893640668608390,3138925047191391221992026180751240175039623775705073350552,696982703574217560393576175317703558428570,210649694220829142060692680999829853167371802561688758233998981046,5394767451119937070043330133515540422774529688190558042044,44193935142175635350584605902965088470074666155636045757446106,2925364863080334897235320261194312492139090597420649166879965101586429,107926913902938789026418131612992885236842028223617190466714134557008767333940082495617023]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 582303981054260582158476119871602750957663214215277084346641902936634483095154728266732238550534357365592237264947650906960126512731010590518890593446457216598729328245593717681854692204524838396490071672189941553665334669389433439020700930312826649838467911209816060046418851973193838445334794970418209985336121599885818994656226858058140296084307020990959937111293206437905151646905838585757360284066225566773471747360733032295027133985513157206107426802754682853514215116059070357911178736124041615831822734240044428715038626650548934056102439271733949293066160619688302539477640828332452943393374543528040564328708680255024343772131859572913780037480732225165113231005746142330279162002517380577505189234801242967719859677445030257966440713441486089318040885855799687269071167263855552186290535519773208000446739142915844502731570708384174563307496251747012371831704300876299391893250063011862581078174857146512677848352738249114801666204917794564161103997374739226923396594598059996021574867695566473133524154438334714474850567157105561670198863309148813652873489706963283113045326207693064346130156064658022860662631807532680226395831333143493297901397285195403244962816389490925355438115716591953204155924371917703210019034775520944725082746668427725936269928722673559433148701256287892269092940564796603822246534779612401182606265455482564119016508801069626036726790857644521134714779725503197969989593786922808638644283368022478129656900713538720303863853386904588296823456679733402505755543865296403485483934370785464445647302243850806538019083753137050289569745444015703432030105422994346734990207764219987711498853234618390469371608552746680203987382485807699717699205478672532421011848860138780602542866156534558656326213600180372714102023373566831162659986180966076433026492357949061566197805375616125431773354236662324183853687148767555685197141422576688577361794014994541923085625505156865539236083760795032112274713681044724947631612735870382494124749541755306454319506760179466853009452559655810517453785730389483757992583054704862051649871968380550530834386288519813372393533071427595086947619855006856665855344768378824396401938600508200830561211297517179647354121474597861546586576922957197043187821898458661794710826217770049513360433350539321410887910499603627768794868906890057216355821596983770095375645976187491757215713808927497026339296908567570903973333496916699300356271816096461619360111739716961445951006360627756532477519924069478195853513540263997779474547991138230036124734422442511872958616418036438239947604815254743218408964343577351121227608032237700112577596087525450867472318153714417867052251453474672983786983038836636439259924422001425342503199472305545294925164813617368875162603227296621301903535953568569728436128)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [46770907227574294671459710260265678291989514582263]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 248 s52 30720 (Replay.Compact.unpack 248 30720 63256726150708039702001365073238009490602264072076022856117468451057399652576315175315585029164158304144762989518121820627644723818552930255445826547855771808183434088854233237682764720734770098721064826401777776225827304672220183554192540493689913791810325730725722364323333424913999062382876408535992252819126002359411192656574473398926919167415427423764589775114818778831725288158032685960759061127467392554078773916562718078879040929958926042279792865737926142076387319682182573576422224508704822713562437054458701758505989417418339954194695152890471281708303278908245885992162221399977027112981552464899810790421443613805084208761253209809482781356468321200690702184333170217620315767501892461243451264651320477586655063896888119629742496999134931736006199875318421189807255568045789653574751970610643196960761230220780297439676295576333861837480753986992130467838681567690004377433070949945689463546917886673142993135313223250927937074901428189186126730103097558848039520576634979294477913076024293533194451168419101407007360421118300876196083128816903707043256731828989457745756880357704427633535340036551361944642685258653344913069186041800285489385043408774111500573115606667468078620234276798633044732801291087207588763759855426179951660336976817248059396024899371031289479790902154863300128559944350686157328285424464)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340282366920938463487658369570346110976 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30967
  rw [show get s53 30967 = 340282366920938463487658369570346110976 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have choices : ∀ i : Nat, (340282366920938463487658369570346110976 : Nat).testBit i → i=12 ∨ i=18 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=64 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340282366920938463487658369570346110976 : Nat) < 2^k := lt_of_lt_of_le (show (340282366920938463487658369570346110976 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340282366920938463487658369570346110976 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=64 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
