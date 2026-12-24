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
def a0 : List Nat := [39464374273,46181904453635,81366276542468,151735020720133,151738241945606,151742536912903,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,389272486318118,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,120959970021429,420063108370486,406868430917687,420062570451000,28725579833,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,204530908565570,459650896138307,486040249208900,521224621297733,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,208928955142220,173741896601677,208928416174158,459651433074767,490438295785552,525622667874385,459651431239762,490437758652499,525622130741332,455251237245013,525626425970774,490437756817495,525622128906328,490441517404249,486042933760090,552014168559707,486042931925084,525629111111773,543221297156190,512434433658975,525628574109792,525628573192289,543220759236706,525630184984675,521231601340516,521231599505509,525629647851622,525629646016615,31947657320,33021399145,31409672298,31408623723,33021464684,31947067501,31946543214,31945494639,33020809328,33020285041,33019236466,26577834099,26576785524,22281818229,3664450022650534889795930886262,66311590007,67385331832,65774129273,65773604986,65772556411,67385397372,66311000189,66310475902,66309427327,67384742016,67384217729,67383169154,60941766787,60940718212,56645750917,302267762492004626020765830,274910391472263,266113224183944,266113223659657,266113222611082,274909317206155,274909316681868,274909315633293,257312835670158,257312834621583,257308539654288,556419732115601,547622564827282,547622564302995,547622563254420,556418657849493,556418657325206,556418656276631,538822176313496,538822175264921,538817880297626,279308438048923,266113761120412,266113760596125,266113759547550,279307900129439,560817778692256,547623101763745,547623101239458,547623100190883,560817241297060,560817240772773,560817239724198,543220759761063,543216463745192,279309511921833,274910928015530,274910927491243,274910926442668,279308972953773,560818852565166,556420268658863,556420268134576,556420267086001,560818315169970,560818314645683,560818313597108,552017925607605,3723878398533908750322635641015,295011697808224143180173504,398064284766406,398065358508236,19797929666750622442888318721102032,468440545136854,30506893365331175986269552153202906,2416735833167861125340178551004,454574999821002989960433886,468433028944100,130083280804198016664320581103066182614669075943668,3763492480381300689685440237813,27585315141255268490995351576252662,36011917996005155180794,28883389355891336869634975299932411,345287726633217,252565733509590738456048842815684120836,111413072133,102286266630,3773396000105323967916475683079,36750057930947762262283,113023029516,102285611277,468434102685971,111950074132,102285480213,111412810007,696981374102783361978077160749058582122777,101212262683,3733781917667420008022474756380,236619865813851644096680911161841193248,32470161148251430588706,295005647095979992025796899,250568889313218673551303019961871634729,297431763849446150641553706,3723878398533872666546276143403,3723878398533872686337485443372,19797820673622551787526058064613677,33207976841616005435696,16771336546733791791863159814881778714424381753,112486027578,101211738427,3733781915305948501027127824700,28558900489821163059899554081837374,3477198968457204031,20284875877634163164006128634532165,110875087174,696976719776319439693567222224401157886283,27747505070471363116819264557584717,3763492480381300689674971222350,32470107067667943395664,30506011840789485334709264214954322,30506972598331164416485742591906135,3909597323735077208,3723985993964926163634930585946,3050483746679072898637832458587,111412285788,3773395996563080669823899799901,696982703574168056091517481936670884893025,4179440331810156906986159477095,309521907741522755330183528,3763492480381354750475570647401,85080571636512317136627024050283909483,2466237714718169757560147808620,257530126738967899341623663,2535602259293131206185735328112,2468265072334999922,3855294611787321715,114097164660,2416686261009979831326678323575,295012731510465797989470584,20528215269236653302680787537269116,3603145811899355517,4107722697297138046,295005647204097169408266623,33207976830610420044162,2416685052970198506357725467011,30506011840789780536686226666983812,30506893365324092436534248543588746,567352831906190,39195906450,319167042423459685991584147,24795162540335207420308,29517817253581004345749,29517817271173190390166,30107896891158669955479,30108185121534821667224,30108185147923100733849,39846372423459494400411,3711313577287061917,3711348761659150751,3711348765417247137,336089347386791491111817634,336094069753274360757031331,336094070185633119124132260,26861305980577678692773,31584104822205959606694,31584104822205691007399,340930363831959589640278440,27451601799733551108521,32173968282603196322218,32174472690159777059243,353021097515452191935173036,26566410312165588341165,33649960036470056161710,33650104151658132017583,33650104160454225039792,43388579648772437709234,4143711926126645684,43978947525521274409398,3351060798986621368,4215751927441756602,4215778316257694140,120960507810237,129756600832446,402469848453567,411265941475776,398071264022977,402469310534082,411265403556291,27452034198080779260356,391704363136410020340699589,31289353326164871090630,33650536567599693697479,33650680691583862575560,48110946184425621393866,48110946202019418051020,3855534333513404878,4143764709665116624,4143782303461773778,48701314078768254816724,4215848693592887766,191337842971095,200133935993304,200134472864217,472847183614426,481643276636635,468448598135260,481643813507549,472846644646366,481642737668575,32174977212080062009824,226526510551521,508035851194850,516831944217059,516832481087972,4215875087778288102,2047375332365407694500056957029581749096936,4486062474086584809,30992789678531565876379095108882922,109264081387,38223563444901229498861,8600633093964356975628342196834799,3763488852275532137509664199152,2069153403604909313644324564816465576989169,295012731618618168333963762,2416739460830457272853517996532,2476177509891185314930331718139,2416732202847744546635873948157,27747505070471363116819277444059647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 34676388687327519053604023033366307566274907435668632084266588620846578332059986791906999370611903629571674429679272760200627293007787934479187987533478461782893577683549770330268381537571927137526230723375161790752702889020265901810157069082982640318865926176229509109049877900118006872794763629908830021445380992884364460832663591374150617766993976035155674638128522482286804060740651412005672572662190348202977402705197324566543244311369668048724817768477544021157442071970345529307859350646831648020099601682896042674316209678379817469599741634613601538468201946155426398830187157252544567739305308696748065487377164381115843150067779550663432662390098974514334950733553373250632532834002625130573874559350145757170358196039361914621575771940839080806261612626957251910001461928886257872355218708699251063756030855691042721097098748869025197823813749110891963840804745773724414116126625097885464122401555008333764225617432463691508175080136769172284540239818163954030692477363604357540581069721487918136515646237874281974226331817066895667146626852199126586222358292777197681624292602664603714996022969215647849240352545433043370886030616302367668926135761561331464441395168528759297906707485781022799230928498813405267111804136656176949799591631650913395237559088123486620483894773851104125325140494488142601965716851379394626876822387728804243123033196149831759329938216403704359987985092769798341086861764586768753281666545932434689617563476182964228036570542439664620566959371085657491529566358705160507550429503272713694912020908298944132688877733556896660772321878017974827750722123225563578312415443767358488990154027638467096244562562316622088868309930133954477331079491366591321217705716834196577060069958631697118334829382092033646859210941744768941595902722424125637695118394376062277826687743481592361860911787892531915899114897009705682674338398858120269658367743507556077263917524354222409427004524289504811499260604888917379323646840139253572391726039775425189077564011225947425289739850760917748976502803077931264977915996525021912735968223681157216857842502819359659250751497913770164072711655467909082687277468396969846563952712217148178216394871780406449040408146544285274837068615726047628488714548648402149486669318652743850334105924239290660907880994771867688015264597523226241501931895996442131325385769066579333671090060071354630350698701148514915417943125150700038911303311560413972337552172506021981530914242274475026679211346748055419464146773290356270521581197210346743645897813310136011053073762279478530708113354451599242494028798574401906463768507370710312314440672854620284216017574372389456367704684483816066165429501321746771435924219845742661309193600346597445662499429345857881824157894103731296637677626802300826835761316646127809368693362438653015723357106627484875672078184745730651987045136393400902103291612194023795951358195830937505584632140398406946951377732070316708165138554929287884343751998251193906985080722279685753454911372081600596884544188514573114711690082681259056396212685173642972417173459172543278742419261861419357573000474012043760366779086971555583678822225670273841748617470700974234304141940110958766695055208800703659437335318698227565445652812350387806365259025503063803318088406457422294230935294804544207603940095471255392845807925794617196263141565823020278096996670309833302821300435487248148225954565887490026344381716489863367416488120851343707797535313555202596262750110000945750056518365551162973646553916989582218830889463121339668840197355707194882514500349497186794935702421427043242390251146759937083727380397659892522831539357405519830895797968230664772375555956680392495943257089306583939353245226813496494102579909063581920726952018970543357007541534838836936943881968357695848366284451296762053054397706239675604701784636079646645010332788353465427386950717757458223966649062815772776182171742307086284994204197353279576097484171566212490829396407436428389710400548762714878577736681293749845673608060563116992890867956662525106361423850891620138417432801449641960914059787541675804698120299612747368858517730492418)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [19797870205724148533510801257304580,101211410949,104429883910,37635699906033354150408,92082573834,20203696715578226576055978371224077,1137511580746470614783996993217666788812770241674646033,2416692306082340262381890441746,4139811735620833014505708589587,3050424501049752422387882791444,301058541002038669656855064,3763492480381030438512956445210,459410703171527897864081948,3763492480381300654490598871581,10385851615283155049269660640612899,393640733708837,2416744296976998177242364416552,30506893365320402961618717065876009,547623098323498,4060598090105047969224826229291,3603196387286094381,3773395996563116707417011786286,275160580959274943604685319674409390640,251482546378110312668205617,113023685170,468448596136499,2416716486811801317281138250294,2416686261453242209024809800247,3496097431895766654292889309752,2846466286233031225,36750256177291491480122,9087618921352024811394728581337662,102823268928,696982703574227489305465317472948042207810,9679683183549491135212634941420743557280862795,3723878398533872666537954480716,2047343430893508856516154993875841633620557,4233764126655844942,4630230433353634383,297428516934245611226206800,295010370129103360006689362,3733781915305984529824146788947,309521907705489559727772245,110339330646,110874169943,20690533973234595540424794495193688,890609250472538,102284235355,114634297948,309522350427347328759075421,115168023134,101209379423,309517775202462680950510176,2535609512109710710468713058914,37783526058004213338724,114095854181,85080409416844732296273599627350250089,112486945386,3733781919438559667069225144940,3486308759976618446889656783469,2069153403604909313643881680776333404279406,277818063226805817298431785350772953714,3773381491076774974126438879859,101211869812,3535711512562530955135843832437,261155133526665655663465078,95841587832,2535592583753909079911220318841,237277583079404843588110059891242177151,113021457024,102284038785,696981373615926288814909220071280999535239,3783299521305122741461758972552,111949288073,5709671412661668187722193006384028221581693578,275167477691614204853775309866681635474,70525884537775496818356689277560648221316087452312,167502200840368185860295686196086313627,233964330687431858985564340726730330783,2466273990020326953752115188385,298635670749404501880967842,20771653708129330552812377542398627,10200936920124739174377453475349781798382444208478866936491,268413411711560619584590510,302259202013680962824377007,147559967137095173201442305608042386097,2139403405146746744934171710131,301051014243997462827766452,253898207106931418862277404904256017081,15745023091536722770809840344929953112690135748,28640030164507824100883262135341773,36750112053307322602191,295011697808224134318658256,8656304126262166553449275062318221505101878979251977065201,3477194559135060725,308312834257920928134238967,3763492480381408787072151327481,301051014243997454774670074,110876398331,82955899653,2822643533821134352216683582214,631625222361371146222838969051248666743559,5296855387919025501997134208341071207331545070039453799183,92084540177,17607122328532344433207382251279135,1911591006289756746950906417952,113022505770,91545834283,1911605513251928095719755813694,16565916863066445519461843978331329710853423804935784549220131364980036444,110338544479,3377211657200935615718815568737,12203567418922194517258409012423559501601716216629746995813459460696450205614189450090,3909566521305731947,4159589762029295949455062078316,4149686241715012907255869084525,79295429557859628966097119335723319337217660687219,3441099793833661301,1725541911444550710405301607620929259148757811998298004634423238235091,330778357667190168941648099915042920894860353881299884929532171238,330773735635861549637550848726375050151296653999550270113315165161,3909566521306518506,40378830504847050145719381732327195234778798441719919869826040,13738353512688271525866665707454544426954265598,28558593477064052495013889235129343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 189635982145104285189550109566679786497558995433449458381352115545191870492444418510549212142994116025623144183351298192584211819326242899162110513304045428677486148453479205958526685529066475884879619975672427604952544164244256281474936498334157286323885161055149626629504981103064886381377464591036184351214204492373128764403576579745015398808071681610928067183014141955908195508611764747479600938237746429641325739651791508486297410091908820510289213746925338470250520235769011058529571741065579572845231739658707408038088895504558570078259074602212354521339217496941477650188595862216511963280193681700929517582727594547427107927336564747563397093059867609376567054331535153302895541868441451229977284521373283557932789575570397807433204161056697680428236800419707799235863088150886506629678655926808453199068297522614053957664912538918848698749511181864054546980170219998894172027908341421589907726475141511625285089571927411477773638820583252961580185812379199378541164393717061517438323942073885333618903964412595965748247902010436292380779347515834834930484425569600982703954251175104098127546068566950590138679725385752187926566810687235838678478696943920581189361181679953764937629968992434277757618008295542938708130709908322687847271995436751545925163114553624034214538105642232522806745968218907228554617497855900604797780416806535715615981380723000724999891867802343426301636284776875146260674951925361867197429238289755151595605297819342508151213910111713412142654899888106862932058121931822783168053456078641274053896782065661206752433938447751550372061587486140960485399461108740763514059423353246768782740664926404604441778592202089132318009275876322482305380910529531374197776641575937278749458026543983324332101938837181084115576512550506808449018156721869643770372728112117895389875895121242090985016004254705308245228175436715782786877217713972555917948485053461914584943092997338543526583180690873589006105317120954862955035028542381963840835423401086447938070961146568159849304412328954202153406469506529183041313485488233815022278289301880295345681495084059299640504721774467853783888340507619025628941566694212523037512165460895350428025062901591946135296964316095348118281120292794686894276242864043903247814555255519468673981607116653276377820771749164009238262208660999188809887001105732404430135909747368965267819549539668628719764909210109838768275608825668814723339593446056335711459126681257732701134454260774233103283188011091514050457502189609696573770646367204982467605289360674375458753231877231890126729269569533390727932974411899228976040910644397811116845383253251015260568208605404107636819720356606595048502031356469760285023009307015852226718307740757192617133878725240481459002384964738209269734050270585879353830328917127420097457145993134310322394643118976344554399814559835258100307313533850752739470934952324332667698620159412717372202975257177119178309696222674364013049167861752160898083485449439055908532466926177362663099173473384696756702662937470890810701612980623672022432380536986621716404273492245908310359460694899656969080836177309852563646130448624302665432520468279626893450151818879880774689447438162219287191446)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [94768894992,309522350517476503427224605,3477185772704633886,3333000191993844767,4558164037853516835,115169989688,91546620985,631622565933907760608991022519300987163707,111948764229,101211345990,3333061788536149063,309521021829358088429114440,210637440361883631641272168899039216165062224063608256966634411133,2900667845796959358,3377255183991758981856180049023,261157642067684695001961612,111946929293,2149306924869202491183758709915,3060299007143878265344639767708,301056917958749768822232221,20528264756611389824956225522439330,2812787166335804414872466625730,279293744178296237845058756,2505885650621626557101383455954,23855145166767780845938246640012190395167663363590178364745239165906851035,111947715805,680641835962463888170527536750125757371615,543216461878496,268413411801764561581708513,268413411711560621195203810,305890702523649436389348579,413470488450011326327756006,149212271293341977568314059506178918932630845332743598894998529705230390311233559311291631,109623774223334560447381530038862949163115940812020,3783299521305050677269577536757,538817878430966,2139417920077911419181570364665,2139414284149948771611616122106,680629206267975747251247172039073990055179,4732906017482072390696523472151823052783736743855905183006,2912019825740554068706831653769828015890016069532215953535901232403749,855655083749088011888642743897898973409294376262253684361465891589738237911395021880992077138,538809288496467,680641836124752875560683749268301346641236,1377628528437742168822289988157660675052890,114634429787,102283253084,2822658050524519784743469716829,3367343204000553657863777162591,101210297696,2139419128709628192471013135715,3733769825604958437173826884964,3367337156567550485514051786086,642530211840993306454961979872010243282281,143573906237714960561152654918059431275,78930054121324919837621354413115837227751898223982,246851396176350081571248462365157634245471359265602308051652744682,7209811901316274225644139839221354211084495541537367301984630876479593418501297141695555232470508,3450093883005894262743050202428730778882695499115866019324402098303804274861187666388589367431253169327692236507912214015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 55370431639620745048966818770893153821159777563903841000120383631743575142633821920010778064399728109119891058326525079277283305090845146837467317172327444868005100657818112398711954053192776110939543657637621872621251757520341746574634711633543076885387065721349818366969133890265693703894366983135836716313554273588951393333697015702245183172328255000025889380119230889089977054360127409258334099555094461217732285193509187936521929576610300614917737417699298235468843372875533685189417602023155518177355858336795363637005515859767740795932088167902701859353162778774725813131286942187923290823537518561034752568208267177563009190393124687762611721461343674426319810117642408594620070864499546956891947205890036262482965035431597167554344335942225123379354617093827432523449067059545461184471210395497123539998905616126358329393678914690101064349718675233624696180118970653320901816061826570063807101885139682320345638077299686354669790697294447954599558647703977566591550508135653058783764203473347883326756023559689598176747422502795281222945918947065625150406403328225561136482812188256424978755476342699338555464849520442629869512695585243602777080938156522615271421154305606906835694741090195785502415389588902899490474955044056537204282051486582320858234590541963072051052491472050223122168760551789270645090370884667870843988266501551522800841366516870639152508257698602708251385368413011343544920541262605592462407402693486343667870012072233260041015161562939332124319189778017419098853220797089407901053520080764002180642765986767038896406634774035432745776356334568365339467536469455228730236932045659865629224946282156165017976826174228117644806444886067063317264581942692171252869798903278698518195964393699537756886595256631977286186337682246099300205224485656262974159676054395396793599711684312233140442638679369073116960333992254632068613471236049370298939901031051475794116835091113559287802710797244881634873430897000727135173999246721267334618444923209862209431939370720914519429245176775478934147114808479894761034669111688454239111480046879635146205568337739659332138720520928147789803008397221579230725317461855610083098000223030320764596880670979964708785363346483330117247026470332918352163088850720253125370879351690565641946349992433633089698866754270901048866527092865192968493172920483416184527252418324411768012786638298411077326388797764672613872497780911890019990397655720804158225096107766918075387344650072799291244617744156231501479575722492198103573574605811797588126962740621892357430212707928903158166037475961761770858861753044031508731954750867975398035404634232648148355344373374173585304221692349300490511228162144430354799530322701332899374252217790478800172858591494864287323839720004742348548958227609293574082535021206117670409936567714729485021470187101268712630951310820108746681565002672449171320040522370318882559220832285813609645197057980493020502022766479794019209754938463031618188051088020477)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [210637440361883631641361404552257718499196888618019732665701406301,152878096391655033524834200723002758753,4053699299420673634,2079929089491877701312470161018,13738402495404286789200062148796603257789748859,278081423725371495029708414,353815622484071142413656106015848412700642981010214664490413594262,393664624465559,528174731168527041710248818772874065483424,103776251332241759998686127121452082000767243130534,372358007887384040822150824,508966625503837137563948714,5296942208058281919599348197485288689828912557129212499628,411048357058066173695497902,2047372673909416101696358834950747172673201,370277297314254869353901166445502004183131651029556026616159278784,3477168178373072577,3477168178370844354,4630195248981481157,188757839645142328804581019277699978950,2525703573944166763373861181168,308313424607778891958720242,94767060723,696962762638974782824964164994150900831989,251792330595488111559733094506979610350988386941527452081941944156,27585225974511820179247453560248158,1050914915055570513117286236304709528459119,9714478433881282717085321914289469781326130779882552998388154127474322125619804280732,75531605710711742159307329271262978233299855807767818106836900,115170383781,44214617548532536998367958494418294905372731021232,5321207685986333935984675125669310731321398634602861729735,195422674570632961613409718111743873880056840531283678366714158657524225152988,152011424689106418215751279767987551702697617168351,84567300064,3060335275214119078536250464225,357113260831228157759789174327992357110509091108595380463111378926,317620147119241550878924366070001263941220802457987835600918943742,4288335526114921448251972786175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23065040045989069509586927272089592014429348646896169068872842473735440867858598982627916597300836991986803776768109265772660684357992880527269824691747770328013018161833027887500473522224255970982309294310610395784557034454297771319794188675544638252604851031801981582877073259604229433208777596495799862184030102479318420591254073662657627421230280823251838221582427351090956529118216784453933323661282011262312643386142079475052734416382168134796504666235440174911415604804704806701075091075809441123936020491891241761386723066418767518909424598297830374457586157124445780889137027744261813787743286264062785442703677635518360217682568687497581755219380571531946863836562841166264286674093487919862517292519687654606667900559860313258386951913057326154807010696945075822044069787700314111997244252479660641642239750463027717567784544458649624359717842088326838162449991188867311879541166715291015567675897590309441872244943253386427243709592657150782400813494031590379324917854814976717940944218598456523087523130557160379222086997578192469392887991481138450557274330434893985518435473144403322243848248306701106652679904171049170382421277828313032449442579754701462450027220401649586653951341105894711513007893103517295528411774885634184631133473006117125867948512553570124117940780939921371426211389160555523028200992751041616863635808892411856559671680746183996458950759788556057255371692213954539917383839026224945481857300672791832457322099842252729430806306006569048612741302474776589945315183891697565717787305788531646861179513599695645806513042209229588516363263050971066964139147960071709334048240736502748723675815782343953534203552708478369332893228400597146909157380910407525679217850307149730390098052033142485021154965949147274208368000511858050328042101001364672349886380352084177197576379163788056789534084932068109430248856063665202026946058097780561619677185258286330553466455557343663785224578010548908805336402820877944381756390146346909713003143810886590764096089124962650004144132296003293462284059809534447614642713099269491080875892972572170177590494277558074667570278165949027157636431821752491586174459579071702991579161200062169508396428214043574194692488513728171473149209615456551254970136751096208052748730208257840666278445582792597535229069676768063390182586925775228441768062737428596866236777400518043010002204206540115834206492970808180993431318266443269543959414330913160820164550514759786458278095669269406853077425155288511298780569952292179988988509659619246716089667526964573382901600955226558943220938256213837614096360466127478084210827806129880865422119477454963033965839138577629840260190002407621746304810620703797629726490161952600062982240336310105920729059608654029589567533931559235742255443162737677443285833017947352727780883717844350661858595598626965779004119714773255179189961983409068330445663380877010146635571962144930108209107601)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4053699299419363343,77050320913,305885389230775280165591059,3733781915305984538622387296276,18554916981897254793004451798469615983517800469,309521760131528172884662294,3377255183991795019451439519767,85078462236196931347891602451451222043,251787909848313699697713380805853760284636321437094313059340687450,2386991418316611182935186610294,4159745713460026236618599176311,3060260317385525874907511396515,128624811605354984672544481781511967047814637557926,11106990824445363494671626174796391288413034673,3367337155239348846021986359474,33588541916203553834712629387073718,9655298583894582734454872869574841,547622561388730,696978713618243768242084889407971471792338,305894982708713084797327571,85078462236202976420017857306657691860,355472175991082728997459297502581583210248300897757478226894657757,107434872860857602701666335075292145766319080974893234778840433753851246560225887846275333,54445262705409086456897891531204324361722015389970,4053730104537192723,229723652836768019916855574,82219102192493999659364072259911539739536486701348,18554916967939630531829125529330108263934957864,9635081746327066922024047902713458559727835438,143574068526733786921160132937176062263,16309028360062847708611617916983618,61151628056168053934245693527026964907,368636413390518585524351599317748225223959115518436960190152710581,64474454488311732681366376610561137078,880106478476145481332713184584439647683958441866949004569138789267895033065122578687240575487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 13708052844883494810036520781478129333951046136345344671378504456852659021780801222112970904132910726144912571349630624857191734100618849576799799234373281024764850723970358699461243329454352768828770990214345227918431521699886745331002415898663470098599926920843323457786302182216826601146355695507377286452623919827749993245773746732846768126337863838546786568827576509133337891564949180601396115499014102838768497134894947700829006704254017385803033934072335881586655158189713507027797762446070457788887929231703404716603230931917261489195921163779198504497132302603662033880627545739579784466389208232575690704421766813326320261934498368312031907443608716269449520662560697894872810997559384238717722736380782617801965038698738512366024176737268670148154055105534401929803783007078160388683350988560882710430253726678893772095550421413359907726394117143737125964828849874594614234284234079429489836055575567220071828397767620379829297124552941539337909978300766443254167254413031900094382885667125554550798327286682449409170997666539187789308595983991635920957337758586794195199353581621154583985859233151053044262845450512209216934940713572900082850616997623621082234960089307824667227962415027337944322928952432227105229164967415070205324319100505713082435243185701697666686343931768288563953663524336621009025029558470025359406234061481230181080293835121332534657211960415145080086231861343656902932696838866439881219912640715742132904798737564867429379560948373375964309078571489980739178792548257453851244073979774126829595376544594873932741975791613119628631693716381588697721804025997501173903711830146735774873414427883438373813893961097687960584873433843106571798261259689932740932426549876129918036885227614623088961987701029657032508949837644036762696774803295327129178228366974490089062776765242205755655514411113685905058190813022973797661665455252842259220242277690124391484257008445437609712079277231668214566978875688261552102796728810595314817068895250927959655910489778147146454335526328963795618495212607818640491853677788620756455853382180703830030728755758133291056800349537135026966131414378630811888968744939704363863180668575103270997990599242406538619194684724086343695528442972764629689503562936419988016240406947558359044688679351369429795466259473881505102631488478300024515566655369987833127390292685663676200516757032530557753130621397737124290183021507860622078543300988990748734269824247919516707853270332931852471694401432103083646613558541530917931923726866958259896069494737534191498890901724560998533680558670553042124974589929236321503074294326579455047499826302690782239922069447676260267968506134653605891214699691471872984212602826824433411462036856037117235740393543075426724783044369844486319401609983299574489758438045288799874608161545101776517316477073824762072608365102937039600015450263722407694098005821389017405)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2525703575124884535462131931658,261159709220025824889739787,295009779743183624014010892,102285089293,3377255188124370147898277370382,85080734143383198393100473984323557906,309521021829358072054553109,4659349222482405841878995555032263821485009273547380890141,116241766942,3377206820907361338047855204896,21315086806888127017609948770119680407275337612100526949885332793785195043,253898207106860092090805680271099796012,4269795122701572654,308309292032646041167403661,393664624663182,2079920626715974224237244029585,305885979526585640750291602,20771713123204816301605542233119380,1393962083753946938481796895512651570551445,880106478475900927534955707965525899597830788113281108472271064924420142728518674837362056013,696978714916476474264982386933970236349294,4110115690790947402684741458800,23855333815626303319502524535399727832150157370534392886376975824847018986,268405146561409287078222827,696978715159736629234064565714914112052205,3923649585353097464386956148037740841147190647858213034999,57735024193518215498373558942581649210503462263807]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10655380019370681691557971679196654960539763904572546451393606172667511620125382904948711437013001705599738656720890998410047578289918204331468567703403996241930389957452005453156705716899503755635467401887622790860761410883169200769401452002853082842080980255950646277306895733686008886347381089719766271087905971263422958149763378395196911606819423252390498111730298333292814465993055438251898308351348644403476981154087678800859699893102270433810675290274237841022420468634764072745764646003134290274867194363304335630843113055566371212319025516336065970205637862440062202886808427130503725145372430307395699203535787482710489327731033439131322897045339231104535692822041510602466476906754894748884986215998995286864856320608489025729659105143202884925151578651063692320104471331085488931473689656322727109174617016493487777409396260454543408787324881722402530921535722060058192077342049534137651804937735427598337095904562450321069535170770787152753026214497402665771827034766707100131092873461249723395112944623250652074838242179795430491131842654238312380483644491192791596768326329411574526188790635413983000396982094015183055030421900591909730570279085006540453787656550844277288283455308426906457587416687752677082640729237227605576306567391988322576585649447848395371168936778726331256465809717906044210143809237173070257612640202019891625544674530694526391773145486689595518725090118752721232794572268598485834517860011821259161794276016769237304100270216690084303958955028748487490439513415266133872322228494639904215442066567842683597696477314760716896129856469642467850002948386735503748363786311471540523325237655998407926854647061965406910547892156051540246801533477809024150862342597819419922882512626566539837073184004975393910528936405001568939048998957620156771835645934452951786928210627141057123740421226633985190371763963740408429105248652675300980636390110871674654875989378627699302749182359209599607466294248100547263262869943011241317603955071239333900403604248494589084406032104969357824852534021809955689128242820374402217525921360455641260572992650315278743562336280372499362721180052839685312644729136019349533609324076035422861342874905334444574061706520062240341831451732997974247478864126574916632658922687795959949986023963931023624044984056742397642283885329142976827985571463797529512855743606200351452470937118698338310909223502244157650767645628659636425150301764152702671171129019356634996449613555733501008699441463482597883929592483978142133779670558921609747890247660845091071252424019238079379632783188081955408961181168058733797065708741206156823138567302364510249327270453424457256296383844059627530891218555147498422043137209115371916514904713608601258731162750689106280733619169495090428505097777204340328283665115203372451081179322717796417134155069686798888669633351929080618639338223202753847184)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080409288095339661941498308821916688,2898441118114870128008275370327868479124762713536951735292107396652069,249915715753162150311537458599251680295,5517624555811862370764076325980261898219812436501646842961,15255065550300759433314986623613685945437199447,111409929306,3387273555357886358417650162779,83083808856980755362601536536185281628,309522350427347328490183773,1225160094902656701037130306925262658477155,305885979526554850129714276,2535602258555117275268959968358,10385792148216774822712206363860092,2535602259293131199588933606525,1667601506366074035834827643604038895983956476826273225160392318463946609211612324,3033346178407759540211338360567991759114657874970729248146227928014008,696978713618263565611306898575336460131518,309522350427347330101255359,3050424504443899282153278151872,319359818429528965792775937607978762284471642533032470852407523811442735586533,116242685159,2822658046391908618701372398826,113020542190,111413519460538777451204129860575410462141979545397992105431343904690321046610167023934775,23854538497199622375628581858454660753045285074773927939488783268344667553,9679683232072155028434579466032685535258090918,15057344106468117039024699303175851565095189427095218865820358280707128865588626464222,233350430457794278639738337,13600290559727529155539151205007676346666389021799024214385511626461735694790698606062,301058836167914263832042991,229719520333741153487625712,27747495166951048833777065364594161,1225159429233894267728608712877960985714173,61149356139072222536005628371969383934,33650680676175667404287]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 446910752231893100905389850812479414169654060810274266264105433582373170808819413671717148946279924588057140368148657135444060920219602735794915172744969053171638037602016476538151570448964902299281094165264423837051563113058439912010831946033595631637725724154176195878570734631130075365047726710435009473284932799220171235673958049950010113640625872673104953069790295112379894131997668456448789974846105443064261828293048642164258857684898288303679165504361561138981759825119276186342492866132536331892905653294289497408653828398223231086998234131519938778954532646232207263688653492190783150766711267814730954442541084600739692061930900472030072931769221966410468102841468395739741593609734671041817304255235232876799255115033603914460029195954880649998642869372496720174942837681898041000029056440441925502546194209963307454188694870776800535585801735608977295432110068169046893527214733225316033910757659111460591949620961084617802198135792504240731915756279390435691989531504449791417004994798849739545928242953672640436340055434916317797220036509217468038331141203147994218401580013345706474278448071421315118227244727451186808264675396645344283060222651233667250231925040912236021890041468645100743184113995370914171794532592209636588754041547039763340452146405282479613183433478509720756711214904655731687831765984637910782562377162099774608530053133645396072304800152899836354141450952174020733163579089943789915148536851849158921514897625727044638793811500047220510904507745172933421415300123819903292298534198764990565119398334905576722957927096210641595828221906983554823046388837893049350145659988117694276714770548659600208617918110713467373406462560577786234124944211531667906618839473037158282439160345091914578561806880598018056895556437739090335829250349118332018933123720184056027034072732832771591611441619029160238425267547714360923625374712077597446454568007190675358426709749852006885875949541766038186562159975716423373584534120731408078774237368212666135127979281487945425508885877404154875464561521309855349748019772969137499732083686766496703564432888326439457856903304671882522584125339155770589360109408458426058201955200861018871204341016591240374889753850674384698754829484490291726801009976083304340358434048436186311985339755703717306025523251224741900742664099989593409587747033866918815378862837717572796064568263230970822184965114383329914538736825628016777742750214074361134825182343127551692234362094294584921780160740317948393045742241923610311570927304864967546515664196067245527120562744472021666055583644859048317922629515101736174396209448843325353531687732833531423542460400258764537241903374626421311023304416868527807262469497619357154118903566246759102151253821652675064514552770314324220516135140175927077104083578847845610082783986842894009740428717482068479906599049342332795622946715362276673723623762959535398949675586947632)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [165506411576917374084186690055894605314,2505891698054791874441326796291,115168157188,2466273990020489103136084237830,233348954123678873798123089,11107099720120176975757126215014334220005678682,225278967157582922910719444746658259963732522090967121198201952429444914617949,38771917037389588617687497703309576990366422289766613650906719,68086389889146050973925672073622619348344031759170522635392298716532162297438598364162077196944809573,90989360907224489785402387625394350658097997454960,3733733552221550857218802982546,696978715159736631650144885105955707690643,107932135477800072473800415727933698261266715767188512674568119834970442356043358585364154,49820596957657412420562276757851135390795365615992297780551453,696978713618332922894503631139159767916328,93547211785441432194737451414709401635160091402037,295010370147111160102133558,114094939959,25712578169175248003095874579133022277733995156593967003508623,658849143133859179823835915022408790712211,1838055605011838583269745477201960829402848514367734011746616376480574357889228737,28558900526089675608296515823443906,745374612657505231271565464990645442162625921432297419,1125508632103991030462686182256869025419969172814438352,23855306954413928351043317052410885122357795027541898812193434825491095516,7476834729715045251831258294878776915810667138528767155656166109901947769483456511597776447348715,13660991548297369212097808856851704997854095049628575246298014099461324910923100856319]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 489176376261332214923495534586394738589991337843840432982419736377761294308391166482857330417843029809412332686043305936766596649600419079931897574092498115576562933202433357556096750522119092431325522568301868797579778864043214642434783414823492865194205505379419738194301027132271043121401154322551775688397394467132681725515188350422534780161364231834656580293965447821563084162051561696976909247974560546160940533994092213359413260082297156232276427760229848264010412639656078693969578863057788410809136955409194746146522109289353887611850540104295987096468920341251850807984436382718145446565494249914576197062331548707841752020054401058091032978216863862432162218008665084658412688263158065161397627631389862771030834649706689991885779999272366308129680983778840780205567479132591038592186637529971053928614718244264324759860798416691845293045598160755913642854119219104063321273432679414430027736911291193244263235642526161267308500573052967070960492580577453394767947375764837512796814906752072066818367966262179479888609584210069943176439536796344937924136911211449287577939067293697009425632349216682320698721939901623317795292589982505307676759464943541263819792143114382782367428083748236646615952711345178397887278430826331599339752888131993267621453604923154014277909329113197935483633389003592823941291806127429144912992943376333393513643813937995517927159568703355295504714859364900376089215626045509141437876346258699846996410877177964326451739849957683743545220301278054037532228931679861847794557825048359388202008246977501294236965178861426959042117294260448447174557629990367033435598088499905119906604527515473299718833683908662171325310395284096166570150055041959466687996058179714491216328308280291729638006755012011619844656367183005034009404491828001209837469269244546958440630772856434677795154856899174819153293266673540940371573962534096599014908550272135759921933499093780459339758817587407040048879944540806223463309168308143548055829457952719526314306292218206006759589826351584235588446881369603196582095768876368069043746911861758256106018524064757718083961305018326363359352878074638428457532802631410890144158952881125898325593534577852366219987615060953400311617438355525092584374697879098570913205306760274717462284416923394267624927122942453392423478624656473772942060154683506053598155277587247356780275744032741264907989034619041013657391599477060089451756638037504013264328666498915007350978019425216401317483338632751311033862425303916797654751963639416054366474703932414662932136522843184076123904882897505615158626230457847982451476808224082395411100861442515328566710956528674701602332503302617051594238290484630614621958687116498672903764787201454192446859702219671838766118895072507771345915592991912318388557430296791331290120094213189364224297044917351216080003925765090244492224439308806925165546859083728596)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37783417958417406107654,696978715159825771800767841024046118477834,28928023539114116860146320576518262419408166338664312072216654,20771544739177414800245473228103761,2505862676308218940559023153235,1667601507912658410392506135091160471550887673835170363836807268655595982363959414,85080409278191819347658456109628924023,203564637007636636723691399894115628715120651085063455389929274322484290265216,2466248598445738116050577989762,4630248034129551491,2466248599036051936410014195844,3855518929074495623,101209514120,3477185772706865289,7209811901316820571605592353542264435656244996610345601632751697961881388105368841692992781033612,355471171237858515459169798561938235718735401415243279052965191828,646592080581637439808864013273992372793131183112855710,646577465386847278825737279437247130470278013257392288,4125695326173929633,3367302095947641991225313730722,2466248598445702087253022089380,4100212171067032228439365918885,18256308055159443653868521228509360,137390788996295719897672137028689649058737673773240,9220262496994075751611788235239567800139891714335654551743,3723878398533872664338930376896,3723982367187467326339911819457,22717170371062338806881139238248642,4017683700299800830,2139420337929748923379275768065,3260977809439727876,78433863750121253229365445259921334533,455778612383807453159629062,23855145099294862578356320485424113788594645880615030831795273744307757363,309521760131561166825890144,1911591006289756746950906519905,2505891698054629703074910249318,115708174695,2822658050524411645567264465256,261158970269176840963727721,170161387157154585189711884206973067717,2060181287704392399250813886922,6106135773694237462091274663867630697661459839159758365165,1600891688610597641368830065059668940974989069428090036910608949636630353881113070,148890898112412746120347749568796566005,306633840390654708163069374022288281991324759216031936488671814239393400733507103222950111286604722550116118434292223]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1344154215570541728705850682858477864340705988461087298187087437358325061910458785436959715838121578738622604814704494631251947572987421462306828324335182372840795605981365164766650967948539422264608951235773822915697038772490213963702667779439875751896730129236213630782713038576760925564046494549784561783706745091841131861455896912101673029530219661440087955471985609651645231103295116046681181930535387266972500395985774084776952682830491797966028333139799863311975279695879730231581933253060327743144236634953185933824050516375396105229948707554085872423606786627705395529924679652319945100148481614372596988134513257913565276030853946646123134708058633826025641772481865798745630309060734576876454291285089463673582230504060967082496507236658242391630954469585457394612560811879750967310144405947488749625915361312033160252994254496011346535999016755074469797595825629507651975225042921075627028512644446797109428913064054464214823689901082472503583847452658993899017491040489328007222993795058210387782802457421399752885495598684884555138731516859939553546613543257330952223773157019657086511388609707810819427674512892165535884470326795739564521551092232301313095959358995114516900569745056215894318531404630196623242570310836205033714180600090662740787683437957697128981554456730745834824971933033535468537464560450730113464699352129996318282027393143114436097234279295521068533727930029468366946300909147306736578373400257348119469080944270904132153918565146502077184713279109292663931211740531117318952470487384919855052604306084877689165809825930982499682292890638685751472528301008532514531085179386288530824210937922208058701555449090772113310660427485795441385597172238684199616165204292810052590031979910041103352682877782329171037565230308483648163205140979644165486447403586535842592651674385467898530855343546370985146136404598769219293939663654233321227975008732671032070179795558392407338496423486395831011194926561947776103601668756834322772689330031230518414286867627427074606959637628140470303418990418539183876463166969054914440420712005410153256277847320586797127581492451985262459643597837832169761433568608904646784870210489097582695562588291101186413875013389364518050313761143007346475274976117383802167222893045836310241639047627412305453263851294074934612398304529743019933132581213917943811334477537455419020105651980143536794200996953470909220815874239185803810094647662357052141680388796898311629873575631776022934979739358300688059234546880984757773310483291394312106616916564997065066918740312687153174574475304933859799521737646841922587743304903172873210119495400851844389484513782455767879527636079626677706681072633840621019863188294804726877510712599732902374217264212630910090221182342597069195755717406496834980095696298151101807206514127908314315973700217172604596943602578581178819176194541353088803110422140081289615895409796182817457222634486682069748445523617785182463134814828)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [195421348653423514241894977397229265044682251401344345424001963882618194010705,558584391508603,3763492480381354750471275684476,2535573240645719407059767665277,305894982168248144163709567,18012919148380612995316553119015604,3033349472230217272505867149249751787168182259139217392208630594020100,15165862569506312342908983744811828898358240008,2466248598445701970702373593865,1667601506366060562443512052345710562847214048370024255750665889723533482275415016,13660991551915871528971455306931413640750927523947164712773914108910820820611370722303]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2224268654400076044029889898475191036263264548189544876695344938462042535715804752986058335901210035479225219844092385017520606593584206783403990092752543450338644901657805163621415326274763476213139372360438496538576594576437470244818589156442673817838103428023476504009617230532966201030602824224325962476020563497850132458447164074545493558643822216935475121062599563330745045878340847519792528981641825857981469406253400869067228410957929432367330353718265866893255648193041616909431595616259996055185767814281265889615133405460417523650289414415152018041420023187753707248406197242637699088057685708182256184374225864851989436255791982075950194714417896655091210209668733716587433207872449430840360927536798946122493362662263400671592751550548502727544934570856917230248431868814386984978905470585687901548226913394219976150287454616216310807842723847315097051207772723568803057558763351811000059112862043208524665664729858054218670531725909429595657574317945770852058927476953432049922624356613197930269296336308944935179286896623046475554419543014877407937807333336337759049695668445590382791698802402145787384592815519862156961815870499286481620572779734591814449403197916751232614532795030052281366372392339106995932103990555390912385452602002180373363640992056494880280862832771930655959752222682177055364623329419629565184081022077977683159508668823596898909410860019287625449910142081433765527363155351469673393549688251253693209813966136983982322064654042238430476668139133041408253817957357775080572208238955746146039115729866526189569432560219618742250148088184661407960772232532430483028383367382813084895953650655491046888265282336046714344727912765192858895434025483538272235510360732032860109007777232539127988984191097043936394614462390708743849763379724418775722644877908726135494492390597293277084956595204384144968214805749501001237355478543152684888281172363173214873922057736236086525693954698861200634391670591667540328247020451979872337542619710843413572758751105135777895862072195816888374839781940956034495327140276923643797873310523475637158798120357503393577519088995954260357801043544147321980731172612658653822041607273027855649137497628487692808253637778772646560594871782579252173216991075821084748872949514812606586009933051061043114634868944390307219110445743273756327508305227589620266936041909941254356429929003293056319323826611335519399259413668297946391365674880751396137096033121099071733915828619437740477784053847174279485261112377002504773618001602330963869564246461650283698359801148501483233582005948901924420246785134228100831706280398348031446719456198082916476147282397976314742950910104224835824002543720763546331728629303910976696551281230625596029542987208660249977107502156185963343317853720531256549522140894290811081262356511692938730233675517)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1053661210185349227376613272828686402585531808733832280,76513322095,538817876075644,25070296340731645169339422460748931,43390465937445029340023979407588725842107993282709447589930456,3343364163075060713729168801956175115213996484288566546987938335598073,140906037999719302843583228146010695167]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 83355716916520394858689609763354433234833545377089742362691459844351530193702608310777961483438932319501069245760118207074061734553724544863733441493938399936084522989859414137613550979546229382212758956264350310138575523090808788769988132212351170466537568849321735026447671529765542985608047318360990356886800529027651546721845054300626111179715044346320020688639639234130150749650132539499563511841414855914021263842849856097895405656250065993466201658014876610559776117081936039640019863527151466849733765140771536356328712301821016684470473021115771861740727809513116216029103695241347308649339602499692961471302505624813447312848138844506941716895492867183391403032548482513323659804511226136561911579735545108346962573526283100631371484820060223858094992735598002823817949190881852994725179271655527632939370566169788496577899964198189343685633779310189894084998058173580989448468708017807909367727083214367066262438278968391421672363156300445094928220607925317105441128452656891543691693885390766085724977496168371002447148809488981459994421826932846481133684191064421058033970160125123041155328975060481427415890537438623911169299448162281402650675321696505867839718155840678913546361837406506748073207653609359501936746983209764511136044702429579175639004609175001120498836377846129519540502038193865723273859342420694316641646828116680932306029149232399320120393807860911681146286396243651798332037925443529160518288777653604980623540674524967247202139268305513565658135281570356785988112614391403115446870056037420265850028225555390453756041530495174604015513718650721514851778213140811176172373075291003032086244431597435432555012524549349623688930438092568543418882094848872075516417868138844808123308462198617330619344359704000081506796555690129446628437475903523881616812887291171408151896971047167602334172740419623377834220598205787505529241296560394333401255949479342914148628579768269059668666409166879690803280331666912461954662621455530121939756162071438310852368118480652558638271627137631766924649910251719489957082590134209883585413585995883423946649833179760748779531089848457198677978345874641188436699534689328703582339358382376751736023769908222848426340179005686378370671778060837320851825129420637780905070909982573510115894750732644222874865435279682751963746004208455299083324787404876284734037320302391953604750933609825518818981988099409250219269555338310505487077629120555616564586450210458512372216567629409381241458610684762492084246432295511658963920557642402436247156039057240889856966503291228373804930832986393156565092048819924396683994778918163979748941189654250713655126800457400655682603078348128778285827044227231184239111407042988919570753196739472411829576494479800798427679457140784232000877027035642704593775800901134585359698510016507044622208982160831047798525)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [118977832947393811047577988222505592333,696978712888096815043700384670390925534734,85080409377229438570808282338099340823,3387150241382492785279350122008,4486062470865823257,551988664083995,305886717450398385488668322,170161874024146978508079233787874289336,3138742452291900391002914377335574008512450574041036793603,34399838300349620723728113476445959,4630248025539618647,3367340786149004507199608334168,2047364698541441415170712255066095569479513,205376111140952779020607747143664019295,195416048071782673653540086238564796271008579580283976546314380965383011215243,35274390528624593086348,85080409565408419409273415886410098574,3723878398533872664343494797199,137391190420599654524171460926016194129685206804372,3723869935315049426208776005526,1725548493864563558127801251841200189181772725600691956056886771623835,3773395996563116707419159275439,696981374102783342633197795423546388785072,276875892503038181134444465,31878640050896728401849,16815404409903687393688016553646282997443995584,5296882326682580183650730177479730352107453506402011195391]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 154684024719468575818203930488190582603584645977180922760471683603895519834695829610376421665156189605789465333473731568881038538745495359851902597648674402294389104612022824491495055803501274250339063179836748901108713997283204639719386835118676104280386380376782727492484252856235419998063139582035284882967993566168156144050032171107475730148295667976101315751214562386593680834213203575316419470058582424748591913416321481048112343154409372252592904418974708355638679251847919476425662908166041816725996658911453261597161268799221133258327580349597954967227177684815018084675532967394418873700618793438541110169839861602136308490513742443110567960058001135951089262412795854795861156171017911527615114348167068178859313018148349124860056343615240284236958348321674761085577974118689977638745779063106913266013432625057799009145549021292484786968501198449166588580994648393948057665765623127117853118445684190098565516865234070951374754455511655883129355202618043193366928532174744974952775420083186828399752792725092092779413981714805085283962663101157767956662032550459830093147662178470261822511734529451997064647384585968850860863524407440713330741614202732149631536015803130773300054419184173179495884712884265114893122124364738494878202992387591760707856996630893148570374550139360022013918551264544881718799174799694637487388161536698311958347873814859529254840716564303223973838368124093107833866217493465316882626020330330773450011467131554754219741715259331773431409647650361315445233451345649704469961646866152978275526032813936968572865110354187980682701017132099320282756855466309979005867347774944279942378114005782099935164856674159688046387187844637794956748425158532878323731846422946726551410639828893343290676064822710987975516950240432442729362108099281202756036552791023945626355295753900426926394908102613576418262907499718384586472214718766085840207692830925419038579633821939913904549961992359942290003076586322367412104818121796481653621035716551122627311079951752709486287663048942877787742908355024466150020364994140339457014420166979269152584687381947435192029211862062148375551166131465068326520426924371633035237544006301581882472313124315765603339969407611561772667546242339451620658433927907962855079723383446675052126250305997364216992256343726831712105400934761504820506643094165921436360379822991753602875399318057335972021240769966997559733518376510002076380247875218886420269988156867914003263679785440686287052432636151129544244029052208992332530931603592126797522558438812126684190855682279535340086908574456392564290250857935054204699394065475398003264863971767283208218438523708972462311459834229429176363675358958098417600272712240699329542031247767007466168078653669348972685117194165860976673891503468750702217235530362711368132303685849748506795237740475242559803828899517552386244123630239029610120190156610557)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19960169131705718057456368527976492,272040188053505202720516145,261158970233148043407829046,464033369696312,3405119387944757305,32470161110855148251194,3367343204000643734258934491196,2466237714718043645774659856446,1725587986777457335047388159265210525933578031269365625937438095616063,3525793482629348993020049107008,2466237714718043650173511968839,461828554846755164491032648,3060342538067312797524101572681,253902021312825652406757451,3763492480381300654490599139404,3763492480380868238557358762061,464033369761870,261150115777978264850507856,301058098532389076026009686,23854498049052098863062859647157184310812522133761324458456738654415136897,305890112173789270858410180,253902021276796855387793605,5174273840196140618331341941049137205503994071,2228553227175755047148752349487,261159413819881673613486385,92083497390,631625224633317973171051116414000811092400,115706931633,27389041430092919225952634996858015921292513537423759327801744727512099314,154932912171931233919937798627101865954612232202751]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 256839103470312490650996848888975416310185198935364584760935220795068879441409359850207743674199179208355734789741372640515748959802705560265643534404527615641724921221025824957341521597637578010772718095336006141209589508397726518765688164238538201527324282119051577415262425830279735958902303541943112052389516664022811089326400654705370182424111075891584444763063965817550608695994306421498364155809462657272694704827908369278582415025914410475047429283162342666787547436943362317676636006258976542684393539360068620203515346028522113606324011933659624413449037058654884025149315606500977978552297625834971801095009499838474090990893791577951427388212142486329204684783335425084147981118407861069534856702090841949093208388242941715747886767173882565265277961467734770247943749109872198539459556853354560683157949559049562644894163746157735691336745321431007932506117901162823335391763050825886656512476710576517097121644233388592989724142916378574645826315431142805285277820384312096226206954956818409087230212463988227780807373670995401933392900452567669789000981743294497420988891592301659023047958739765284012323458156966902763047238409455416595881980520922373119895242110777128817490198308567515688208111097411317380887075629943136520330766933434120778135016907265348885704943934590054480021007839294905518560733197440289909923149882466023305053954405865073571095769304997729296162207489111027073370817646632250409307768769559056149637221578879257043094510870113392828554135614725683838546580125639328463740126957116253602049809381924901519415195805741821429808659179717209016307289867316865309034762903541471432711254731600579343108828606841006646666744133541200784749781032013863196164522673323967764834983232855506485970191056142910813410149152834296439803171594469038370497821378694545767839218884090240026747106233255956513104027768168716925250408430273012676200519691786970288842731262529879017107477825828112112046522882283451899304164990066699900727275773441295863849741148168223027054287829742283879899421057858386742682121743916585486739337869662208682650201022976163172462104878577326107868574728636073219579124089882789822976565185097534916242352931559326289549241126374079839713611800273446796947492254599172380809859431446158533482575230951158727713420425847314854695586828756617114531266082206426422375872072643626548564654586245928561849633347846093691223048553187612505984470475159591405269196923715207284337703313583132591899885007280051447090652728333129581251760347931105148867762020247108168979735537946974405120665851138685693655319995840934237685944854111559160252037745372077402551082594113963491352822767838347190297308394271430275656835107094393080298496392741940984193653721585294748862690774507544765899651241912786328819114197295719586100274875614473709821194682947819310990000263322864835697463977768366984929306400445968451692722205140557581516611128535465352928876)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4630248007016655388,3377240671420984715371491240487,4485992089236023858,301058098586432271553440308,2911926027962117411523735342778925966513135851665476916848607476492962,301050276302176912354683556,4179382293777139200836807961253,45803153812212018874504323989431710922491909462046297550891697,5591121481126100540976641155753304439998328690334480345793,696981373615767782922593417164850370849476,5419550830796021552959839837841738820487604361680977537762,4120019211105230444888230472420,3763492480381300654496773188335,15745023091536398202709564798879574753651927798,23854538502136137445234120296245982686395172463828972882483733797502364432,2525669720921750189614031710994,1600891688279286822215797667192202497727669134949715641404302194923744495835196205,250569863037253999955964889059223022382,80757466434861346715742804091520192797535718484786,8609116764865172951459555762766826943852718906,195419471391898802631664181417328617109970721265967864710143154073502862191431,2965949602749120209726096359154965919066537241289311052038033841990476,7209771138712642921410826533669352272667886213469939143752124329620803848811846171197633827351513,78930455823322536124296306210560612269903691000803,2965892001251381161309229734719306678787704672070688203483945005722601,169600641773665870619352355831579341403818995135632987551761479057934734996970694792391679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1133134414043923535248243617541521022855034785868000991220582180422811910199227220314625312204508291933392086799018334185936149846625577068993217925730847531268155365153441575494936562164936843660530409960486699698524458030456844339368591867120597657899781760564037702396389580196559035761094289957169394739878808204583393658923114339930062631254920011344416372366343419563329131334056133347810626442640024978384339043223762187474329913557057919673957397523019467267497404524134800684615310994222106367743729152125582156354002893199229419979011516627100482135877487104176199315761425247594307671744447656347776743625297132127429900264189680230316484115594996092189611083537687274964393087964870089907543211103245174368516994718964843963482781826089282405238053545093896664651856435052912163042359212946563367876828116625305235576728384563265356770685442601949669174666000549537257105836651164010267295721113898290342264074516194172260598262494056307858590409411962778587299757883293306854249266959873801579617945609527239096697231173494574756159082541080834098805489673751301109705870282123610509849365577857425638630246728503685402943987408242158309526003580325033522562794517276347900592044795569921471287335154293809081558224250658652668613625934031384799398795883729586751183849135888273778519382959585735629881254592759878286344914121921560120760374702636185971221290393772033479929553623980252651357261445276880947191424364111017806540840860510835949380566381206714172469289029515875073799073892472086272704969855639358077948776271880474657826489393257780892651173879875424611022676428229716247469577513756342852507581422156217857751390102946385428794713946000586525712855891007774671143898182895700205414212836558593658669410312971436553210243778412833118936825178401838693044991082995259428874075397972878537879389630650398853270398136995571142241671237991543501794991818385491724255005301262100383913017313685865079595177315430937116477411523985363971536393258240389561365148367205895114618092156461669781846452780535297929018947923315420587809743702261487916770127565622527372653085946212807326885277768758443956990669477859191380273440333286317798427590648337993363815405457945756528880970541490457076974191439080749980200382517188881495474212171285668426373704418277678877403140098936162646428860665463590059314277594300512374763197714462833561279496049986743653650606657689714237171737260144066593601961524794937846120478880353335755818735742698107521313079879295813225608524972779942660418498257783777741278265277283919129745312361236604679000160625902546587521588516482914041232491766290863842976322112182226740199471559947207558013240513480051683357657545567101185244664858048998700930394712444562734326357598584527238296362829320252498881610198807794093866457668382748464614348048881031796924815612650611530849595392734421850572113582428)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [168167706273830821572112055185643940964,85080734143377154207030551772196121764,355459720210219410586393474460318111146623028767758408301588688037,305894244658814945802497191,2535592586410618537690994748584,241813648884704646470446250,276875892503018377040211116,2069121502376488532259658396730630276263085,189425375231147869802389764286326647987,2900654636356611253,105505991862,3723878398533908695342758243511,308313424697861878548540600,309522645521213707139394746,2535607095586705494855033203900,309521317409670403855232189,2069142770024421090913625362110526580731070,275160580959274943605189786606227827904,277154422952952317414545497196648344769,27585275527173273435013798521613506,85080734133502650473727616095751122117,27666474501114692461457323891502285,5709671415983845592688670844477927284609559760,9817686608908242480069699531582677,295011108088938316237155543,309518217924320462598319321,170161711527160271948743985524848078044,3909592909584805085,4125765703511387358,24989127030200700483504968248896736,1245245808433158783942446447983615822915921948856593659,32470161148255189773565,37783490024808610934015,2535607091159018465829089357059,4486128434318421253,3763492480381300687475947515143,30830530399284500837729454481386760,295011108088938300935810318,25475914766627096899847910121712911,208709485307637860243042913880676150548,151276125068385229210873810317421506467825455803691,33798488866542830005553,16771385549389606205713556529441638531110546740,696981374021683408729886701797839614029120,10884026937243248534613395312752691284942171515,19960208737324494452344765805178238,9318321265368873911149021615724841558600435135439221468553,2387020436816935488611519835531,3235563881373128438774110139435841216673620193432858709381812159131032,3235563881373128438774110228660610716103019100564371005307373591342503,257530865419563517665390004,291385068013400438760287669,24339961226686310250395827815460278,137386863580520859698360655193359660743264448589239,3119722547176363657377157426618,85080896432399607344244718279998713276,308309292032646041163247037,11374420035254300493641834824022009153092726215,69792412853967264750987281008649004956810172345808,3367337155829698741366789123537,37635573774458804383187,23041728506161468258095874416717268,80427868072397680600426587184396414427,11374430970148408026223771425199643714831298023,1393966072005891313583303992896390014184940,251480184870609704674930157,37635663831053085715950,20771713134087215055784415351221745,227318677565578017557153854616320650740,302259497341747723753041397,2476109802223597352983478250998,1388516227080670840756586084816316172742143]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 35118174105495746154480884275221883420071826375377261113929384637428720596015110665645452015514023115010652315493936977337923601621166888127738921098603416392722070604415660415575088745712687459786679036993016235982045721174680178166255804091443922946337394457158942872795740751649867609227780921123924681215465272043076279028538331456923055460221149822952874100621837598699267968524587071815669144796582354561131249312904658643579394009468061075162793642674382887000101749033029734929890791738072997369570979507271651869348721008062617072802484478192232609792800438770372997922727160855597175215654664821099416819900973698825777691989248612231744250583279084053700866175467393336286913587687626007897855599233069583199819036174854293325138000188802274995920217058949700375669152446557931365584820857748645250728261499840545507708705499521450397722632056772933870634851132104447618363620151859914491009392176431802353904452351112053237318325760098377820108083815399692943357790676533678688508382669735182107637782700367544967146128530955257460204299511435155064878169105120655842684674666149759266606187492847997863781844671260049411738888577850941309435824929550730997769153264593264127077990961397008752266058323590428530487120167436195651338583690488536062428657276095296061298121867511859348379540942272425880316995765945877398308441120331966477482849521361522625856760154034016148913432178257530460565120982612991780344825279640915783712808193129358048437111262745747011538222419270697250854318768138022492444778450457984058623599359170501493240382899454296903680072470794577901370488207600164909444988665258001434037339794271337199875572578021685154326345715817387265464816693645913753933017155930799952231562350034876882524104734235640828408488728400609836181632083478082654500986765326460071271600729352295991909566571846004862570876725573253242668995524463359271480558694890808906827153495373063398547262434282370065601318540365235028110040096787626560775892782391294231025635620008581204132011261712159123138260663957350238873013123788799101667960633874935016449381360904325900986788206025680113966239403919726399313319548329081884139379908062530838500180893990273752208463511814853782181576088267445191851505356948317785021964167846914263079095716614083295095330160909287296946910584378194478477989962494778479920043662721233758863357440448689566090364061627185930485700437595466287231469916809725023720640711254187384187350577316026682667544813031137987614152575784145054374341793879776521719224624474571528684864394381879003096729302793689963375115980796462413335504344643063240427910743883438268461202935562255347243066447064176712710896520882542855094825814703480538111022755672473143722131048385359932135278883735058981209187436282063989310073583306847594407058920009553076321307000167418604440358407043818273416477992389785655194522160399136964790336346728248487510523719279957821396241864824757961724219588614969271538533814597893845803754678851924219562578273175853337221)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2900667843649482257,37340551996411657498133,301058541002001273374518868,35274444571820121534049,58490900147502390790198005455852809828,3367345621852282965716307160781,170161873984538946456008863840242544336,3060309892199630209352917987027,6277847120962875655219191857390331363529418504176117886682,3723878398533818651938318462683,763347065630008483196929464869096269256593120294776630,8609127665863885164719243966796142371498766142,102822358870,696982703330798934589699265315005591990104,15165884363526664913933218418854405305583415156,3367308141019678125708655865717,114096779170,5174360963117194696409208404110017364249685924,2436534410725430145578361466789,253898207106860092090805680269757624240,233954513109755637540777629268199649201,1143497889088565393482041514176965710650688576665825203,50825227534338657466936807752408055511791888777720729725972428,864220971413454,50825227534324406755498950294390513683050529975125374056935396,3729330174547210213,170161387176995477807352392929375727590,11419359170177658461755825555295426930434813931,12668200893318138935789501846321507898313289712,11419337390112333528039775472589852789741236214,8337521127885648928226195401988405639545299798303053230079]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 224185919101842221324271104205548336241126851771199404903059016307878996497299378355135145014775774303785027904101372416800716530695587843942957261277280649627507274295819855677396584880239382328715503290544244015702082979560940380785486621874937726576435317795819368543370096102970964414416491631308218062493898126715392297091712450900093892839733678041492508819686784855732169518484639918022141136499447430638176263849822584297209726404539483469583148272493628142948660168311884337850040995989711047498057821832608092874392274224486070453284498072547828774039208764147639112685354062300191035304760081948965948240561671662509701587024985975940342380117766294923720797839554090953076819439874643188335844263098259846815150335596168422349257033851576728058658593648508725468343216114049260950066709516788699574877486354597657066897927005238807135471619337724077873818520070312965685231371203446522082228683478402672356758597915216932158354980246681553565269109779845375898163699976962886466507180300695559145008835531787191985505290361414644893405764312052982997112942239454897863602203661951901733567854302343027187945034962314302042989633987809322672920975008430145985048402069713675123794956958414653197895755787188635202111306182384318191301640162663225365186000785356322292811748078282905693073180962935137965859182186008564103766099933165458340807610843806613530611592325232602484039873252464878709227296047017944010197817845054065608546725630368988077340782291181301679413086223503137772253375212440181518408430735974575911006632540940496957609948226993572453722130018066021560288746053147570448644172107229466528886978536177012595354680483932757650804276114817814651909725887211256573090512121923284978214648307164360799957008003439686095922977740798905561521648804765245919875367367912127295862007241339492012417778692625975483323217448233000495352979506338286062474763768920126358414035791809371201198154842675333529545628871843278650136467017808109455763398605851861738607829170887632710571843080876508461472778824924849955166167378191893604110772405077289441864540760322599965459838857672535461293126184432949155189181615636844532103849068835110498080088494031701147770341039322617921547727893382591273645576718925224596373563163214949601031945432629506172322158554396337352488482650143455168103318043522338097163548268831083815148270080308754227970362097458890763935724895091537587100152215620546961375877873238135966541665652694821102713408873256978748536948972700674636223905309502649390702708735106619570078336063668664644347334346213901438771685096663001870937608980074218533638154000251938897130207533263830013644647046120092034480560189351170011975654032825904176678344394682986203652061087626992857416110340082636823915889848672280751390997246811044875674122462256301567953338936512798486035307592886663610361247396728396722525441644455979425014753123357744898389993739309795731181964)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [472846642589781,1393962083591618358769424305634647139463256,225993748123297664182642430146966597724,4269801720039977054,1916598574063458259509621684160089956560996,4558164054496522344,20771653705711036570010122649645164,4486062439458418797,305894982114204948635267251,50825227534324406755368259933068663773262703193190825766302145,20771653708129330787032541903139268,302259497341730100159820229,124604166245535766366358273303286715139693669396938,500954137036049498684588010755248139678161,50825227534324406755319259272232048634523977249720651143852504,2773168248785530329362929955289,22717170354137377332263135310557658,1524614557614944906539621125509312399684063,36750364263684964397539,1393964741804221002479084519859043618009574,696978715322035523773821349377396588556778,115706868203,3050424506805154581182138692076,12489468230074614684549103394635017948674798061,3387157494051966750919270117870,3152895787706757616,13738620298054461313885115237059477290586092021,15543226269498687329739767076917090412141184211337479159952618179676895057815999492607]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10481941500277477803404945813086741659745893386075145893000296055929478009908310414034015864328345815709462431391557391654504843998229874606101242610367869956197722317392542199842324601786353150872583986971748189715367608649895860040424409127025714627999890648135890237304224289817019090688704090795906341276769043020617600182966939193444044348502044611665782007548318852556550410132953688434480008867223245876299850521764911000069444547946546684262007570796369940433183171794197531326597239798960352321246323842998876197911827027266921715388029297360589308308723838411816841121620369592714938873246070254366490150376435406198567638016271039527847198866545272210265637877080733451792328168506237388297754119209696919800432444539575638016680094349603574040250840455419497913155043615398102837860043118885972425727000524435783658826541170087360396031399162613923227659010607406350195037852845898974600662001052795680880874585339810884182341216858344912042751458505085576162161805080783567582288293871770315400013032776675447189819351935463789490613680209422104512299577137324027054255233982352761304724827247045019706077219866490111466476632075571916992451119315994519263751045991532476030292397393999432757911251066584330089171201544893493184791398911046767266011083004472083545216179340446456551448259479627481296968062633409804600532123563293268655664985709089250547371029562881475298331962882680840977919283838528475578973689156890995079663843693418128822279453590056201650034486511364123058278144274943199567827820034673799330891315257432460202532309004956261076433000497528615392083383210426334870858201627464255860671099517889553748420078256786466897027182682962870826766323468862603560681098736062666041437467743616394329547446489490628857006448282432034150634973201758731030377476955665569593549149464346718567430744776095781549416645107978882917705650292231909223944276133819723660871907642851393166269585004400274758623506376873712191382961675634323218335781307034288993215935780727279177247170293093312679135692206749911941612330615009022074917056388235436112143200059500874406006907095370250726626306887872069938991820924067693253213832315454602481381982718826384117870031300324501513831466797570075783019292207504572020032028193503246434327561170676640762077772705459759277248185795299564576008836999571581125604079091043416959479411185360389439551819671552646651170640921126669908013946700455739218529121217225738545272815016171824413771437786476344498949253455240261305727163404153693079620462775455144832372259426529595650141971664643418470117749748147571429257389772619881930753918600365246627182074146582355484786459336992655422224771763778691692921367866179545479970036917262028307779960043242085190576506234380107628426665937775085402679253374111604867396381021338838017790021304525444745487262422109843160408451583076)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [302259497341747719458075158,6204251407998584808982982118401381052868674607453076599319,58441194949686898078232,512428528087579,4817510920336914944484290252481657758326075934,2535609513438380744113234326050,35274372424054317789731,35274372443847674573348,9322408471700717018965668400616645801611244106,416360263961113690161322514970394758672346417593334113961752539750,1377623212498373719080254356883194757395053,33588581533914097254983533853291119,28558900526089675608296530587431536,85080409446566175637804836508893459057,4594223630059450995,4269832506096923252,3451289536271081566087060105274387728937613185291398382175065039319669,27747218134252147847799,3387150244924393752633693909625,308311653612226236653711994,19797890041791246993900453969015421,355454696959549680353476439306966842138166390630076478402569876094,3723995678507222218809292894852,2079954478262363281442927653509,3723878399419406515649801630342,261155133526670056931209863,3733781919438559667073520120456,2535609513438380717723344646793,1125541151630507911615351644249506143182195201311421082,25475914766627096899854507191480988,3477168185889272477,162847711562510269136046826814946325171,6008056057982337551567874393777335906185093286302576948100,1334056433762129096304667555602443489031066,16771494437746525994705351590124802179783537576,5082493012479512527270807717697367476082526215246280809195026388497347,121857853889698562607607849202434913987164727446430910423652051969027926664589570791060479]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 124951003384628424858458909031522181195536915098395074157541549377288372134863925642563859301234400448665277823223565680762146649522934972574498885123604221851882815413705563995801622966205019779267588228445294400189691500832671087179586284834160093584747707976550968513455073489948671502583001146721548898052932867291583338331136538322994866317817077578155617701884265630769582697373597724006838368419039908349506375845194776801990198901627315844938599291638618233716923639053894776042848883285190988881569706641568871263557095553279688619325984048298574987114401462305662683834455035038203034888086078050102971082536248824590135451653087654071257454812447471468295344501204971667339331634254519883537881573202130605731001383871738432038098065030813614334672741028094485071259351681767807627785269554212638409447336164774144842327561806619780123517139940189635511984908435041003934834281579720552243576578426481998364836681894847692832640829708181400231715801757592803421164996729033101013166734606635251615195533129777293646674568179493185487861461737381546944234002318887396358292453194003334575406997472863256012670450925123393486530739964966570822409080576402963650364205542287906686636215187024949213347811527979156162545827719300566608978582685805779373763039819862785801837820718499000304060001710779893893564067656245747344843603643924572205676319241688357454215721507580012388652246025687325769425602473185965107739970048586811200056863880816989280005246384273469129998993086959349729279398928482828172904240184633548463174673279015309878243857562011451931170722963846520437459660521345606133685925555141519698965712476866932516072022027764033922170873425299336839623278769351393347800969810995915824729168598143150555668642681713148532575403778026558559807226284068256215913691009987487104950387846388962471251894695870327152562425138326377259116872234004696284475389249607626408527628450554133204970999154437207619774395199262067467949410642957128688526031617630612460901871923144362217242856915340954176568094634405633904980534032454342840809207361140894772362063496941419531626714811445858681737523356607894893435642919067788181340424277988434016146142879507765472697395089227995247920046863892151897149569560889304239364552149159157043688216529516228835377691512874409164573818912140954291827461002702149399864215854901300482089136047335021982504291207951057682925917831571565100091397904404962442172946916279216490306977129607157127373053281073493293562657049161932131477165638656412711926201397614145597164972428223362138039711717754581708059699341908231472228593865737684854759109616680132271434651386603497990290984718567190270494770449488267166434973800088616946822788306403027035916429685980058352551764421620050961939837298478911611964828719743471868763865684077122769190668537170094916361501069211425874510845)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [460609592719251970575709189,696981374102783347463882910898697907352584,403193816899512793454501486281000170188648950969249712679822963958,5397411971243194900738650048891019547103507714,5397411969249352907061276239535308956682990851,69794999756745841757470422772019969034060160742663,85080409278156758284847949072724276490,85080409446555289696609179166680167691,2864621454982067468,237277583079410889398664550437978125588,696981374102832885625458337764288428258581,696981374021653717518251031100181190554905,105019397459156566454308576113694749978,1388501613280131897312077593726989168686365,85080734133502651802055275002784920863,5709649635920062280552764076766525960737666340,49217995226967555538626048012401517992391603790121597713921317,85080409327713050205361769213288133928,2535609513438380735317409576236,265995560126508718927525167,20690563683795981453724519863498037,169497097697633707674127224990917899577,6253339164198836135925627696149241718641941403375598745020,10036386238300503480278954457618937983026509251,658844488645086475197946986103024988763588,20690563658404997016498425532462535,419654487565190092290594206666897266998836795298438269613001061887]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 81103864465879032149127579448190191178209700716863438013989575662648940956839923851377563561084393890900646251327760592531576264395461969005680933095946576601501492493884419542287676229249371072520479470167805372156695201169960327362617396988753206687732097522335929745378387063602603845776380173298563544363177682189637190825035518535741367530172731226907567574425306278330169304900495797728622055589806365152789050063751243972673280722683551356611530619246844569047448724758274731164820151046496589568239770742344730014045606599683700123272431037472438597981839436267593859464083715474859182377726338615814549102327233923111748352930057667951811040557172093565341155382871636323300770268552480326430600168557953127609152631937547560019637533514891498714055008213826451962159016473947457113926371544034414093991378051702385646055241931442168887121748220981903085660399865161479964474019990186344440735327793898990191094396294441053196195468436799379124559198229228238696812221609928990858791888594880268260201841911068776305752488775331238385009878081013452895757390877802193067327960327529959466773649910178373645470579694594567338573093878047367901134793669210525101051981141973342604520093594779368843003586469238587103766520850398675005258104571588995885773861862627369659142178233841318064220079049876043598622252361997591181329308318938194993347327546342937972845504357490124224397050209141292756799233049935443213528040198467297424973150970783530739968797940864424424722759180875528663364071546391910907617462152369487525807133323262368825429704522494834464512613427452892959568971482552254079426595224793715784782728752101034354291639186490748334440186833500728802443388263839823543804782663064256655185042838477186548462376305223970530525287810920076335209432054292897711767570857490074766647608170238252608699476847048974379312244583634354200200905518955740866237185813557302419373268462944793840334662848372035240442707230684687213951981691348442656263225341498693764502093104677574506897849262690216215594691043697537457659317504888222526175245662506796933200625708534881523493243051965370572590342365243308838284288111468818265034685518964507307232097899927703345226682288078790391193974622918734452078131712820883204762834175269079565131146445051707941830398332905329200237210554956979168868825720273888801515850739053241401103361428298320672884374638559434013923858372491670672050896438720933242844865539486598111349923801588330242998504604399008880573045034396706314401361232221106258597726925212439043844123282447126226200231852889690984518107542690908832294714367762064314800815308113311696257969917817406671150304002399363668709449374254486661340152929888968709974740576862476170913763312638849333127137829309792341487545998186778173601395950292214906412122488642220978094696)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3377211657200881565926217365084,308313424697795897379829342,658847813905863385236999176145090904471138,295012731618618159744038499,19797969284462345950088678071252580,24340010744287881665606823780431546,3437809557915138021469315650598982163991140668988307973525176507054023,2535607095586705459666366150601,2535609513881156660471224088525,305891440393341992135473109,35274444560822589339610,3437809557915138114280515716874513570161285367852411784488266899011565,631625224633337783838457141342288332077041,5983425370887730609973964247579797768137269619727306405880,3437809562937579874831783030209268967013667929051813794442347086264319]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 7820853368222344994259974051763626983338726724505265465957837640746370027145399554620268635360836284948603226968058459855222883867033666093854812307072932396559849985573810115156985163342112947735086929230786123955342895634755392129605883857512884852258936845218701392409700412130486162444917507857231836869452345541811944550004114791604358325268838042119113680050107921715283815395007950025240280493505080749452316585963859472996629054455543596821854415993547537215322533309901004524127462534899653287401129617451098568657851932670994045999531813506376802414904462564183810630452040946219931212223760917611024498218398150929408773271757047247385541161519284482687280025747446489583857121439875944441349951191865043689160844354016012083951425090072883484237704072940213481947247562687870903337750957188225087330553612345396282629764408666201413259414990052213366754003620899612776861368606139300982388566647124517044965448396050256814923090776489193917751146432312810798427722183197232328905133297976461226850108943161156829830120610682063941563692500383244630189997927146034243212026496936805951536322584861247624976626960963765028964910295841408360798663964998629833532757642741836155392599391757471411523125869032999977592686873919256864600452649655953538743875663493705445814494898596804745301136840004843557108052472992525399545267829477483444359435568492437222554283239002552330786279310132414692692042239648710247516815244206645037225379698654734302416457755460023739415108370993159399794663248096796545967902400455463790448784054166288873422669321358967889462311805096075843744284046611083844782198980281416341019047646338998938463903163838147546664998592940238461260767813938482596541571160122223950051913868680686049222687114546150577261104917210767337225811905936297228096631337714510705194879204838640758926381891109898650100451115344136614452539223231775398215782831429584098509762070395417558374838043131709273161401819884126449238352280289354141245549718683802077289195840787220177561329315144731758531641136786053278314082546027759852120012407949534967435355501314007492435209485502437164257893958851137760447041813394115827546215104855027780146815184918042304941691715864649401463004027445136609800174759138745470735369833028414467521372921592655813312774250097824510165655747942432809425692952321348871812133793255469809759438638409829061362370084352880533169249181941387553254033107333379864406758007449372510530736712395438390225739229186192053903164189699159754068766714707967639187879140646722498901481600989598587059312637745541967964419533628546148745703795062631736435983949949557767537917528337210705234268674807566346044575595097267967617739610849400222052589255207999492522184181035826161777627489190340169743566777590616759213042911540941452254468408639386720214827668989)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3723878398533872664346716027015,3370394884116039778933579328489517786307654673128187888692486577502350,37635916076618324097204,37635916048028336601271,419654487050187746761391070629758564890804768386219535593988569275,3260969004756777148,37635663806857926162622,20771713134083672740419935598295235,1393966071762383533127007692584784856627399,261158970827684766871894218,2228553225847193157073919129804,261154690570570116933531854,252570844993723508733944868938359683281,1388501613280131897320932553352704697350360,16772022499487229543104469770582475816322152667,11374605215990840502853080362509074617657342176,1529994602086104729265390968916284338387179,275160580959274943604685319674408876269,340167535125416261189096384499789288602329056901908357977048965582931607566586,20771713129248412454085742837119228,2525686645587860679074663119104,3693384937730357505,308311358410295443220347138,170161873994446093104884662605880506633,35569538438201992591627,4594197233455872271,20771713134087657903736380098132241,309522645683371894986717459,11419370059213399892184681947863272733923817757,295011108016880720856889634,295010370147117771401083171,250569863037253999955964889059222501668,3773381483992360453135567304997,1361274370817997264504687130654354963314983,1125515574459775812213600940895481980455807484165896497,37635699906023689304371,120899075936034172304505142,22717160465124173262914251029002552,28883300214535773545686455465163065,3367337157157936372267916507450,3763488852275532122107911190843,309521760077484973330577725,1667605126526050290636493359496928819513772725884532303449410683523654816643823941,2525669720331399946787579738441,22828027085160007671285421909882737454885398100687662406209483288815952445449706027342,295012141214655439283829071,26713858069393739004242,28883389355891336869634971273410901,308309292032646025866492247,3621195402294606168,327668424522074,261151591571659518334744923,29856974738309073029393002677156189,538787542874463,20690543876752105810274801710053729,36602664210315654478179,281711595204945775912860006,3050424501049752422387882277223,85080734133488141592878647091749599593,34831632655246777530732,332092512811373,28162158450959949909993275408628342815160560340913382637794192350257756531,10385792154261403776670171677899125,19797969280835569518417393873238392,295011698258590702987819385,1239255477704993649278941211600903869244851449181583751,3723878398533872701730648799625,1889930461542349889505201771225134467028503449618231977187146533261609013011167656,208709485307637860243042913879870847404,2416724952245188607386301282744,126832239802403941459824904962719994140051865876093416494392075450927676716364875212143070,1889930461542349886197116978055655503612357121640540735909515784179182942623775228,3235563881373128558509458788642986319299773256323524557014129629870591]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 487376534046843475809527488047833450963263142886307514211996755726290490714389399628926274225591244707782318856871649134179597709065276629503293399487703784946727331268388213518208193807052128187837280372687514388418834579256235677217075037960911964742780094002565181790052726525511568236198089726313639527909188201631548664043118715440014442144135940483596147490828396599485511023600029773147330646378683006377625275713367974734246265240731818735614331696954794929765017039040016405042763609229331287249875078742335523074513694179976895614981868727865706198339893795510699294124708915854965508669280288069867295881000530512309715665248741095460139522413544679264110725912396041136699828142557686221937809038265615975425560190880440321682677767585106493977809876419621965082839149969416336562238045114226115387644572409311623054016790688389075254907204425868941638766531095941881395180480223475843480801425300433427002994327897081457711770930206568742732137036731161309632089923329960999787298539091161355648627526959156486386276339799149287626572440268044408594541870816555076138761431168048882514564149156586758784026840047774768017398083885377739180906039495650130202290404530676044826432472883628403023449711244775004207726581395493823446129257476045249105205089031379804203918693021168049784394948097662361471118110682379084002352255769462651405788770427091492896959919060762681348217015213998797700715691263256746282255309567258932696324974127178776490935899165059127661214150634239551379366764202567913138704530757643358781391191171404533921059796872107607574049663576624723679806106380243853334159422277486256807180716320049673744732109262933625018645535281358356068308168616684730804760065334920993187253727464286819188555812495009729235879567880708945706520939736525679626058976107840205238679464862638375487369398141706887584643825458584601562571800566855118599389316292897926556350123006096167853305532719834627308049666172569002947619550752893011524238230470829507485121363560670431565623153211864172738622585783909437135615611134603378570438044380589514649633844502659138984361830155695486562327098419811529193747463150321834259326073959148847308493091289711198063655856990027875251504921443583854224326679400250933196272223480152129020505657108102223880097943660271711112026007689811271878676090278669203286320191821856524334850245734413177202242952071382176633351288000093585037156545370127118402045941853723384780150875702042420179959631694220391481665096156444345725006843290802384776299583849312114599782730737013879572598913665987736119407907173380935443494638591715476473717208578232120251609325056945743200806929480612460317502227679905207918849678104691335090003579197788575217165096763944026219459021739438478123040254830046869323842425360914067617631114127752438206397357802083996367373171391107812334924923205286652094525901158336474512322218785986062962871306689164263365758422777101099985376927391032437239322244344011804811962891626379630807555918467278770598604695682873757714548581266692866293020613)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [33208084960996975360583,35569466310229545761383,696981371668339547112164735785372838673116,3437763481979654168143636176357799858783635600621252129568343214930761,1388480343036021127503721462058792428125008,253323357365080137438922435234120066269348961213216238877913471472152785337193,236971303337042981392005994,30506893262560675186602127021325163,30506893262560675186564740404755309,2476177490852416044204969442159,19797870205722820133627166364711793,464029343234930,464016995138419,36011575443127452580726,295006827147071980487457656,3909313615108520827,3909335605877947262,3909313611885722497,295010368921859365391842180,3909388382436473735,3909388382434507658,3909388385120893837,481642735680398,3909335605878340497,4017487970317319059,4017421996933462934,2720464469087763353,543190959209371,3909313615106947997,3909335605876374432,3549128999011892130,3549129003306859428,30108635455094245342118,3549129003307252648,3693384928871463850,538792912632748,538787543923630,464029343169455,309521022117658833593449392,538793987554225,4197618765568031668,4197618765567114167,3909388381899209656,3909388382436080570,3909388378676411324,32469800785501563272125,295010370038993982719671230,295010370147111172987042751,309521317409705596817259456,538793986898882,3549056431244458949,4269685152475921352,538792913157066,4269863279803907020,4269929250501573582,4269685155698981841,2416724942208124122881864776661,4197601170159844312,19797929617176841428231210399316955,4197618762345888734,253900693057180352771144671,3404994012746496994,551988125055972,309521021829358071515528165,393660598139878,2792522055609695209,3404862071351163884,26861179837974454254575,26861179837989486640115,26861179837989486836726,340889142705143,2720464469087960057,2720363298985622524,297428516934245598341315581,3188794843964259327]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 214000322126806231442224724802301534928882901758392935672315282601037280226486690207517930706325653576737668857673347189797560089146173969545718226733046087622325454252394728461428223813163561978865003602447855315599157463998676406484797237143912861649503584491904743800653525336144181120967562111261880748513350509721869755787234730329810184535501990025173378997552167990883281993215466734571063186132545264724955968711742473190187152509977277878798814869184567678926011907405748549943059482070798913375780716177188796116230221137391124062241068999005250166341520731300319595675133973528792667249442361146903735571822375311719360933576369621421758521303995940404068722807689594044238393731060631778910343070555693204702378341576486751974956398199961519988515398319190762153774514528077948762291177696138408318497101415544547993168082439010244385303424298473540631612344591431939499791160854192877385377763735968496466880395638089540916202843406392407024877578370112582955487570603213315787952602819692175778314625947822353101325116608491359817592776441611513101233005150813906157761045481537747117430081190898325738965432947682959679197399847105985065763395168516314178692510804184552486960652970979874850823253168625771523995166283755637340172787884606923202564727781447226590865713226631186996164667983721736803995592416964834534796079472464968697198139675323519106953817290792934207865100418032839317516682319005522312492870103006711031138024663785037883312495559153890939845421843272329324323195220146053437846038111160816242900790663291072867557095144083360684323348946200487469484864198254574463667370827782049194016926025354874567898324774598681897176733268745814330185480828124476066886203914076153863163354601182383545031054024506909368778072979080451182753828612942551745310154985302782810434615407166013537899758235646961007577706862628240166837105027820396130471320253458221713682352017843491365634224177878167518960381975996411621919060149450378479470027858997638498678452880304533505521292995394485973280064368574890476101094475982896560701740249122449849833091481320394950872367668364620065680446178167160582222288295482691862015052045417535134362642915905459959920790723460779843829819990911916460459752230200366531129873154291594317321890020066925457376018977733331383848997459266408369605398061204899776821328517046011101614976523194437919534958901364155810964534370710620437873880792757032888972998699666480193474327931369781520691341830372372772896048569471689604564024036909897074974356407288936537111282122600945825772178797885902467680495582916436882669327315439743974024698000028065995692842988308894302026310337455573036965891019991878438478051166520114916404367071122785847237880833815438245768685431898611099552829798895517810015605321965113538659082719554965387530548768542091248181195188480800484924052077883918578475217721442045893935460729501514677242435625406739048148053837103545748175906441330283335974855842741739889879442144794040431962723715292779698778308342725273470735997655322365)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4629973125887441922,3404994014357371909,4629964329794419720,4629973128034925578,2900529283439541261,2900529283440000016,4630107279459367953,2900458905568558099,3332927624225504277,3332804475701967894,3188689285478366232,2436561009454662877050690354202,3333066162691521564,3333066177724300318,3333066162690604064,3332927624226421795,3441027209422126116,4629977526081436711,20284846014734398791044142944173098,3404994014357568557,3404862071351426096,2900458905568820274,4017487970315484213,2720464454055377976,3440890868369669179,4629977526083009598,4629977527155178561,4629977527156227140,4629977523933953094,4017487967631129672,543192569822281,543192570936394,551988661926988,543220756855885,3441027209423043664,222465965343991384744148049,261155133346521670568655954,261155133526670053709986899,295005647204031185825709140,295005647204097173703244885,27747218096864454392918,295005056800169633320156247,130083280787847178787715108692435880935307416845402,37783111678449780800603,309521317409705588227325020,229723652944902799149251677,309517479982482315373722718,309521907705524752689806431,309521907705524744099871840,309517775202462693835422817,309517775202445088764476514,309517775130387494726548579,37783219778036588035172,309521317301597208548686949,309521907741557939702283366,309521907741557948292217959,309513052187373504032685160,309513052259448690256657513,309513052259448694551624810,309513052259431098070613099,309512757039468324679859308,4269898481625087085,3404994011135884399,3405128185109560432,3405128180814593137,3441165773926579314,212794558642941571084336243,251482546378114711788469364,268409573888082164520533109,268409573888073368427510902,262354761052225871796812923,34831632582670418066556,267204780931648221076175999,30108635455098540309633,552017923554434,552013628587139,552013628652676,552017921391749,285334240503034159461448838,4269929250501966983,4269929247278513289,4269929250499738763,516831403195532,4305958048057801870,4233759698275679375,4269658764196854930,4630221644776750227,4269863279804300437,4269685155697147031,4269924872050850968,4269863276582681754,4269863279802072220,4269911669321383069,4269788524017237150,4269924866682535071,286549955228758911361662114,4269828109657062563,2540322671741648037,3693261792425295014,3188794843963341992,2468265085219912874,3765255598414249133,3765220414042160303,2900529274312735922,3765255604856700085,24794892297952102759607,24794892297939217595577,24794892297952102497467,24795396701117885365437,24795396701117885103295,24795396701105000201409,281713661005989281802796228,280502669871779273676963013,309520136601859309996358854,251482546378114710714727623,280502669871783671723474120,30107626648762680130762,30107626648766975491276,280502669871783687829601485,280501489100014571170839758,268413411711666180753931471,297427631382417280946879696,297428516826132819005357265,481642737188050,3981663682461056212,3981663689977642198,3981663689977248984,3945494157615643866,481642735615195,4017692487531314397,4017692479480085727,4017692487533477089,4017692479478250723,4017692487533149413,2535564777426914143719394917606,268409573888082166668016871,268409573779986977370619112,285334240503047360043433193,227304030166014491901705450,281713661005971689616751853,281713661005989285024021744,4143764709392563441,34386910944130993798389,214005550966207418919861496,33945342142012089974010,230931693140550125918076157,3711348761387056382,288967807336567059718847743,4215751927169662208,269622632606906276981488899,269622632606972247679155462,309520136673969689182354695,309520136673916904034286856,302267762383909433500450057,3711348761386597642,3152834207538494732,3729294959841918221,4017542958513339662,2416686261009979831313793170704,2416695927988831702742238641425,32173914026069122268436,267204780931709796948557079,228505427714204695943626012,32173914188804359372064,19797870205722967851824703669189922,30506893262559937046592414670404900,262354761052225875018038569,262351219097215336421571886,538793986374959,3981454775251778866,538793985326387,262354761052225875019611448,262354761052221473750302013,262354760872077488655482178,180149575989614603318115655,538792911584585,538783247908170,327677015375180,327677014457678,340888605834575,3981659298641624400,464033908145489,3981632903651671379,3981659301863243092,4630186457182518613,3981632903652064599,4017696910007614808,3981632896135478618,3981659311526526299,3909584125302160732,3981659315284622685,3909309213839211872,30506893262559937262784987995094370,3909335605341076837,3909388385120828776,3909388385120435563,3909388381897637230,233961733657485314798940380381366467952,3981659314748145009,4629946733313408372,4629973121592474998,4629977519638986105,4629964325499452796,4629973125888490879,4629973128035974528,3909335605339504002,3909335602118278532,3909388385118862727,4630177648204594568,3765255604858535307,3765464512067812749,3765460114021301647,4017688098882207120,3765460118317055378,3765460114019466644,26861684241140236860823,4197792511221317016,4197726519855431066,4197862859297275292,4269924863460916637,4197862857149398431,4197862859296882081,4197862853927255459,4197726517707554213,4197726519855037863,4197726514485411241,4197832090420264362,4197862857148480940,4197862859295964590,4197726519854120368,4269924875272469937,4197788097068678578,4197788104585788851,4197814501453872564,4450068862515035573,543207871757750,543207871954359,4450046872281365944,4450033669553012153,543220755545530,543220756659643,310712679785004512639499712,269622631183768794732412356,3909531339078778309,3333017807532867014,3441165780369030599,3333035376365026761,3333035391398723019,3333035376365944269,4630107283754335694,4630120480041352655,3405110588628549072,2900529283439803857,2900458903957945812,4630120473598901717,3441156977833557462,3441139385647513047,3296967002833042905,3296966987800657371,2468265085220175324,2468130931916422623,3693384924576103905,393660597943778,3224940212033043939,402469307432420,309520136673969680592420325,287759176700890805498822118,309519841453954130643533287,508035310173672,3765460118314434026,302267467199971058545212907,37783183744840985624044,2972668238117617133,3044796222642994670,3044796200899722735,2972668251002781169,3044796222643256818,3044796222644829683,3044796213784886773,2972595670350183927,288967806904151114130177529,4215751927169203706,288967807336567059718389243,252695900208876776013217278,270830230261182924889570815]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 17164662175275131818762427314645503667094161365369527217014994085676615682925571720610998409875926224448694188775221962173768473055423984543674794097915926189671084338443569920390153502495189001854137539471804889179451749658683226264245217805328517496150554745983514338025185168383397736662192947711166409013939834246289094704057401624965331463046590784344257836801697328090307922595936946111130705647766894856084718358962775439871037015429819464310112492436068851032368941906672083587572699130931786436273751885878108046915591859476520980621116310759382026474356221963266538672276671538103970856817004812226824715022947441949090703421734430394229158302504672642377914955864415673856757437629634475767671960440309813870428739305694066435792763152259251925940885073142817643535035242959570526047594861375610625001551184253929830010055006051161755159667524955115568635489348091874451044410946775986155544001871143120627059692290382403324775712245651288951858800659787799867339731336424880769151437925571131103859588773533005207982097577223000205386033156428119119025867326749396496142901854775029865717695601538421974512786666021290529841785384865553756344380196382799386838900389203887093150497033870583476245338032887396251743852596707080203179640468825352879819259473677853977047450710038808433815122159910813732198557464861010282754437951024148417070067289723928342447758913279911569315224077419039023342608082513160351530669419557620762567222121613753435390595634485741003441429821859409602662726971378995023191908450580429798697026811322519435194784011781157574985008547383277531144310717454134883386023558578050751889322383405775680191224554636581050969338917484620183177503444139864003999229717417910416408558792402573336774472274673303164437461337236069731795097994616808023213620607582780429565665359179208332783393322649048450466909714368920446200379532390704136830486954529600739336527663447461601426138621832335413361428718832671693645935270221386903663818228244436700173575920493405841443109054979257225684825067959933629241887774823374429048166515358690109456237992668500878307918359970623980458654781520647948100334665587857546310932428139266728643615716616213180960042838908185208559173333815354932839167343817806141851579353936412457521389961755670320400110279351248586830478405507909201496667221813368175072884793838508945796225050220550425769460389822175483876282763386118777439200831530817311506072567771691131268991877371762878244211412975121388541117445140422355487710190706940068455800783720685818694566453352676765520594531620237117655410841698332100634783327962907748815323868865868046342781974060731133226904345067106071714792560905313118587670534261575147923569232699180633282901237885518320043404293952102099726179471302868750475347078595490773153382965539963508905922130972477858946510181688044393484700445174579403381705174768996861731198384909538389402579513367254003671587482974570786237930810275229013946389434149857077627556201246732646357785621993890653466182239118682230224361944325727247762841722399995497825884509202105277634963370481554031576577789667051186543148530539366659414639778355621923954211998490914193451799944976382246551762472654581201591573951586983622022464473463573156720922865666140070502312292751086238710864536701094177486644225444068003951099499056732491727050364137200803558271759310658115541577304924673311341435968842538226660287117142296707129013861667072540311173608606801412057677140391146194357152689182849904979516883649749782577507091720107371895842185978215190750857426990374365861310593795158371075287391118945758601340159908191727544161104771689947214408357662166177290819833731254228375615988456331041390364004595753505079347725549481701393606837722719562053319884726978816209320851503115853885163073635534293971533546624766032995778768779727761168328091972573224770899434964602624872883597576249043647285374965992068869316274887729150)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [252695900208841591641128449,3044734633616621059,3188920201175383557,3044734620731457031,3188920201174728201,3188920188288908811,3188920188289826317,3765464516362780175,3765442532841111056,3765464516363566610,3765464512065977876,3765398552374165013,4305900887143366166,3765464516360945176,4305953672291434009,4017688111767109146,4305962468384456219,3765398553447906844,4017666091199184414,4017666091201019424,4017688109082426913,4017666099254083107,4017666099254410789,4017666088514829863,4017666099252248105,3585298547746291242,3188933395314916908,3441156982128524845,3188933382428442159,3188924613448318512,3188933382429359666,3441165778221547059,3441152570391805493,3441152553748610615,3441152553747693113,3729418120178449979,4161763684406017597,4161781306925727294,35274102256442300448319,3441134978205761089,3441134961561648707,3441134961562566213,4305949251964780103,4305958076243525192,4305826106662469193,4305896475406646859,4305949273708052044,2079920626715704008259601808973,1584734937823747352389596233297,2436561007091750084027724611157,278081128469113808173678168,297427630913880183925653082,288960574339203587943448158,309521021829217317921046113,2535586537648440792181857599076,227302258882196275537264231,279293744088092273029693033,34388009956585591946859,227299897410698060177751663,227304324917506126621851250,253898044223660269723977962673650908788,2911884888942113592646064977450145201951994006061908529849674068311670,253896560878381844193558137,295012731402221048802197116,261153657138559822728281728,309521022027578026697703042,19960169120815644304629995424497286,170155463524823686767427400600671010442,222468621639056406016048781,2139341748600753815682359770769,261155132806010540784631445,2139339328978659500904604515993,214000090081355298722168476,280502668286327467560156832,166828499292906827820227497280958906017,170160981231656687144048347234068348580,261158971134057100184600229,17526062023222714032383129681837735,1733309505859761724858858749610,261149820359863701973778094,261156904197888751336832689,2179035627817570763241108291252,2535596211121753634608466640567,1393962747637560196879402538445858148466362,49215616443672878830425602277420995303233876355911821287636669,49215616443672878830425602277420995303233876355911821287636671,162842437937906643575451981415041121984,295009779653006064391700162,355454698479970845678211539661247762413804180440953645813037678277,2188940354106518711008780500681,5811884625070102944091337900639039053468826569955827138251,267204928253599367701544654,261146278386880552751480529,1214212565989171554516800363926843030126291,8519570756180782955523260975531289841387323092,32470161141624292916950,295010370038774063212281561,19797810808792143845019493331156700,261158969818808070590873309,170159033932141251440337205470414126816,28041321078955369512676,287757109908769475543449319,20771623968550035493797628031811305,2535603468218824695829374123754,20771663611648611601989458031820524,1725645590887794931201516766708437732929853007220350558731042560556785,261146573588835516111666934,193440528647535644902178555,295010368723722972020096766,32468071220708540956418,288967954964510066754928387,1393954106114065040293544507804626042175239,170161143768267149908631502665356951307,2367204931050850553443844570892,35273904049691459272461,7181498804399222298555642986110829446556466959,208704292347160039917607896424129675025,210371393944979154694848278,295010370146974803480035096,20771544684763355480449786313719584,3723985993964836054261940633378,1125555037457071106449221045326632173673062644692172601,2139382852079269301783479729981,309517774391616823043768128,2079954477524385385892320919363,3451284598551642012119601855488604657441112372583983811850412581338949,2535603468218752640433017274182,34536322565486465269576,34536232504485276041034,11419342826653051267887532238575831983011675987,297429992673586770173771606,5811872652448824060516110550791870574097408662850054537061,34977260795473318559591,390028974887520538076436288131366167281607922322028435353912098664,1290433157317732867077861960576318361452394,261147459050506075830665068,4522067079435599725,34684058707055683256177,8519837540881466072062856503897828908992184178,227316080436573298571631918611824426868,19960030464274294592935722260119418,1524572014448781904819577396587117108936572,1916577303738237712725997696316850756927357,4449939106989621118,265990098719082874792460163,20771623995146403237001125813043078,20771663582629964478425108410548104,12489457272583550074175723276909850157210288009,309521021757291681923481482,2535603467923172352289665990540,35124870803259837333392,2198842661361722366229431205780,20771604179638571621174652308570007,9946829340583293572720397065254828850918604697,309517479477901026290974622,295012729672812405223931813,309521907543375366842171302,15165454163532204073131578925150573191020298153,309517479982480116350468010,4269801719767416747,253898044223660269723977962672308731820,1125515574058329688326262593106151469727911573586722734,35273453658931121897392,309516888839801699788668851,22827960327392672884750086332318617909509555317235232659205243037061593030395571879861,24351954225629182443446,20365975776477002337445484609945529,19797969277208054009418049148829628,208704292347160039917607896423324368830,2416724952243531265129094725567,32322586938345965371330,33945288105411483811780,1039986664815961096132271329015917275922374,28162158450959949860872602906382049739928464515593609176139645994486087670,230707163052361482824692638149690674990004757132157632140185020105008360603647]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7712753933211329670820128753651824114630652871826332425229686247532969833548265375237445791645114810825587254365610241423753146571968305646031542808676210115113912088328537424127562813888840842692834602712999337923978230770341469511021577033419900275084863171838624211139190785289720595174446529674881141075230428270019984323359510806474350582344349241416627958814389779806474006491910923682282575573173830935074555927993433198217549326005593714339129927357645495899557396527868516343176536973085775087898120909243098778460160764516035759152738142902556636933677689787267340340291513227080206056291502510974065726071281304422767140111544470402275361130412428696009662604365840272634421995791990505652264379807603022735469651896159691679523478898378556101471625980194428512976034187800964377373756269231050407389529672373353143031149487360704328831401214506174701564995412352944469802419649850778364764377175747900096817069239325067912858834109412253937783966737194944996378699875265480465603759962937462370178748787343163419079481335117057468595999772402588111857940298758066227457092296814846688872251374912773047163666519718506160153096662740109994451460391096806353640472730060318961512153523009990223602005948533091038784416287634756619352240952438735907824920380841402526112140833962458461094239640286044358084513778023585273328432545039198675068676398886543959845013397953333176790127008056830282353019105202877496416357125654487621649457549097833121974040958944698195192837410105682371772556842860787313586428947986371053570726535940389563035209341614112068220258050027082182821160514186042998611183974857111888132984551423961632506061684230713306052197386406483839611858029921573102230353901399267436732949028739707124155795096441675174859079016074361458269898993966345854749260191065087926590428208048257299964633108214641490154862081526679977806667815668193439063216000087824314950406028780295135094796655975077524986730439592184130129910328063101804594507458531370578809272502929497368064270256326459097976816583058074283435627731535944405172475437780068514196820906798488986912813149828978938622651901086411513383881855776448595575487988103306238884702753640761735245623401271883539431977328447651836343825540744731244516899666581086970552428795056048542076918970683159381565540130524672516937662628284958082634132245743155846176698196031271013941375097601650363505767277841963293372172233984505616250130100069535837956647705188286794816078897203123236253396798601642681577211824566259431492904326630731688540904320371133611958338329394552993802683504847016894957930274001655543642884950651136516937682925932742119685401118955479927679130362462555069015666971962422746659024729686750304938690273708112347591234592048494483613723901909833478407200368515136695755279377007243688406930032511770091308636370704097384535695498954863823129562215643886093205941006807648473632326822360327633912248834383131617900025107378695007963722835419200783887727634429986307845809915099762353267392059016292700772789152044038571070109883949409635207657844551634160477311111411702468959378640595670361246923365224352345143803113731047468712718133330125896346654623339508659727518092135421581909040899877661834910514885155717347860181676279959839023449547102742733072323512284863348539905970103667736381551447407209244597423862382600518667190111696365695140819057710961958172017776149016588162178499902460973468880612)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [355454698479887032943815524371597535699702399758625437049495633969,332092513108018,83085188219319142924822189584050438204,287123064924724094276169424281807765567,297428516934113639766048832,233958488471912458624851263858265833539,29856974723800044570442618959872068,281706577618392367849553989,10385831768338971542009828029907016,2535598631332954807236491755595,28558900509164714169729300489093196,696981374021534866810227271243581487497301,85080734133488141592428278340436246621,2416744296533735573023362302047,1938474340883302670392034583190332042952802,3723878399419406515654096601187,1862244444553102835293899584075640397414503,28558900509164714133691718383452264,3367337155829680722555200913514,2535530923371389792445954539627,92082716780,36454964027177931063407,696981374021505145368362236227499430133873,2912011598218012602095301137559856277390731806139001768126634531373170,337354147613719981692647766554338773324782480482286458649994215540,1916587937562055419904715625452750540652662,28558900489821163078004112812982391,696981374021534855929304634939154931466393,28558900489821163078004112812982435,227302996751809671010336933,3397021115976288838954561257640,133899181394575217208378531422888168472716719639758293178322565147429750325421,10385851615283155139361445472125105,3783299521305050677263940305074,85080734143412216745436443131925774516,295012730825764712262680758,1897363773656328751365454030937405756205213873119633344707430654680734753402437836,253228318989209752806616308317693296850,215211524946524076824805588,309520136601788924071297237,2265004514635143648297930482963120938238170,2436553755900015486608018260187,122302606976210525231227183333777129694,215211524946524076824608992,227304324917462142935253218,309521022045592425207644387,696978714916476474264982386881187235283172,93547078084425386124579238983620977641053162782952,3496068412215102958068530692330,85080896402660028639841881043818791149,1366659066207492733503746379583384257020143,102822035698,297427631382437072156180724,1214212565989171578701367990889923564486902,85080409446566175342656931329540636919,696978713942881193163225410263440180166905,2476175091301586310109243392250,166173459780890634394043350048433979645,3733781915305984538622388879615,278081128271184132114956545,1290435816017202520108163290028941621215493,48258592220999225590023,1049896477030808308177187356936,2535528505667036210634339336457,20365975771641299059039754670260492,3496097432190896545068362776848,250273620558495683493511442,309521906696472113339318547,302263924560206647998693653,19482031767178800021787,1624356273226471383263620120861,297428516934219192882282782,696982703574217583364495454007518393516319,2297853678904484611162687848738,7160202336488017425745715769011747308003226323665364861230,2047282288028364849369097157541398073590067,28558900489821163023960917284536628,309516889110017677432471861,261155132914114527249056054,297427630913871382464184632,1862074615857860480610784919865,57850827002560726188346,27155877354625513439550,33913100087572523981766689873871168,85080733846266708632088552369308713289,1862084287411306759111644627275,26774038560525118978765806822113613,282921554708838226303336782,80427056746302973590760540080161866069,27748544975168081707646068865155415,27747218061667197403480,30506011840789780536712614140756316,18012364437589522808855196717826398,658863765047480833564429114803056401858912,309521907597321788165472610,29856974733472189069180194777514339,1677034467512700373543152785162905922912613,2436547709794907636436384301414,27586226269962689858565979925823850,29075095441968912056683,162184964378315542895138662998074638700,170160007675944926353579140730567704947,1007320886820101428010386696309327729017207,302267613945190943207276920,309521317193286483294437772,8251972704830270848738650541472343243308712347,5689174235052806355339772103938527711880669031341453263263,421298182894708402114291888978387494754413793352930711335214662049,421299389471537191758207921534716280451048585208277082388753170850,34643504541972847946087474830393763,275159607076763946997125635692680593831,696981374021465531286661895748396828639657,85080896432399607344208680686349730219,341072159919317604138189873556738921939812574484189008824003764047403125621190,20771663541514236550072381660643784,20771663597138697861373962836722124,34536322565486463107534,170161468227340440968850270882579366352,20771663597139435731136911218786769,3644784427818549212905823814098,170159196122080137613480484889288032725,3763492480676610742041685410262,1862147413749195516107245573081217633108442,103975590020780489202352606,11151712076953426178616785884384918095436235234,23192892666019692592491438561168040736940641621091983913400772321557648671425163575789,11419310161540560920952526444180803385414959599,2535598632220308038011507196400,1143432118660357444349727765742275932859284320897417713,696978715322273232442685178436080498786803,3387157494051966757516339888628,1181544793663738137769156596524914416599547,2352312196676745035110841455405993191686655]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3505653368936511390791866675450181608813628824155147035024281022053109037167136682877399067671848924767011918294962688467829865990890120996477191082019730314130755268405863921076443046242003977385425467392261169506020588371121064731233744052078418535597221666480020285172975576578287796309592984808098416765408749700839762605970084514254064368798082887843052544055511874607672432020737200934690839705913781484663852327863435109225869372774886132571852414624045423472576322595600571550461101893696806379320276636432250591229237741358513133700706131154750212380374825892574520276928831827162174267690027396155182092956674655483374717715830569993934878647325172923559376485626170216099715303237299034123407045803380058329718498201201829704196166888228500648790025835421929555524595245070861392175584641536260311455357522137144217649673458880481238222791230380914702845063475780555185678981392346677352668200479572949398688654323364673093223996462010099111718005747467751386692495522170134355828044613253579752471908909552654748714181774780153499288120423890335703821871578906659230807428817796459255484417882536553564397952814340899270352426329499914960260865434085146847346769245343724766239023468532549048518730232581494872804129650962347815917521475573418497019573916694681107019179055365902541360436082494302739205585857619872474326579444490578791775175220912768531449592600634542882826757187338127358605202432092253360151245714349009184557195547444135191837990128123798826379700236310245636050086614993950216625617640508811413546645383002021133287956837051419962988323779698987733077640917595564869792532123418404475290024066849594306390216949923210471618454047340769997202490798942516950492520482303991114937879071895544383779285984013853440033558681286702735451289143621819228681209388042641519043463892807487820024343961626880436237725192386784472146088332634890175974316612421965754063223873188418922413269632107310861970814033514176613634793680890165344619392693881936410333814388374481320503348489704575423225704986942424359452151155631897987751925000297836998847465791078494337359317942512659703491146958334996221451549019376850259940318317325249498876699907703040659470322671749631687343120368257415180210021090604901231755314363393023039324054172203124155583247543922729174118242700724163543144016447936860438341510458858539402330370290844841640721127255942871416803290060025804239248792617419715360138555734978932407686667771316189356597029867236791404451102477889766704584846405960140821616049759445809503896271709507404652478114707787051627938384555498554085922061535093587593259220841584225057278696262674886434973023101427726064949481955472590924524985623708066622898998825851793347275904110567437132056227503556031227109033122813842035236566829328573942053927480833592514681829680591184075718630975546339121209968089137416848433525720118424687482993094057546809938712485030037079407757143551205855449589042159506503523486408308174536372847260106224388575446886389195638172091657293483473135111856452806883243599416298322322720613152271825411622042741452637358643561519194722328987748283149897676170992783733618958657258263749444165114330845418543423400671966062321338049330929716544186485848406294933477941342853018169498021400672433998253)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [680631866995914133150873128832839021380104,696981374102783361977486432549151962481161,30830530399284500837764638854005258,268409573888082134455534091,36454765969963087643149,170160332115212391907878313500628926999,28964152526570973050110250131800600,85080896392775853499801840360631091740,2179035620733156281831045218846,24989077542822864854470064651551264,29074789135630457389601,30507051718885703751330304679920165,17850105160760309445463618707538471,1393962748367875472442148667154574142259756,866419994673709,309521317301526822622413358,82956436016,79291638120817755065834043360287882895715547529785,309521317193427235816751674,298631539093010370434974267,170161224363048968507995225404590801468,34388009956583444464190,9946818448224076266951494919852163209087468099,85080734133479679407415410038395650628,28558900518836120690575755425923655,20771544740387521481586836091716169,1197937505223938105140222443771181164577361,28558900489821162807697973338227282,261155132914114519732601428,2139382847946568092348486042199,17526081796417994928203347501466202,2535596210234580506016970195547,5709671412660775642841675329738924394325787228,20771604173594680392864454817104481,2535586541190810320817108828770,10385851615283154761030480879698531,2535569614457565370476894110308,658570182937877378986816580942228696264553105737728617,1584742191379025358923307434604,20771524916418241695876078283932271,156864157677276160919544403385244992115,1393934830117289168279579051821067371823735,285335421148453955318235769,1938453072505124126963317885601132298519162,3783443383625230885503444664956,3783414369405650210799482782333,5136274677605137142605045608246739308577687568626593158613476948722333,19960030355466986186761991059456674,2535523668635592042461983687331,76536456906851589942263592389483601785915447481822236602090161,3268315253675113473858519581362,1871978128940227150820040262334,2476177510334591968354629731007,2535598623364970281461831844544,30992789678530975202189394372969153,680645826161727565198400144518654738711236,170159196122078928687156436324649288393,4103816282623949280801146951076617601673478860,37782931523471180514063,208704292347160042721549028824926044944,69792323650982480267140126903090026396181043397406,1339510256959229231974047556741453926679328,680641836205882530900251905568898797683489,85080734133468798041895041281553122088,904538474621722825685078044922870119136925619228895049143396044479264045174849620045665289005,28188894899585663484719,4238861455466976809226530997041,1608236341222208566579387023132891350063956418985354208292469113948112332968575848,1608236341222208594553767966615523561836203503506483374300239931215861406312579981,286721506830140507107835585490131549149076295557168019502002614600472384392463539076196000648758785360807,49016441326638679177666645389906668410858539339275802657309615,46773628239733681487927521134197303660357133681590,253228318989209752806562236530835997623,33070874274924459180775320116341931919371143190687383278834925537609753614161194441512770516509357239291030684641,696981374021673534230876503999147673502690,6018633158138431991698096109579894915286671428906378639399023107812579153958583774493043767463866131536036838,76335540623459378021867173550029087079241570650297756389131245,8787217814178607408317970582494298386753569777,1072658424582349537143467203701044407616498,253900692949054346811393012,170159196122080137612975870623984698357,85080734133468798041895041281552958460,3773396000105323967912179680255]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 13459099885582226855360106711675007224353611758908417356501561631635564985516494971278916244606222356377268474989506713505994198709408169196269655410490982566581282769564473980583687439540936815050671494036595533069808351123952007515534835407421470234681881141436053623297312585252728793483373020292109291157085136703143937991412068922550226648437593870894670787597717473360350947222931720956877381158108157199053434455814911811090733968345841655414112560810015461097122367951071514434292505147798402910162602254547689322782488287874632355277617095491038608212487778685718783128817195502202218768037225213481281697759270057154319012669188893281621894001293879398712753168067225894484959039796279628293815004835047693542560720811439359512817496991539304690955937129469724675102269563957371859859404121641101724144934380859320639578012925252235242156208907860851146795685493363109883642105378001492340329493700571834234300502654166234387387718388077228984091087175399303421561448514353068064249714770134351043182749292434736817477906713607854242057893164982293220364653579450314735541943928428053459133268060519488845188656221065832813821076329792324180047287472045599466057150491222034622617504061999120597368511055588334023805074707301206963249100523531671410454372993967057601691273170546352279871910269922971568746564542579428290201977542417690711193535467613031809582698562517061888890740056284829189768462909077678746789438218097340045651341666522112000721574341541037493694136058204919691504358862605639701222497970888939596592158648937637367451298006980340018892669670972380138134377823156679855435893771064537608887154242906536782258792699379060212893146249919761910163075423201454422394347093637881160881708133850173354193972665794951111411934243263481011138685436427799007567496805522186950600334367612033600205202153019793734147460044165989079785138308956288163673367646817769330975967874046620432370882889774045990713211402283842622042995676375982511282855676094234308051346231564630632621383236888307479757702406006573511469812847098118116009383977717015444657350069176124614780351049535312309273502105005058549559667759129727416852002164322414333362138583845748055009458993680733506834141990307766168332557944362025155884803458569193775389383584870562252835568308717957159274160412870681089123281865541544910106061010506307417655359223500805870563868817041573653254116715507634437499415102740970705067723749595453642945664561809618224318286278077792906730647892766984161626597262849040624497874272470515139513878677815847716197354323110852730852874351621930074481363956969906102371985437577399385287876327488105148723295177444124091767655052683840064362971618043639704005004449943298684561100681385801596901965353012247946867963515371829435208367087334444094258555796914697151362207615533235963604860113211677219858378330751494084222610130173001014050499061520838095177298590891547757892443203836873049633180953941624989175357752119832318801693600554947908251841439588001830788712756183067679915746415148884198480041492987229078637300422364)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [696981374021416008849682349984063517508823,33588908360961111118630487132095705,28558900489821163078034899139019994,850137241872465030901644004835648405124406492459844839,90233571833955114300011556284185859448270401979146548802588342927823212750983805520334649457537074447,304444057178484550617939493418567649311781427811127112612664919329,138850863026542562101581905408621912157401950111015,138857374735248181462088999133360834176941590234422,5709671415983115396199736853635734895822521695,940938405446855746217008317796,83565927869654366254693435583032465133173774312646450940265848,14005869892950492145409637864891792574919918973,9318309271187322912280992314935447186106627967279101298050,5709671416650406979207696902906889940396295588,46773628239739663095285784517334235913360098346412,669752800788960767915570952884723338593709,1916577303737940581727798485243998382081505,357100203012763131908350213522829802404208726940825565701675042281,89161234496092217261047825756295834072614939051502,18824235340775347997534425465767413,14085950294283604857050401562357247037972015636516539012798533084373480283638392571391]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 34292984403323853828086210665748472903672416477357083640998141976040056132602642164910113565316875708537321927829037715423334581704873646035931031244983181638363481829996429358567472695631781117980965786864981705386295837408551159577380903873961068423000768815212496214601894539562870034691247357001884285997882815791572846256612593882310876889939106060758190762215800155425742526960108697445350322188783014380425817272779393563468355662452252561638238833998464388996768153659824921357837663109189456670410538589899526441886969084092864371657352356460200382570975057721901271678548034494993756338740114473189463586854762096112500677196938789198912795109714723140523268171344860453429486527541770876432590856507545500258785756657832775356848795879316644845947913519766890496709376252966913841155950045311803845319963918542980860067325614794817180302772075662627276788707193779547465706402182803373774529401068321737657636524660173191159962656414828925536456221297603297046968484680231162482128703169970911766991452264992863688462536974077138248481476185988583926557754602372511050008228849623347237272789658528563064083835011082320720549421159042494665825261025811266763501069049529902478847583495780761425229009635043458133105732422203926979383251116965370709729200797788443667158509502982138763609050243437152159907850037748425776831256360167164902159617248412715412200019030983142055528872104125936443754804745720543246203992352707907617469970957001006781611746851605673159966349889378867976088919561539979251379705396989866090895896116085412340568080030832231450688835792550564655098512581672307968995423764039860890921421569151095111319211091706464225645411616173728780713564261164913642460002940114106311252340944280216920700968489714329184851066338697179148418551938662317583271302563268979494603090403484614341243687294041991739734782239764547674718615720149758852875247403360205770785790573032841749877621967146878376321523382700180114503902505202197763020857266289527342898973413286928620251316369160397003594251420044183340512527501798084982805952707060065118531247713405713860716456191088889972085510102786187471621543993031428779797995777754658946026412534835576469625809055096855769651998157597373333265908281646768505961377805570414751251223283279850501924524583288903069741657002773636564757027585584280566987373667843490723551013302896085576961921154540644459292608512446790693119919788344204777264643690613916364172188119291370367034440686990107932439173784895462244710264161153376678241035655617604307747499882194300674475320744338713658093027389390025516338010472372844080646206974046309240106617198659803988954182400212619102574203784062608312947396788055579169281268462609746426262895016631068555450469581336305196715796793581410309246469972327172722420976532811696198307196399012725286435918184493)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1600825647069092884302737886734964814566053388527483722893113766424215900630959616,3289468959340110905593513518484594593426679812492670886253837160957448,265995558306801545015477802,19797810808779007889715178863642158,19797771156016109621097509833819752,137396409470041825716845828321281601306563267217009,696981374021534855929305049270319038744180,2139398573428091102713608947372,2139382853850444941256790132430,210649694711254653535956398875094741123714427631108601750384690960,696981374021416008845697781199944704378644,14136461714016697627130573522948944192514960299598083672703120667115407239,19797771156017880778713777266509704,2816286168273183047788384110315594000271510081536894812584885181026907929293768616,20320466887250494094117483096131813535555190175434315050096799330645460969,2481652894799024946812481814699481139919675308044496099419437297370865515741868560524284913259772087930477718689167067135]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 36477899678117412684390895811476526602236278253023637915183583384684458238391452600941129624114756209357424082072579913535281995052070487939829277686470843410136214550228082289795451359113655213985895478934254706205393165204796526376658810038218253604303724314258694329951263704057919237506092621840651392846439798427269782242485014363727457865036091441481539189438782985084782906434047929814988535878688136784334924323497250208675254462678234712680270737081052231693493998469075729430558409406628017329835829242537325166315545685492402661183139488122965736376168392784695591412819011702712594165573317351438164325480151694189356497216002290065963773862919007791427487099570456936553399541032041468227055047770770763750531809762976160358931990512633772579533223062988929037580754883580771079539306955667270579265378420924978843898732471776923396471183623494253837256320414573079417577260832896279005665040374653132017956120626519263439381445160352165652130775830220906713405298684410468276136669738298030945352682454037524177962965130409414748315580771483779456377910906047950396453936083314920174904355671817899457223036857516961363496728735658796919095673140487159385267843551832926193534562766793248870751568400786208025722816105569979026907867401113265295325532450686616722568912752892392281852724971971621642671556292962102531348726722577740066705435666481947332864946781311518691807683340135255593648989514969512096141556977182574259494581025989981416209505578113169625806244298533188958936823289297555956291963173210645338255935690680558607022365875274235780876511223563013472234019707441052088199734752947055334231944638909609370843805984117346988601076013303051311563767432481505517069370209455219133096270936217313180151332459814135678255342802021762734228107067275670968917167861116205152490870498286609714732053593120536404516077328306157317489668694212774468645994371062335112727929412628310600501897831800369099755482407636533666627096687008532986330852050860638305875641199262898249137493356499826176442843140542812285305528218959275337395748949549993623240791914948125217928685670375529336679868804509911599206520005315630059158906317876929683899216625011178680755420192624704994378087190878247170701763121241418951347680220945554031077244141603137557539237421144384935976197896940290272045661983499855941624588841237781869809385497039097070454103205613150454526685400890879328830103302142224769386694047847221749362556263376806332041862180850644726930765091091584245175642820176241298334662725921868991510731108048674846110868746937243891238500581144054464335988992979644928648217622709170865791084528119078980154741550599208542932627223147174187776336904749275002502056440645039917591518624106266237931942772444383713704062688404722612172335534870071034395566857068610596447473181781683083604)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2139382852374705366970240092201,1053669613641259913170790741251963410240296709643847725,261155132445660990427252823,295005056259517751550953606,5296855388284177784091175670857165011249405945312971606171,2139339329125873209517441566876,261158970233154638063093918,25714074061420760721900907884742822955044098338735355026884971,2480525743071883533815350600166623165398405363563521587693745489725895,2535567196014909728527961311699,20771366353693719840076122569886175,51427412447159866677166269925740016761135180593352633702042080,5607487512675021014018803860693252650796801550657914367656583059381630895254088780201238932638207]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 83586276610098649892536527114010590878964399228712070862138830268977894050328108223317573458218641456619158453420113722705880831961457882396899261534565868758088295162836958318108329454905008738322079830639994612997027994967524469736288448498158192287628933655221925442332689634772633611973326171184623042335224781824020189137238554299974779122412751062704870495117200170809746731691183560831593659473807939187847626422825223857272218485172976873123982953321384765266081782310675833825661124710234056688487788135799850030641485919063713647541802932049357341695686506782559730415176530527050430497566802177978980218787911737223286261016172928309240707564798880520634747958085365878162422037318628866988049656607226781900305836464160117517827879914111480219669672795042616703528069244531217951827638632821974215491841638855983932503368255028774090984269356031189786677245848876207669408664534599504757720092849904931742626173241810748053750656715751067991961551944473731540700178292442957172549031194401320860194526401877698508079644852019922950136825353040009539607907072161009554834947557989122902897665584329831463829620958164352876919307610465201007686208050221271902778736206803867202572772191539543527713446922629245045826679596963256972708243737921112260366153797611199898761979776549035707849381861541559976804588140789055074392711281967165118535731945962974213084978160358968171000112843890986730954127068855327483436682589452375351782133909238566483191520558994727015567881778037282304066071185751927745082839766976159053462336555746615940285577346455484113565748602678479086092461787516203160266975904774446052817255550854026961997968543602060124121773229636455379128972377764172084311563760406789453801018276972391614917244571778112959549304386323176382245337096179594469778882487053519630266251371435308898155683823780989812994712457482360193916806047594596718005947678090957397805929718693236972553320601213977177583426784989852459841319776291883833035892046686664352750168494373063130900664585170122632133147503225300720425759936865607597986352814301587231244426740301401890108296015561523799848125305105660455599656275357908202404715847085480725537102916843259693671237617664051175830826428028625044338005947339403672391973235465456265371617496099152830168704860109969116802424258583245562974457244200431847823590984658678034435257935036953039418379188835532395301987741688989440797783897301173831139328145720557827206417151966564017033582159007244206424239960430520717511568698641779866185858657814968993545181859809218882801972386392973398878195589348847382929967336462056278115069448500990791735529424797347763363936874699316274060021340228197226072719413798226553544412697963117436996757114984267096398266305238557805112345566426824340010714740829250564720965)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [25714073977612410830797610943270719907761564859585559282469433,309521021757291680311757393,309521021180690184077527634,42388365009856058952984241292279078079973869374053,5174360963117194696409209141979780315047676519,20771326816993160454655685795007163,1951196625802976387225718541076,2535523660517745601351355517730,277818063226809448945831058095985019688,680641837828663489052670360903226650938160,25714073986591876890558678472714159519970407732351608826514299,83086648552810605845092713786143034239,36962713943013469987307263807331964413023148135617414571248517,696981373372428423970251398235828385762184,467349008353113326146757645041478722098623782207480463829192035209,1725642291641725023364759824353938504380370485017184478795518269869034,5122745332705716884484113966251762653412984248381809116374338325859311,4745306079366098334934340360216014324959274974546436310322500271361014,70710570802779470904683174745814589644014770289551534071761918,696981372398823206703493191728015293697023]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 9709950358404598749950226652908695721591694277820794615003567555599718997279515689263067337371668903715966819475678443665161139008148517722077031244669465054048626057147865750822406723650230344510184690897165750158375768956851242657702688068651902174881555463297127253525488099456058595307215154782027893748052479821111437170643716548921787931099153095558723557500433258951908569610767815556749107469310867938135283176882823696056079519733058740630655091712391399999314391574984566509746004066770455665447421579685933523800075830180592789056504082508135178794882969836226553604190031823453493333750192459440084052132860347682019948586294898091779133083831476830316009528114511268508381726534920267390873610193010613954582224404280096208666727691040529377219943380189473817118503226240667428101337889306126920288657632176701659088835882006051139861359329256143440832571478373817374981408364389587868137913604274123383462447125775589752397824971091142495034647742134437098926157348899007888056833334247948422833228943708677127699077745005732147002872787062834540261494172079754418240207416695136146720035153566217118506682771848656099167048004641735380937080714018811270929340523472539028641485288451337698574959476595428908111428979624197574226417997200373222713396102074760893590865148568675762768646902205611060818631528612288832093716115240772944322853340868327185447983854060747358633683026445730083236284483754012993802204977732727184211200266938094487661813284222761781267901367142203986657435380257837903149860123485736323642275601092754905150009345112906754234171226913087008140545651309437870717197245914836564233675720830248078573199544977262921234661346906595440827732729871252063609569642960453612699119159500115751205929804285829386927879648706640722037398409601383763356637062656939542347471500098569338722440761536423260724848081702796175471914802801246799234227221490317800483862248899874052014705350545210019530305174620034265568425702637384061886297083229676447545309775979540420441855500164238365884288539511950809325494483355709258687470315396980943164867776285829468060490524395531321306857910882345102750714240612322304811341901014930756077621212353016702648376070290746703653984414622421150581206678670115760834431004941729071459819594808043330371937787590657393658348182534134265306184397671155416124525800788825659924170791665374008491213643605606011678832476468826080621877356995736761081578580848707964292525388960235865392677116026351512870259184192831280374890373940146299157735606528265595372489967562154559755681124983918150914480230627951163545196669199139797666454683371159783294534050661581704325135794986233493530845825173857810508680776805722479851955098640210150863620515291980542530404406756832783841658680151647066791420285350586274642765151872599932009432212836321670387913010359771336356)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [261145687928841642823142596,25714073950674012651514408354940401071135036241287410650336526,309521316328595364503637287,3763492480676610742041685413160,3763492480381246611295070244152,43591333375560610512985194068620146272556210841068189524577662,25714073917749303765723827413647789159702612374478562322173382,469073844055673703655165402,25714073890810174746397195191178683526796367543793633303350760,25714098593322035989137398324219843509602826735582709356580337,8631661474948665881919332286806226122509584748166645566967,175072593667424428312859034602030013215666789231425790075877656079277935763964925406105087]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1300540118653815285910766668302885029901401016560121393626867288243392552695363060943303316239242949359329146178458540118510879402133267524860695652607537217745284195845675446828686584852160934381194463904934501836331290913667398333457734892739888322555000482355061513973066891201246625400974173166904301177910461070847456275074670561669959040217578250910412724568730868272025521257081270873431940639093950540798726066230747527407472335853858708766718721553366817496607270772363232375819489872062126312654836760021582990610645470109976614860187343198427215684120879383349837915179796962500926361982781456544093217844806122047772226979288322688917926490670313506674889617276534155448794719938926224974141465355950943221235398122928778998006418452445843778672956045800979006349790360400264981264457928440600782650093461587413613353686984110032040421355624580439121299466051383177945956116519800354291884013538462050888587127665683939575910039443909151436030128123408065988004588403804366874258648178765313919041666325878338108502859639672907173859320798158513738810285218857423427230972507357338621972119809080802863046254462274745403197341007103548619418402032448626549984252756726564187118789700155553296224440715789640097184681572201032356434345562548310279842844153631226578073303833843862537503301924262363007442437763570160016362276895610266650033919970891354640000024727024545304936905115007227562208701556815967231783436558476111070841814594916094065963912324961039127853937395798006751027583408436798612033553531974500774000943984981402662181225801966623579139426960042940684418640415721383073926117609447392931791124692502602783872003622970121538910923333577129459430846062201283906456942792597703819320749360128654793961830461189613004973429751010988344123298927425428875102686150820349234398192390561360961980464983813007867324345181584696799898524798466156590053321003010364244157043331601377348360517848839802280109101947003753301788790726932195673149488806802341564311698705379844965099842441097258397448208658786890608353905537884645888677157020622141060123339862334163481416284858894793518752239048656806993697806775567865902100125144252825702470737677314986007562531256789202941986833044087537226898225367309435192809399195792790864022554354205153789726830218599522521070210858494381117195527337421643120555471837791417946585582435231538748959395609131279900956434799256171959999323689791157458044226489046141913017615580580860299981508295291921143143136551939995395039157366407341827491424128951670596320914661431712810047437459888413637909394271246599775534623335526465990074554976950776496674832328497209326680033195404976214369917440099356894455075774141163964331172628668295268745939159658829044766521533075381753896960951116040967187246589327693242581369552050950110012457323451335516909924553)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3138925035499288909472313866110679141454634709933867028022,34977260815278487686712,658573469889313682806670181192347412894697571190885963,2535567191292615268062612573776,9679220394874853754292838518669411318502313564,3549230175824268893,183033650995297454275202366713296199698436487284432356637751222355571986029435075833515630,49017397430244399458362390012383888445695937871324066058227327,2178996933336257329013024509663,10151909010954544653615274533096889232087169127141971250928,70711110351969757193464474875387720846989822945612118304247654,170161468227340441263691931287271001960,144231623334843022827551643220410388383,2535528505667036179848013303712,23965343841799105663760902994301427071780289067732317884152822611944296374,196324096752026508552404378057358089799511591873265098451496936997175888859113,28272923431328422645831359290351454961772586045686864257333371857403826175]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 28572944820922032195907603662727116274572794741548554413331553060269865229940770007154345654201240900879342217563406743065230241434351345974845223026201523942873433095329689428654694599864564291926940690329741736602261452177791485955848625100837206270211506204311957286765614315877406586330612272048877388503374129743896400524147607244644128488688406342817647993972210168986868813989310924794485181886397093096729084688998305292947900568290997088586121805699972468522814079531679668346308503136134963827490799156319089890974132021710582344965303934328057114801723397726907206330397978805143881595223121273972483807752855553285650025146653795669290101220562700087184963416445538013228871275528763888279790466525450136694233549699683455049623971972924610690637797754525048749980147871549858131870606925995714615036441740071294299516528177206317780443218967886125440617277352926061917057820799052766643339538466073066019776082885843953676669995245231504405282505938570641333927382684026350046359006958292645673484884038503670117658608017040117567378673905787444056785398347756583897039069039145469324088658898013672805532462802417465424408210617461049463034185084426917539276537318002911408724264437493048790306767793223708381911756929205251462043612910492927070292431904415934374133009975627665017477744001256586460691891756578437419254704182818885487005462841432721354467982431949155486635492697232046921205052471185798883159601259407491930053089858107685024443350628579725157018479205395921381494388169195303794903622648019878872339129114337503427688348422835834223775510794880348806758682680383603294798475850159632329242168031877599712796019093120046407877848169741424120496463042879553676414556218188302441644595712218051459568437929640558285379277320537518817441738820321866086713502432009000548131115216075039160461039162250807651658861430220370585954919708470723152129463359837530754282487102051514257948535767438723541323389727058044489486893658957253341374645742751712840825729362901484113733834890244856290433561899366006518101716831997412988182085204755227624441836600220513879090030207404699532990332293839373393760033587762470738466668663644338283307109712165832606216305915203007324444446153188825522590530303807287058433983169899853622620808389169015871336518578779202084408100603604498641482029622436596818115472312303597752703564751055357243560945872500648245200446801137700286314025566967747346495567401933556741352398339180590453817287640214228622900787168385140597430245126026242607217370412654403823606766360718010733167338389527019388467837337037955901836749765375635661142768152654919266355029419324028707801924553750752233037655639482465021337062955784637502457766221693442273205865458473720283234022323310342518579591661992423514651124722739908265671148404595327821160)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [550786627831498386305336411756399472129993444193751045,1254924580598491636983786674826908297325485457481689957450333819797178674620970424627418779702,5174322843515676861567346148466867138154090553,2535603466890064579184571404349,23965343841800110907275925055829844946229442367341930963317497190158848213,15497563588263930024928101527310550,117877021572578181025999169875580870239147852714107813942799928564770409478240595299684575,166172729059495779901203433767468191974,23965343841799105394014748672885661371147361444401222405621845931281764683,231608474333928836350131051585692868562408627619011540027465086708086995571038,6277835138839203726278978996409780940882912530005119095138,127328105318217696739396624351232824512846963746038146316598033627461460355087665516138854,652577296544666476773467933829741529648101934502564201,691494980519578966802372186125661133754735,5174322840856977451371709639765039052998988146,1248234944433847843519226348236185547711002528199627165,17930917886520873924498189573738922,658847813987012860915527488245796362932656,5709518950208928758044577791480971558163730867,85080409585220295445897991634620666295,383170293290853103796066174689722417140712127477666257,1897351102822829369303867863920083766092770559221540860460577491823796085450527207,199041618720479009990220630530522893710684369062350311123956673247671887483391]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 45902822797218349456038474376098741148670848379511364825240316340680826229334155476033650495189215272941867159522090921914274286321340044824167664886409935422857716202559036649463778242919956523209341766955419406044568043600941752930090199743959776019921040787783363796592154863091811794426886865661365707315775603808585017146672339130378660628462685075398428121696090002809946362549334551862945649867961037811713666554336568392588958764011124104739690346801224183339567800633643708089038789489826178766256364948411998432213991712867897859826597958042014232681167275593114181747804122384181235513385325019609999197451445251020554287792396531826610041807377661805665802606718021808770491181649535522749104589939287493090358945580899166118983827351058665790649809617745848409327786871144103185302322798944099065654331322261373905522844908683299914680311386013854325799608588833212298491766231855097464104345866630288302899124982527262565672009583085697646191258337485542456302955471117799293591619148881763484162664381531565894149902094913443361697168912248967426563855772780235825107075170215907161276925832718277364208625999991638047319151263898960271887994549097119246968537960519823215606845052131725925249615823265328337541216056155562823370430995593197269826823598596003740961695685419682448066538734163929512007887846788362125203663807624724672505001110302638477879954362818582480626214089020109652522476980986403521550726066213539791798923496436878121218647483503087871617834284069286881104129204260338715352747840590246559182080407641890007019349196655847138251976270181286729656866159125979286231813366907740758585233253846885253476022688100616856912225600337489420286678052106815398115141246762081267301182904262423429201309457065152938068942639625638328306919415697575999789480945145946279611595764583876172070928130779822817529387045107244796720218688922459799904877671733902440719540183498895294805918476468289101902273351606455347616702161739012396673877528964115041527706032953789199369267172257546069909558866174626150703426339584754373904504850974281509947950074850479505109194189331013756415385320919592729565092354802562748400982707272092881409904610197270154932616452325549805741581693864416204720969458586158076508417584135185940880657748391425939648089489169570703525958831631515205368387821852579049787876423996681112368632956304319389891288893777505602241656951830165873598830422572011380550994775833649190590779596547980016079910372509316967083066315826630291997256809012237448550432411187051999936560212595705222304571144907503588547772884306990395122455589159209238230774267709991823143011241478208841077465098312020534542196257758828806927082697640230686041440597316725583268108871118347080675785894427539273964515976823024176582187461166035750006586439065423257568330960927931789408810286294064751976)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2925457011938367357667816000108112960020598533159789468069340427735579,1363683448863316865251285668318078126084024797795642767915716477376857281992741421,15542714821254806096468112311056059075643619750822089486883969717458211671712222040695,2925457011938367390592524885898693901313210444592213334878188755899047,51428148107908266657115887330741099263267910493723018694284022,6277850114117916709369285306512331933640334888129493652217,2925457011938490100982542227393862098877804353235964931455907820622624,146889105433998333223252986406489183024,23965343841794083491941094402040068111408279514140452953687227135546512233,51428000662048423869508275923213549414223577615193983731258218,2925457011938367426510389124942964019086968893427584825942386932077451,696982703006072400959157512361247574578061,24795396738501280453518,46773717442720457217778350660207326506806122271638,4129879201086446822857483113377,481944785591243121728041039018267126032045492983452579,170156112542091316681658199807118726058,28272478493466087640663488698867477736635912103666383957780877384761103289,3316458526295330705501480071761320174560198628174017359698452334728129,4605757377689911298488672196057488962611848387616364888545666857804897155923254015570219226750702345655833573,46773449817455156116816543194929392386851092190185,295012730663685696769381357,383170293290853106454927814451625277517083975541478384,20762933536889490250865207860583571611755508808100389049027209474813481983]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1027223623399936153406703700288947673768821639431814860599937990148401716102042254880208664780776981933783238797398182857063701134629640916601996183856510048890634129238845799510795584334141267853781080770135270514885219538573305119408421379538007317973279776122340064620770236655425223635591132885420837847326228177320337430858486430319367872066685283444717177482804812493266429054829877803111942085053502163982804931093737330669113719523539319360666197687079461407242490679733399366362010518532222888393824926386860812881554225533967876575136594330636199770888750266808717270819388090288969624087777362870718810706765276227234522044125970411432103288705798762850090419349333334979727077243519804448223998359791937175881057953770291979713240851862270659461969655707751963236728128099237174397769249984274358369951335971447210731238587100095558827422766829718683741114094837434911347942336399083954158150412082696312679687386146964914828529273109013133196041290509050442560713504569397017665522658162788941956688157340400818842551399664777110803594666118959694538971229553719078810917745478529334166242247771743140132089041699872280727514110439319945226264843212200523506736379838569949593755691662044790963524284317273868154174462201054136705504237375235264563431648018632933876819136872824031921652891632118221795146049728303356973208611179352776574803490037502409951311717081165995163419193529030343889833701589312423370815710383244391709840745745391685212190069261623657535147098564206424079080087567986560241482838287989142401867918547166821763637725335222872115796272294333663436801253993143023083451481277644550076376110935101614902530088062920400643832710460828850149825378431574882284279298089591529078455010705298693998857159790561655605592198519188952141976026922326951478145534295889304844134808372898706615938407145173323439525740998935499218143702513093235798555969977915261234270246023112258591853084428452689879786348464881181230856530646331646029085770759546088744333039046074032135509340296306303437049747827026986464252132079534661784941340698964002438861553222631408177846524530796936067292544770048107540526020850327151864405434074467236044801646834248213941260879864740413184335241809511324841393518111064732381004865915670964423578249448946538601933048361484977090506692757755000541920386770939051990948105780138135044684331865740089085135558982233829784956296256510076857469089372820224475099144002124364947641834480438371056057720110617145722576845395683965487812518397815086846577209307914023524553983630087215088523947712452287510531921770881732809793809259281525137721177319973294437332551260954756449081979086092353083475649696224132922209131445383898389710755358700053459628027754939119433848817548280194599052191127516799992839054457984924400422543002208323226978191847697351169599693157101186)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [357111451652632730801841672458676847845641223175481523116335060141,1862084285050087471287615640750,278081128415299336834929849,162183422479377574523268365508885370054,34536232504480978457800,5397422868256819770357688302587926526751823069,10571228424747354662625285058721382733783389408,4103816282623949518489261861678327824063550690,24296304147086253102354258818514267378117508041350422339443410782506505490,138256263751080854946814046342690133269,2925364862276473556247363455864700014932097222391777239496999385322907,20771366446794585816978292242797987,44196117424809316108058162411682325675753464734622476489512396,730409567712768916040561104438254665990005277121861083,5983569058787383071969188845670426263829824788212698633706,85080409535697858171204295729114797548,3195112441031886794154960844714262528024329150486145905328129275909629,231610242623515332374179307414630920907610138751474373126585291231896409757183]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 733818084004734058125996820829817467880873227637637329627347173852185985946543908640600648348837835486213167586805160109798918849059772442500290094448994479288903235641074730284449717978096264561454582441543694620818356255925717840920839175418719111070922602506645566968130043258203107665165387097250518701012054645532119751433248034075072389134061851725332324081648348978477694287963868671870126249141552927791247727051620292642073083318907853581659774706898308059854122445672631993608128709496058505040710320564750991403851448777105324208221613826758584677622061041399165102824425060724738205086875653079870540960918567901904589682398736110690915251232889068985250423158492725542412071781538309669318815683990684930053547591645435871576098629072557777511574912884768349103358450386059581018073319535904898202043773426474823991259707850267531914993523401468500204794355743734226140618301036664423042781657134061061494653798191203675092872552753038978927019631767798927353238300747423879687273339763835543340280146424745150880742081068507384942523746622156161489773114428194442220477371165598637814036949657093212616527639864988422369988574794113571395624512071902478665991044987462646028504107000270842917096987243076981359476219021861860915786218470496323292854075901806821201374892626027854856129150935384856866933298901537954934031853774064785740813560097034458395118893521401986916883979879659979260588755886189726356502865521642449864655669415945785601451217700092554869413619134352117689289186940359441205399146830825852821590128353231173549314086991851130908065823077528035362890283876618765138124080613943194670288678601778208936891349795213320487788411648430312159189032132126128421202419153888024196551198409598345105057753696819911853052824594412594854027520991276259940185677427078585004784148987251617018087305739067545189697772402728564216286382324709789799155623270536692016106767937012378170874834244885475838298434216790410996138624199211712231477417467547553261493139763896571381465288650756174670801769068135273112380114178470320736962229365335767775087542574050037368213192571328949033226656016333377453373960180047022338016174542309011337294646416770396486009690824139221562974866514624082606222037091586183084409653981090994318354760679272468445466190500538824615263727703965640779365412984320516370199650014217800928355905011914753219998059545470636035916912756528340214360480426231468727778722296268707910252801216073656323794360479687490699812311842389041557147268714642868049837346001138990625864972850100895667121789416710426231984819921074704593164382075021286043312306586963373242712138087045498043386902747394724864110471128930092113367070574234795032360153769648828257022845339759964517868494017201143755400270739033972274214322832731653)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [32468539656637070857773,20771663601974991489778396503758390,28272923414879403580785625787375730762698808050440509800474171653265086014,309520136421534974927132223,357100202914512806706957822877860646787916918541629113912871245578,85080409535697858466352200908467623692,15254035992299359008612283017778957,302266581756288517379806990,79292173491172949206238295129131173023652789540628,357100202914572670544862940088365790244705030127128813937547958258,249914092160051262300564501499555370995,766339124098629149746686905576521884358236611384334325,365345805887769608579986369797113603009839258638201642118426548223]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 15669765451853626670723667491622774419388451666406436054649654012425993509665668218039191634288203360290360392637740364070795854329179434630066919558413672525566735333614670840383417686634125259360162132495377093090455624432273818620120675680472969813507297794825798736374958947562693648445528926702507658400372995238991671014055287175946287183010383780251576303415183333741135191910343977430350207873500253504475683166491233453646740046866181058279154230812403434829737063215537733842308283275915295155728480272801721913571068672314234576418378159768856111550502049519721529524041260707041002459909463483233319514088644890005691139025148393758714953787334041332791695370005592419535702890768855876248258602371248849237648855044685057940400340987053416158352711019605927551305675432786969897296442555309028339670459527948900698283449085523952843956531613771100299260711131653679085798240056872982469064392117168745475175012739878605130625305414195367505863151055772067053783157681434012829920854941972814485513106693180180149943992016967670218642827047902122315431267356711078395821278008476569051775805606886478273064412793969884736062626049454486237911583719096146523541432833749788390219859077467570195666187120268871965324792112833114787599481929438404139919968475046663590613922447633335713351043571916266822495499628880102271487962443402334851429272954289348543392705536449333957416391790412835368853837150397951720770075291746251663249499414940741830264249040702779197792827196693464657208143193115127544084342343528725263369514035414575005865334901458874093197882041909620173152477951660187637758945585717012120949863031013359498154727040063569977552228421415971888413162051509519983755563490273842862210202633918470205705541367094112297037109547240066811943321442221971458668764359597453248649895257398501988833402299011275759494055588243511897683026629147199310086643764477420501725038600478516100125443703656016603674128942930718950235388739100215803589893006766402491408171490748343285318135613774214492312233672863263819889816276638636294608846726602817388709530809590226245806073642850356910497873313544137323191619687204793320171910213594927125496900434987212747673813874987343756007646978601264373922434980663570004303369350280524111448089397408304202160190812968342221036476007726601561131153503060042456972983836158696025950893114631033482970716787092217871671049756370488041653386944452057763667686491012798675560510607342533514827401548628238560857001007239366557418471016462690201239029674294156269804013986258109830969589500791167813057353488929788603804340030795376739004301594683824442654678885998027630955278211618986091753957157842435217259857543614336088182509631800479473747848628597783631927829958536192778660235415795188419051935637657761176227869710248)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [20771604178434959040322799882229881,85080409377230651776776980209253406909,43591333363587989099970437362695560122944420344046790132521195,10385792179650617452506596967995628,261155132878006552507341044,2416720112407803767952223394120,210649895578414404207596680139733366553802795949492060376636217752,210649895578414404207596680137074748293046568866294266623965944268,93547256359714550323128355225456792172783081380319,19797969265108021131307258585831907,646588792515158420909242744852110924803678658984958439,1862084279737208899713297308136,2535528505666423584736448109033,11419342797407276596376876159631574066673539563,658865095573719212306296994030896693795309,17525953121989682695357399925807599,28272923388550928929159202300645181210156914346593480348783613100340304375,1043080298726318723726956673077292882327262226933154003728056755031659368132389320369359575551]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 45786384275009101656732040729500728795707438220586206870477888945695641244223768401217791272454856560674103503780272417036590490869711018320900067161028299344077989048345361089585052027263911213589167364891051168949535792612835508241908005147448574492077753018154649880734322834548976965526328095241118446880181012149694274557579930992895377577857681961116728719057461444010560397026663925166100300633860958555719813426094586961728625967014125573835539933093909679004232345040139997476822790149239987543887233199883083108016593109028798640637621641852168678787705601700703620543997337333868918016222978241116518152370116315788689284977892823499496926493944571670155377737026173495443223589365099908785491404870362594686741418640847061533228926692794575985824322002238560647543914018871936636056884221665891348363080673538395124671101443395535793641699818610807891780964868359741508639457582384309909529980755306361126169116009797412263624644678219537043332375040430547401950832885107896720627897703805555305504216364689386972237789534795144403638754548927896370968499328866786556105791809107175970103997385507224223297116461910433382266022428287075737901548724009832112784238168568953250730857868904283035388487438317346391102751219807902236364460761613558619609430938806530786028386790813960288905950163377149126251699966469985186642093967431709387382689990514059969220273977199129409887593450836536467480926042050127089074700463581865925086905963624752850177477839347470073862121066469171686347550977833774508720765704062715214290630841033570352815360580299104155074057608300361611818289770607016754191524475203034542286702736957017714276178802018964986225987646271073310378585886001690691869030178035378113816077879754956001862802167974072044686545838041295330147520653115077305308575583496487636747738520946521656437941709165964602044539963089287546067275349606032338065184823969127688175252179350528040605029808906861108706076129366370538571204425032671463490177907113872922591368372129496058433691707839036221127175174488669153481151719893405845406722096438567550082729923748269957077298145238043838137710421713481793869912164550588662600793676182017940486318240703408490019220369192532307207922583861377682454583621952766091063386973772520523754732632351948794423310235945992189665851079140168986354465287090210859049168521303774369592902102194089219171843886056738801573504080149586627502078228710010043540643233511966713662812826347458694175513870166609534253647242570106954381107335314865026323243390097820498798341215438477576482984008419693872025735622976416733411150296382470285593044610380258795903953952765271168250120404817529259854686852867166477151093938919241934943207858452558071947929523345136290332529018664925789946611105726096057695229545609361489317591342549012520380595840206836266990)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [195413287063170013754631284711273362944170679150446624428178760320581655485166,696978715159984231752573828543125293914868,25714098581349414576122641618295257359991036238561309964524288,2139382853850444941243904973571,309521021829408666232445734,170158709324407545182366215014141844265,210648890408459168107630927463826252296651796600829069910564297650,1725635712034393209489195337978609548688102667965439977752405756763077,20771534851374907582130056791612360,170160169955086836293912956040779619294,11419310148911515955226479741719239709822770145,1725635712033902804929076617790151413490094457857026435150254128389100,1897253395848121885008267924120166398832404355573232362445265263713213129075088372,1725635712033902804929076751616400676156773368732992045916056329804799]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1074352848069781715665435270908340315374335776114719018715227639699644077892986124200513714358419508699291783272741693575760443162355512122007728629229140781055828456698958337603447970797346952817952277329587003688228901982771233891298568152902827646492063857930198386729242034156935904336496726595493370995410727894892598609176453198055228863074348831037082151419842727833152961521293142200621521606648086310363050133973662347951960925173099639749245149473763747768325784431236974462725239537315999256171730445286861395643936711678171982488539580383760700309466138865833685431615239494876703357183363602867036132392516884515773338767346011267748471001077890216139362216122944632150721887312266194249031635546840092684670982895135562186863316922405395873586362714558080454150639892947126263495441309032446813506989472898149012979113817800356320933327035469797359805648809348379384345535944414156145839051501498830234195599313525545531335133635997642046122056028226909587048448323681919807039499378918844848324797891749071562269519590028833778953376425459722842474811686760181952293618970953099790360698291671930476067099893592927882778509809922507434203542707823201037057914561874951221576674726427080412780293017638096685985955696018543514100621978094456208615775730111109736638677332536181136579090550025724301214103868923192911879463093492529570631799811373944427559476710854423404025749502077077896884111428504495156151684323821522582126344816375146007218292899610882542149563880975367267566818569411333032937138560121470571274615425435617377858381050531419529592057400665406170016443586934268962687322214939761813112866953100593250145883966350086745560690622794915919661294310195034115869556835819838465509391416259595536153375139113651745339191522169295249375596763139032996110970583321800043889012333124590826618226996859135690173346227766592944906979738081920121476065786144948822320086612991510718077893762532003908437649811252607288843156797209939415127415652058924430731168835149472861536806871804071332061409862843839912734797307504376435319118528522235015442775974837116493949871895227684159635809374263743318545601326995280250287660923780559089748639486789994238267583999170082325485532970813069903653857677457905875937237118090675165525657161165204557221768214713337671310819852498138198832322653559877296091860365060750407567099587453350600171989802708721715887142253683245475723720726972677273989420778955562027432186378073002362612701817547063215340729922883238391109890529214781016957129698583219003008018051310052244306371237572503921378933322598905344790291664834093575070403019019230305187695058765792939431743253196317860641202600936656601965268436255990671733280318333872241806775779366621079569931193570708250848781939610911291424081160356106804)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [25713975811095559329510260256968945907008615944489813552815257,696978715322243508581787191930305257692316,4100168640143597696259904134301,261146277720231247856032926,2535528504486444453575875583147,17526081815759922472238680201911536,25713975870959397234627473420730663451347284641983590899801400,261151591103100416586177855,30108635492477640695138,309521022099644417903320442,366991712130562022427377075989940957680029866998036908246768704896,1137989315393153924510676172964282700815745,115805452541638555769316616851682293737385309798267726811982206889342164950415,362054393861429082669082978081161397864734821044059674944110747029,210648890629207369296283801348121429363452866553497763331894042018,25475964284228668315065503156460963,5661799448992263579215146218343916445298896468614811840071839286451627,13114200849323245279850492618589912874801818744261114372686744412422912024478302494207]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 41172309869345222387507989901930846099373887965959673292591320481694916981967785707666408137385660573021660079981180224870536053347534421509325931140972942941294892004311930841482166876048661780695636021123921931935248290835898345057618660507118257163571588886996079583090655025639712315353932303462009141593112494146589709320454119350487384507876317073460430803493507298432331773097095752960647256587233318218401717086597493703813517930361979192311520668674372746018244122800384071340990021513645935905396338681971945733791730908523549018231522435181457522987303973304694850026780244544507354837154707342553017762815556718890624983037651890637879956155698654148596411353506430078098853737481204176160028917052380061707392327765188081376582514967409559336521587906475478405540386214664277152438436000738081817824475164813784780675751694034953157315783992171907566810970260664893224258747701699895553099005217835496149101942857743602275466623747533107144292091762197577920490426994435122156130894761396740148077265678336152432758370752940829149711583321039726060688599291331558163053867103781712804659839936253050551570335154654552668835134341182109441390992622876397160202041121111488800550120174722696384693514846637067341370217524599283669841093043161676124136358316977536559182588382064731875561807646925788920290502048942947234763706602061346847079525221513198617413237522917179003900787245036862106995818453879248210647479524879789840441363073363558305952727127123049836614817510336741345381925042756500972298458111081120252351388625548710710892867167100685921335610750002653100771298241779477639847846900327089208013805335270698789862747804131364551301972477976804958066869623700335706520984489625528949211817429499486504134033946306240875314990999883631945535543029617349963535672921101345325798130228598982122383252627299123728386230283000627968293357943832463422747841182457740779535535206908169921806171430853015265233774465621964845904629241934331747842187165894609186421340091935538705869169956058757288011957423056849464440353600803862836239506851369607330815229484145716791606483036062417578008743371644621459821831141043453567467485193004738255605237770227161619089242823031003829292823286657908608958684648493435377880219024486216871564285814885646465689623861743309264768557893341442855089093705917486538549558902611755838982296061347950473851546861412546659642086571650728890565164444066793920390109357924179826463676070797193683399189914415761870176019294818505658453827374757021512388951229999816552985145322286978879633930736737829420588727593419970240094709690817058619307275479283166041409036560265822865948356809419722252381704484688227015615056652742392026286014231140481430338036865085198840874703676050250177546662943270993482491138726476163702577072376502762565585)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2139382853850480939254598360670,3138913062877875894715607941524529529664137688534474972786,1630548029748488661799890693220085273077421346911083051188769411917678674438413954,92083707523,3060328028448395935784543346309,25713362872743050879084130081919803327673837146334717458931462,210641457756040124197323692229813319108190182184740744477259751205,4326823743913851750138608859152325692061540159,1393962748367845812662584252497439267774275,13356797316840469942580644095233305688718354702746211407069847465768348401929457917825,1852872459586722184049730558456254077907066936492494743311860101952027762180382657,27720594813064710867752199494360627831794925209915086527893966474411663308,55620057737529028064931731740443536318150727186826509797799536308542326848066091357883439016410144440627157589986,27719138969362666503918463306926052041509146784185325874445667426063769571,300473368580545264503570358052263271344805358845579230351795481402237019793846448674671434228292474518501597498466303]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 36576002032462922272304114522564437635935565486054883518683939997916219302826859596010467897350463379863317222697396740214809585189476211549191232514994652293667842887625019606696130070851358467478638453287330624982674528846132306593006096960538349629778271406310633006543536651213211963173238517952878246407187779414237637007688575339142991926299933434713123003709438395614835249236112012077048413548391461039722843386382836819046674464683209197534311483661668964430721763383131420508697784069927141820818061348602778199459120170203331894597143912846330826826272401085207294395550478665913485687232894268636976778283189822325318021058513495949503823082747700673364287308947729607734618829162361718311447792160036992148705344836100236051906217447222428114925562224716966993720975437149440957483934225030764684097746753855660220467438404655975008396979884064168699017580061159909560760465734539091049306377494103154635034056204640963633452657349392957239847266160265081657225525622314709109303516295709322969920050460845424835868661958715830130836273265869262619500420858228679316682212031423764991538047549569172629507190175772116920033819273208340772670861305495406128250847380148750279069873551658338614766760678323063731040761651941101062879660494868004860626014670143527701486083246628794150626177133368364298415946613408540455740668482047793975093409443347683016374679366328491833065703416025736891825066730439105092117199599959039376784339075362329985354340318819915840623257026830432000641883200987652965380611809539044587490075078498971283645624670798107709691715699374730124202942417213537420677256769739337260298867119706733025947007821777268453126569277871196290996639561796070873086332027436300121173847770708238731323608897115138098645801117808483704831185822262112882376369946265571162195892411760248252576299082482111244843124801865279351478712156993170549699361422919122864683584671590232739124098636498946662359682572133386498790610819146347115023593591257469057472229127959141653637081922311254885650194692074524110429040189748527612444308997611179151993072662911601712423195090892327486582556969914361917709081492689328676057983485972071453722325798530464531887766785921950758055328517635352315208307692613329064684929709672399061432776122172108908181291048367013303727680981273233198378368569567126820529341270997959395879399249752597544753748512773832524150474367060877073941337423938461608223153652593586125582167868115899686225703089906927938675851457135539212247305903675240225132587933625339578220201105969096857271322882152844036106065609411135569947125497037340606328403677663594994957588603504511083265828497380971296399914492269914269678329111550506851476553411686862814211370468634668396114754967932571552172508789618402831391434512986987362116)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [20771604159077386513540159051194503,15543159560587322901146519598164401357675858128381282437071318209436107423075017318536,362036715679239064640816526274732639969125862353038499417554313450,210647082529599590782008277555271711185509118308761586403811680641,3397018697829501700118812451202,94768062868,143572607906006375960495949711672107419,17526022453877025374696974108615070,421298181423500708801595901831920463747694555443864355983619154390,961589410409941686053233787064129945319284062292611286574614992143839092907602907299853001185,60430044434348716751115112526578204275449547325440692528030614699629244869164772007357368640213508607]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 861284827298677850256657804195918069339449854655171244904185180851399621516329748353387344593877262823507659284982193680635934914717629588630246251014106072714048879508939483981368380190915195879491678806722230822784697399764114279929300330855261485100399720147790489499490771998574261527105384614576984894375041062325898071993674486575101444601561609350989005909869046533410541928148132313476833981001910482500965521351221167076648843624562291890883001834493218578477029715855110788601120009447827359699777846719554468826343219246163200684032265301012113289542124843987896495434561259269529854619125630329702226301753220166928311179214384296745117447675880897819317141530212342683166282195929757142358495070847085005191430824631268099102377809961149760281503957910049171221226129165387336859411834056377274750609887244509878377040691689971688444538923959702420776395804289430764827141440349240631296083725056726306269843444567856335903505991977330248628457564338140526857852960880580037967931155227929146061979770356199098071129306154086225563094941751172080192062030226602400368910219481613919836604414557563976232481816816346716189689669781267173991277516991633446274392798895864338003822289810846908370464696016553921470083447364776454024425231045263080244013181433108157426015676958176223584723251259437567659093632314386642154440054897135717390517292469035778061690528171713230511034627777481146909391117289751506788460270947719582805340934313204412711396061952122990448346410615839575997209803855691562369356262950419901002236908819394938490748468841478966312449831956714619747473072621038687687880323360895769851607022871344215569964576711940222256775420608339789186953466030871182582016685394581471127435370814494816315591072000503444072601134113240700721627206662810777523956109707391083516857818778799526762000697470603518513438334387414886972091186434100463300251818609597710369511409335551476150431192447056286603580345760656545339834576992194957542530873676939305567239637589988171338619444935177441910351503276005124207022153237329981274152127082096644667209852981525622455552273382697515967858332669948907958405666656715568899110626108662016166076649174133287199900171105677604389396799145699801415609307651725649493252415306428889214197288323953245694092427537322145429813993186882308444398945449436452271473703177526009503680311269092151089802056877224227482632664274463335167040789611465359569279596488913011692263712278023930257046820514748103363140883290537915153601987104199332760469717716856032816391919791106989725886377936953627793236641179040377776910422798242470187562559205953578878785478308102282744813263977248612629469495511494345564224553818421532411350130008820902241307404276450436182919463543099554200173527427777147116602214889360639432536552860176744744359712)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [3138802316129805508216078139102645620602040240590098424402,25713755131737674641514656654997036262486174846056219114103646,1328619892881912108783016750123855933530978,44193934959574524477794963112377617426869598869567368392500077,2925364857254007524234053873946802879920482263811141345618408224744339,11171294789566256719345681054597910114258297049853210298803882563697341237019388830619,107930313595731360118380624184047918667256102936790890806898202555879922692012300097184671,4697636206462192034236429432774540203837926110017167332581495963373397873705379320910400940699317912050492415]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 567760103336163557570663955628851035171566354427951743901424226038659979884312535904276779871903730472175381948850302999708751075114248331818854045045653390408104408094525105660354598097547997776221516720769382965521180515002427430183495003921738345458947008232833689958610885217974412744844528336260094267472938218359582239917550531148271199497137726361886828844538089113602986197789979492208938490891947926470873598950433232254013089300220847490575168230053351734885728051326249955882038871305576933467389273208025425311416851826402116884751731352965257001820471006299461451583015337927982105725012411015788630004409212440232876195417455818901809341580520658718351867892873227430526179100543660520470380837319401109127175869401904416174002136461021071404666083146301915973895067865102382494110778539330896938391138628938992197649105380987940940571696599330488716548825905915310160717256323293858154247488343437020616982106893339435638804168906809062262682852342575853968765774258426990614654704082050384827149912764536830323571637766012167634686162573732242021032891260618365104846175090266880586983586894502923983562584545506668358386968809567070203687207233762476912352906493299579298760924408784014217258781210793316685486363547419916207229109458628141840681834060434314409617606108932226003406883376075792709722276368891365796950191950548141721100586254563946528384004521272468559454377780779886044043229690601575044357111095139384960105773299096672766110748119832659968293738951853868559049703045437958288802245238455400533762757442737649717890081186638974319579046136246864859161297015296483307770155238539487014040687830629557828156834802298358126145589560183204864766634625188907794593619279238251270146661870435740762157978862653622094701356023665447497503584226762349250341335445834286928184375871676235011888365977991629425339711202911808407258906603183386639134006375612161409087390896323003113329230375103551568105262076760179921241980751333457441028561131212214738483658214924506822771648675158953817729514975367145280715558635764566113868127144486185881264002712997293885138568238958759722300709015331121445410795704865243861513785395248253662296032599273226434882204923570586936122701730004725745267665741532410015676470570894629760369364659515292911898422348456350374670542727625768652930233144682065005530305651570206833973615668677050080904114804332886582102193690782431623981349909406602188498081561607494751720619559804174979321957220826237566787949637696149758217793078291720648278750883631740248016579099237347861755025427254893373766994295638243476893035551993778257273301586277270787349033742715336999063360022748797319223925890135647126860932317010931478662522777212644102919274219218884556356590987587847944597217)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [34536322565478410052647,43390465937445029340023982066207036125608497372675971974849840,3138742452291900391002914377385101281933342746812751439286,170161143213603510025399855116448654775,233954513109745966134220835395138282963,5321207665158374404842129476212331627770591985972860577249,11419342833299028947884925535744638070156748258,263306442632285560573185923061028448620640861421420907501940270580,93547256490394282851653764343502907278221443130872,15178864670086586240535554777123915618215825848787846823772339851909890689826088871423]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 6195091438499455815715668308950854004126984138683210928491645901524577242805105546136728590298459073972798263020225958641118637653981057347665071431700942052634075912105773230923720916568254335804593539824023890919150912596872265558940106963734411011674907002551719194491574842469776560686712778758599065316131996442895560785434159839718406699437751499736060195870880858475247535397748049210230484937473907758012726600728262374620286408625523022674460767186865770292360406436937941373463584707777643277776564145666119656370490415279125143713692354267027065452974351463824408220745753210020835433026477906538855329186684387011439327466976695715875912149100496651748674863832353922781941642635368801262438878496209974126004936463973726668247055277267283860850550654158823440573369585927295027081115733516149567617361449201827318301713061960925835324338935267339995105526390339916371423716785130791116411028720890044996617111810229688057494542664969631892167088268923089259261440331907835763528239708811422673694901632901870336646493228670817533893060711978071225901323309761673859717636077905068951164998240727276833833083083156887822083409039612489273189258150541474821366712786981761381644270856915902373596861491624421262501813620731839284137002253668213636995910711475138766604610940261324216888862836120975027751686155209274539365141131725450774649503705563816961894988144448503407827148717986778028859874229384073036001428063025142973897613588499719102932566450963571174693194345330751155372337094764980995058468669812412628696862399820562432800586070656165087923155813390957228252896117040815788313436482060599674449173664578134049512215478265730278814209119215274878231791592727399703709235520241898409447678476166274510435721023643098081173161638272044260604007528607986858969684480886197697203886177646943818028712370399023144931738089353818949935008216379810566649401178070756755597223532184872099432454850424559455420616426502182206907633634875575153133278896708509055130327700579645286020305150186330796651285411067844490308566450685958248839157904430378409849816407577228261142303643726316482119152711336162439432148430802714868783522273781477668234894617487207487386355268388785741549969834795951969211836906875110894255695180734196961579081334919855439396511186612003141647031866462939649610866419502174091641924553875640999233649896653430675050664869881030299353477536528863883472771643044824911082613017279813441106330347681635506135857935003862611068575494361482997649353064401391410188016585835304540835765572453264841244610421766662709908945002036993091363771297701843005421163631911839391358502690865637066710423260921832586678088517103355836235110692682091958271539629261954362610279834535995209289065656460264718701580055222610690540379365348740270409)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [383147272008288621948597946458142246329753751393822326,302267762383839047575398007,85080896432359708217188662077546980988,16771488995222497312867021495400051543255082626,2139341745502133229442694801033,236630168396481928782963299904695985816,4340533261757804347915958766114206966422446642336813704857,4340551220689923870051017652993431384108192174435901793946,4634649662850456196297590332587355021490509341418188072606,4340410536542314397336111366291434114704720094369314924191,4634649684773069970133622750115347976108367064796364170915,4340410519004205535492787378836127704444855186526749222564,4634649662850456196298919885101693595790139931634488993445,2965939715056970703425275082184626499625935582639273427279363864684198,401550519797607965076196905423240676836133363204139249891174409895,2965819593224286255384197769434299813039071842921082175949339416225449,14758908595999746713263,36012007788691680159408,17710892081741086615217,295006827147074182463678130,3723878399419478584238955849395,411052636684676875802011316,2561484574323299119990627256650539704207262434869857770939203283478201,411052636774753270959335098,3451235228192005753576025624616749452774831838779716909838333871810238,265981981647278481251657412,297431761831604795537123013,411049685295701477432813254,309521317301383885305702087,2480604727894045971729043885450889887354657771456453535695841496819400,261149819783396355015108297,2480525742871482085090940727804848971665660511016186331575678822409930,309517478252862543549982411,222465965307826231103481548,3723985993964926137249604331213,3723985993964836027870440351438,3525804364289945213765622589135,3723985993964836091648558130896,2139411868069124898237791004369,10385851615283154797068074528696018,2436527156283483226676721903315,30830530399284500927801447028811476,2535598628087192530390775523029,3723878398533908750318340204246,3723985993964836065257055872727,30993413601516601205983038420936408,3367459261470054914375728948953,28558900526092036881618754051827418,3367459261469784698387616655067,2139414281789306021509197719260,28559781940611000341638938524411613,23123214749892437849155330336515806,1040019230171691080839697337026793098077919,186104982232517322365671068919325681376,30911660032861337989466492813600481,4745241893438545873956572743234002783399162585827866363542177652827874,17525953113526168670173089349002979,10385792185695836846416494389257956,16770857370669050137290785313487732704216409829,80425758533430589018134332803845351142,148219307371725046228104183661603022567,249922448552422044208484159472370607848,8519570758174300638623321105017345285594867433,12489457272583550074175723276909861154205787882,11419310151569972006240404144317350303599650539,128621779008942860494481291656733814726587713349356,28271710042837416289998371382946419208946294765099700748745061683140388620,855424878405390,4090296552196204942345491932944,111947933457,33950195517559212003929163715389836730478574860138764390786835,287996243194291525489367548516405148021181677480297483181675144982,303472260372298475667941144,285339111073832814094214938,309517478252838351339841308,10385831803405642486952454503819037,1267796893830773849479407363871,10385792179650617488535393986963232,17606389428134829904078548920493858,186766919199930102154062224684907030307,658855788137775564083296878710604113176356,85080409585234803293675187727137531685,10385792185696870026214208710010663,10385792160306032874743317551572777,2535598632218290407786259179306,28558900509164714133658722028545835,309521317301386068491069249,1725643942771350203045070819686464486513883184345287884876689862715245,265991426019929860462765935,295005647204031172940556173,14136461699209567288025322821363973566365012537861841776843709488308840391,15542959417569419523773404767054086855405347900468379182705051217186799160331283621844,7209477790610653627719711022409376636515679662208841740048805007637027172357703638476700376262642,355454698504481802906584555397885396186255998607075475379077310463]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 40935176147715613818483758099615138778341294799935810192240143746913727366295000385702197833281455475452631035962329937174555938771228912259950407287319429656138790941769619771714331829622792154073926386854937500013525935544011797142593683487642390076765722554495415048498432935262521519937954558329126399737623369756748199742495922729930629050214719284686377553599151524780132455755714642027458390861939688303481723590434681338140495307995918647493637552486234312856795317601384306803871570438429438774366567088165130849742249459162176187493981969850542548778640475299706454524460135281231900709843989958309691318179334354710692173556617262271002444650627683983263414038360008558131878113469879260875099301053314831846875176325822200725109056235386188454815106425588692065684479437423674119599240760245810950517067618406395401651920131622152092782023011086990821041619082728102681693305324510162022689665929306031926579139654710155310953497506655483195621459037516071150680558961485795792830537415612198784217288273181512717194741514857154941206638686845301333847552981764048973151707947633268209077868804481941375421839358945384543669283565564102877596831770683773147074063556145277749824913720871281221796128593988018007661979568150667729785117556915567071733897422819524417133146417168305719089363194650585197108499867251656280234937562280209858643456368932751502208675142037992669143533632720053259351874105644970633298759487059342561263734957513885135677970054172262330213815462564861144273898955282460535300470937494985913474068000781830223488144438261123195739013737837362921832397910857439373427752057815222483207480206587473118360448232689738665102903361199882076454867992541940097100796417031882359187862451741759931875761568477094278976902830424232025154368076033250777234427294207596527992022843476237921155885765077979374407548899908520080714280021123359625139576273685549331692115172435215520202810992136062968444216117215395649602980849043171249412386555760488347467783998957044708384678356664560562363259863489266257835889638183932824595290326535526891142790432890461710126745050245703542922094067130432740350206890555821882381200977267681672566646836975981362729822622398204691421934609480366247847078930136567385324741360203349284278158027581789770632581109521647762372375322699617220093114629699924546724497713965559735599912794300184088200378355229607235711191620403068488838664714330321375452094013419060636302827672214537644658066645404365718020305324399435998553324473426886299008042725248000849342663854918166336866463291954246691999669815459877048899736037421406028051575362981934072860880816678672168796976110122792710654890830681196908890305146851852728291442307147921336602204600887652417511167684371080504625845545541234417772708257788887091210668713282686048879090349358985164452033399075585404811845491079782391803839151427528501231630136133254044230291231559353126871574504530466821180852043162836590077492403040382665116222470078744229264922552616460107690273019300909987479742206946590388849173413468313964714816219278728665397825720516432942495550873862196442396659979233788292518681890151213545211655372972)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2535528504485291532071268739109,3387157493904302706545837008938,170161143659307871615044882826491816047,5664890217281822131377335323658647695065245810,282920816586862700989278327,3289357053780812884610520251343942612093241321537899035357398155290767,85080734133479674389252428869017594049,3451083823290835931865119469817427502532286419810604591737904113805509,696982703574168042792595524353001270569165,33832327020620519832999479015532752,421298181423500688339011796362965396801319549594610597797520894276,33945450215193973844304,25713755191601512546631869818758753800779033799804141554788707,26946952216417461743885919587201189921103695769255677201663005493537204606,1393326223597749707871631772948161522663717957939013787068821646858376455045671305,46773628245200134136136698945033886367440333859216,8544942310747060112412734668800676073785057806615450306049112988551798227278170732778301145115097,28271278680399531603558718257748360390818537952775872357397861464973666813,85080896432399604539727050353127778815]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1773854529204316246127615958603289492626928874971127495127652823665288795501986787744982171776068857360454686427084916277558062132517392949371988045167068463523080276574848164300705595474717035061506355838953493823743939537897418935153807368620233534763672581360368562423403391760991666669909710035281534601060411300903551632087309050815901919231142588142027234548520005808164807645551573036499689825590899441609618558164706879057734631805289476603755122199199143779792566608293697139489637606529241667544859660406139192005223491707237289496427697742758628995330142038331264761996178653036870844795402470434716826213363314002346956887267799199062888129551323238169539551029317001680030488665441347280631011566417626630019821212192494353190784364896165623427241084696056939502854752869706256787420673623729429793290826640069362129363790762979724143952076173699131564629763403111674796259246160622504177648138944603961488408356772660115393333790018595469728210344728756581100422881378024795481097061116822219689492689402542523019794301070109872822044473295842702527338986249842717206906263112708588594015966280054494192607946868409540057932375942872661983563934457172711607772720251046780409925916750764855078424863134087208962679695276394858028659413353562451348804504861272143139797168301527017838283068180409781822877823024905967033218262858671903181607701492351822102450791063064581916473286759264860174039704583340491786351770889068064809780651193376381889762999185771086333872606583680326012176243691664949772593309057009177316157593530550684566316729182289577089100216791309060008944181476116380149352055128552781984408111369051773750164045716980509706302717162636717702839160500502287256870841172534131949853340118946682512116808331760184487200734606278024915344820759733331496516828497932465441581313440306911715670406946032701732722717709932626137676653958339013805168652730058560242767167319162302056016857840050763557369331766824319981483301380351396639905447189447896914603401597198106387255128560628445394661451489723116840959940150719596631386125654165518758681535441975324960055044922428494218090353921479933953199608420228144794485273668860951555672601818302448632219655277371751123942185530494908143898482652420153721968218953308965708885389333675337092134676282468905538056943408813316953187203393021932588120352265126942260667048966571395492533293334301539076495116399137050305273391546689760706172325094047268927555966312799586938132994344416815551177166470428374300883781284701760219056639635483992284088193567544378975850057729581416751054663854470905630053941397384945690364633524095416980952037138598223215780032757542982115830162205685803922358078151054960979083052434446506302460623320132751110156583048886339231183225375206793848195923824461533743155469071558204558236093659378297983043846758446174787923344879734297296362422892)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3451228637936306413535519377438733453676075575828929153796847681563221,49618552527035790075030077518236094156653154719177409969941186,696982703249461277512628801148232754064121,51425156218603818622851003033056305920285288097544105921768275,25713362872743050879084130081919803321628027402588862552632250,210648689467643849772283819520022670608866658669133548320142551996,25714073950674012651514408354940401065089226497541555744041939,295009041476857592047627222,227296355059295987581742046,341070835080627809673181103523147530072919241580470964884060583689406945192941,89161413277768743932842547227985044223348555803635,15603667777028998314042154388128348444363670255682986019376180480505137561041335905279]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 26604982725829035971364731637591092614047741180069288683939947475781863464178735461956032164028510411544505641585231943966346976826224988855651319298819639694395403851884890341074132399221442912137421686566885779583917906143213219295689426506158779897689751309346194836886020553119203932307065844364595993366617134829460589653821127219576609146958484571834507151306835941276290171062220448342731842835860950505281230876994762560501779993022599473167073666282948748259872869164879707444557443585419321780257846331876996850632917272354987652380563825142464332780062465400509416021415209753622771878115378328243155577781762903396022005032072514869323345767164234176905228199121537581755736173206123839819528405875312806286091048776323727374768272140329262481402196092841801433266396499658744455067947357370821385622748114064229908658634238209744801770292840622702404685508199659927301664058589934283892336334011489772043583683306338116463266713648214599104182229049527106674208918904336886747582372801736934064696503501846157414881540910230578948548238885552525511318859520208646760024130559407997779262216958496136285820459287574943775989309767285846054942301111350934260031143512669570291433770044896853431638921305240357371708660273119278030959766071517373424398429524361770283051477916874355342954955128883330975295726690995601523330801617738706607751348853467942285040280783300162445870109177553433641555122854890259175939065825354587152695556400680998621527116063916912425981045185210565904668898772122089210825797671808941944431715473510605380096025518131599340285371381191591513440708582916135858148438731686098444624918527245790431885698817415633059110598010299461856946774033701475989501767926672922827478561385043575511608092057928164969211683457214557574599414723710881906615874514083846782583063904794071095794043389170613276836383437202192539695101909504471513969554202207620693183926162477268452827048794505288086088892797489576979296153200104219712568249973359464261162163734176971801607593020527146652311110779191265077637433884017555335407787322502787628657592333959419196261862667814963957031964067427107537742694904573130243624502789879638635036372313320582528841016370059021333628650503251303304829862546763714557586004393289933456491488859439981744440296992894666808917077039718747591109638063162759585133339591963885491300379775721873075001240370161797557304604990612044881680211829812045897436209781552430244031256499866861048926072949175045418979739299521076912871560513979262825094580379524763145883420566369015535315429533365130941425950081757961263121590322472661508629820132957878345861176071188057672235437942983167933967184150142935643897033766056658940149592420411379141995844615250984313981844786757556509753041940125715410427036214744827905599895954933112088101)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [3138802316129805508216078139102639574792296494735192124477,163133982046442480113271414195148150155791085422738159177700256350347629234960373360520257,85080896432399603212011845812118023237,261155132878085723250519304,3763492480676610689263248239888,3138742452291900391005572995645851463206796794710515412349,28640030157249989430477396732702081,4129916686052077215054167698819,23123214749892438353622262155472264,309521022099574049157311884,3138925035499288909472313866110673095644890964078960733585,210643868874262267145463321204558687073636500993323223734412537333,34125685216549080507902927824028399260041880533448239729508223344926584319]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 186297889348870416250325403204496721664682202371265990091869098972325885283564390145264352359714891698054025380680824013500618285117940777481489902331004822350813857519552113375203232231880637120695938206124848814612994963825653109515686226146451337157003106714295887710999325909511479825022689726513991876710566230726681774023756044993043348348197304414509944920629037766796650292445288110665218926449361917813127153681123778422579059037520646910777630464675330201476515978230536917098771877599161651888995818707373949136198422273076164647017892250558187591334254126238881118056792285784420893653195520668020599375533638464317773405734520166349215142801845430599662772262712802610771035393264769359931276665590995972431611371193203962187293397179865334308136886330776451770590317524797598589870871809671259025436831454344988183112698092866662771246988212366240728366661112518248194926937150880200685864562197620637547476271476202472487917765377956259991504595778188642493813971521117249606467041248655521740510917778299643528597625933883041157471459667153899822952157372249397867818353160921250509306417296427131646155121348996089715455574327085694414785409209713990315681448641129722801958243855368778142196233692377895372763143653633829271455714815650477201396346269674141329174267409086217164937956967728792402078845260120741305184741697096557209178839200047147628120148702433725013553214154306973143795180330508795829736402268658564016048449694817612215982327588940595452873729801894997251895841929747817489504206876002156733960326335584800580487709104188057459852379015151612745161717988309013742576032353928057900075302869079108947913313288321691785215954708717765932197404223678462308409388495293999319579663057872449684769569823026307094774923230323942381989449237514808470140471096610901516988071581758988496153605711324285971797333286252370033862377899247604079100481153482224036057491475236821002912437829519041151841955402831698346544012013210586682913555679434258452670425246615655316658702774691818773049698012144345959929712713294429644829679459118953168291521700886541020129954452844230869123286502728127666007020930662119709809797817482191889084900688731928171301458563110160984989398065105611429978971703565179865517278054131064635294110975609935480634453003373081741428497683528436702727478544741302062712674420825280550934236384349139622032446838418854461182245826159540673410149175546617275450531250136584139473338161725449103840261928780315780022544239489412656725989064225922562442022985476561078762322431303387563986040209008747622484788548850709757483534222479419421496408885854853768305639685588116874367472991189147962092073397827141854788349902967340966327058120950319056278575327460705112969489763363287174401831996435569055773092129133816341935028844314399659809906972836299509803495244)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [383147272008288621948597946452096436586007896487521862,164170043321144034932062507691821133390,426769706041932910147038801,3138925047191391221992026180751240175039623777904096604114,227305209928726561501769684,36962713945997123081940809326508637635588656105037489156550645,20320898251334285072356481571327893018846569645433978991200877379418746873,51426627546043810575681067704505506236059046463964654456172543]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 39384125713312646741508592282999842223223567327189892783517014888160511614377963321486270115361591409511039858606172360027444127492700185439266724605455811746557777614257106523234213700012594088485279730517376730706443852079600395979182245373516562454110435926203741123751698737525680372427945931831296885349463088705638946338804114959828620338996009577394340359138987490634740772969116845195264753558361299042276293088052129548843941702059008157560497075656699522823314660773289707473098518185018197704809879846077164406725775335685446936536502330929182204491617182316755008412222322768604643739759416644998638004916991765603490373963839123631038521215213698474396909179970439984919527551533127366853918953379634026037515728355767483422772957681177187752087026221277185281938770276254670885321104104113572427049858351394871386748640296309809645053016282227580887638925899950889644660241309514270626371268423202618040583575735250595729647959602392064612009331940621012876108386238137663160264651206160997904263166892894413388245877607742292375774954049314781706597955202914229275241590594787131867942725890188347625430300643015573487709297537918495587483683322354492742166744898388534545665854507431433317463247950519905850177130850434177191180884153440269926395539689517639543464205586199523364188725295110572878762519094345851526800705160553872514966735271172607071455755668416027240252297688517954119048553510209557104744995252274985399892452344263436590725875301564624480240854531390974847710032073663085776721783059372574897725780237920211173537735001984116601135709417489918416651039842291715136773635971171054317184118923032998433242956542813103058707507739570457368062077507121598468803630367451639711799329197557848079810391338981095349286264212718190486415143003463475892082366497884624979830471591738175960048263471881983327637000560407704058676482500721941444962289723685810002910212497396314613404530978209949560105201858846538069272461649133721566032145004625517766072982049082485887195404227078183294793023259217833107589700184292097504480107947085817948937933905898710631283803000088400205021328229724138714840522649216589710790532121502414148728562080500038243943720907015409030136042861439045440741264602436486254789196155698561159400300505356970635696942625565985902320558348738171404598832228120280853994904361636993936136362467856167150508596158466167714432980253221771177983227790739817886610706725877258628799692451124166250039053122521056474324827609104230106360859701662981023864131657351106584406154045646800500223197387622995551044407528554957134697650341970618008846430460024928756618365723252507291801097769742226912610781755425136701863508735602995383346570276692257069353976505073669652347333919982579136251412442620654263970579138353221476041)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [383158964110601141660912587019175831318821721623392544,696982703330798934589404045295049543512353,28271278678748402959242034980462768210806412853923884284484647267179327826,314317084546943676087588251266778571963212475750543514581527327067,210649693313516951522619671038122466504081623650636636113758220692,1181545458359034043003007769203844200558999,1363683448752996789817378167417597374827447390661341650548866431665654390776557992,421286129388171759893786031172974995539708771787446100006130840029,2905332106295794177116560453262357662823620452091928314583689145635938697656562151,28272100962064090685458102991910352236364910685552802212854822271250231800,925121766355004042017275548836235453580582474052377177854556741129540077317664400326679599538326529995263]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1031360344018407236189317248690765278393907748188019790411345330542517588246771741149495520961930938810834947932664312427882481505699785265757445681341202059876619838949506455128461544349739004566672608528782789761985087209998842171486010597626505558489917979572509592807089136188899890914979683538656031134322133990921044885478781878561324246823851965551931042934532052927477559015972720531979449171202457978525444322497098405430386110305270376170673577908746245773187264896844327034587945919003114365421316072130534413103013813930538692377600759349574962280159931315469286686464141392752210187126110928055770528857923888342745471642007007978202922955027622707579377765771975623028448555500142077414357802721597146486213149192618488543727080837590297374814158828728836158626984989052441165990310892552529148639392733035673763731669253610942861163363091973368003293439524760888588206899478821149356245300925075640956216692436616975649944959765120467206659920224112204906095477116849352386655604579435319369027234359498688874592309570033324852784261131796732407161680096208034234180809753443425707906650504401502611334273116523821338249703894256394366203968942896431534691188075802386333887687636405882775912403762523401149707003648740171013501456675533296242380560008696271068459806049522285201470103647768592137461302201650850657346740394659166646697981901697594477487419047230682526651653139470230456046200127031827138392401229235817983027982133964227493521682928236158620227747636111531112590991168957766937040662041414992322928236991236835151393332295407228601211391096843060593656180528917723305223010451697463720658510624691836829056053822034182101140403524473560642351074493030538500080805431031251209361423612414787189584590795419840557313602801077804467195624434954723045442369709039956729062571202723244357353390479417628628152758041978217368373307998682420148680008125231519862699836335747011133118284255482830562848049242027334148675945982321817311598217513291865660150064459877425935848509930982925779287847113800789712361216266116762182369925715268588070600106839598163233764924642132617761730757277407836301983317994055123762739410729244086753503838089228058229337615268536141936078083615394718776082484575428272974082791326271795189269352146286561760378447269037644044813067012575010457121504516573201388421378155103194239104647306809183194922879685396883856421508011057837419469126953051838612119800820568260730316490270328200530034729895166750259936048107375362063525104840419134028756198020786439105639881717678446943404721234789063287073618222497388811466077006594060649546235307619307145266278976842575115681478679803563134274344675364846765834132250262647831280042153584230442209258993782327589761191799740872099445741822535574487349085608247194903496972346358676712388292534729837560)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [6277484904946678235626496492771400629126726158691168842569,1363683448752996789819387036132350343505648712480573581149136752118547199046349658,295005056475738919154774947,302804980446912147887801624142568735693144222852847001466525086686,425601812720444373727538029625346671816341815776204144468889658874166407754071304075408735097654702666751]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 43497879607771356528691645625984116611306896785432793317155504629817247920251165792579025198600405478040945014976409659357402505249298400502192741234329776698087062625938154760906466950790309624767190662736983506966555479769131008741345426111635845821103285703356819453032615891314292640502654413160493819479791863007411780283623534556564192234338918896419012785784449264030687790077939549224077443714942341234730543767215372563767315243612707680354231452226461885216586525116674075833002279241389783967291532928968186043607389755054484801818974732707866262458239112460345627304481101286542138897830878771139368167928432417593068258111477951790949366295626403563736536269899149440591433971815802326348235820215040133049187791230348458145235919055139803252953694213091447965641560554424053710851180913165590562559248588090148395826018697993405610872215204429628953570600121087377965601339355045747495179403767277113893499677093635314712500321139375054960979792950972068317635760855874403876876206690106690877879236541817895182313841578667145785255419565136689008026356666235593122933065194282614515196658184646602163663857330678716630390669166415384977032453142298054816952916351333838356965131330482697552285708517229890648801067609536507614766510883757982956663066540608080600849248799936262238865207418275107583100253593290674923825525662861396122708790760928801539101321469116591929087869642854540919379572553250274007213843557796000298095092200348255763614696399757342518989928663657105850846323304622630257346983891920865574056392856167881593933154425209638225066809082911617339458039987849513993250665386970837935004928238732802180788954564983488933937083416311891609257291002110692388602003600338445262747211793224718104174143407781673015092918901998023012690134293039698411048467388723084704965537789310171711490313381984992787975367939658307149240273677601580715729940776907950073212563212071486166427697430977586727690580413076420914199481572280665557200975560056812926825427265276874247503494545810132403420288508728056941562230092493072258596309851292925629001218039912545860322663273005487303051782703678060710496377905649646393270100020738339501132194752790966550393977738350499342478675647716591649185855540572704386288755483136085084487304736445369412464065999815619431112579246022777255528594749004452947930088046476029190575316705172249028266434854978184514575308651976901282540293964212851366130060798768518920573825911411360667068865237179028597907043079243734355817470301366318564391802231232981239260129698201006820077378669659590706936788005653548279668339611513608842874150414495219635460518774930211296842009643034367121803369429211019006333551063194190530748702012244547409147934302988259043618569836825444304159205736924762631824440244945401349246)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [25713951291166905475288529182034772252242951498709557355902119,383169559997471790707069563734213024370714227134330073,21094217361535236249148328351123108886718525641383103296445351502505473327,3138928049481129708999345900670807782464016906103523013966,36012007784290412426608,302798552596643411170979409291707243334880031873157613258665260543]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 21822834688646882539214748867959496896111698911421171155938426916778115836754180316925499116311871825641597175916764747121989834262062037105398386251831645832573279263753961340274001447306864268444057346172948120933450574106132096332322722392069335409625873387433656026963253085884141461685384289337844020475003734555350836923831429914205667746845446956994448866420037557894529743451543746211784486788173540613419941828909675360879957169584613326461305067704409660744217653087343985606463513567281174627304001218890966634440592449278989359045931694948669359548325322300137493849054080695709070407513415353439397866687020147832414247918837189394481272031649458707717309759483391746354681607471534916783473882444584134513642029913897855074700601834167455156284117526194428200703784503743002516619539218819042728357734630502361204499049580441023140216622934396811418072940907363592019573086806316845079769607622411202446390915413532689652160256188065212316762192826241636359099831485635155671329962713593480546007818564293773912074512664060186523844836298617547403893815672252168804434021909749909706286062090780212163625770256525600138383068297395557183673872527480799329617077407147011399858433178762430904328418851268315559210685777856311093997062728910456802469850025343065410267970804795933608521716123762048917704141460512262126425052400676095477185790342097290122863157886031436338914285962601638923998320598329543440794120459695618246974007755883902970837994466561899656021199759461610055589839261474008840818801553347761993277623003060855712357114377250647223369438352160463108809344562029532260674761408116858870600696414622292030791234518301380948121322070933991024516219733908461691600346062816920195475018187068146638268333040080878112428069507956013723900909056967072269925408675607497096453684404605481872709593556618069480199530996888458290240953518512111349759742636771852331163575432237799159427295051549044773345669808798526861020118499166063491508103535541620246667067011646359987741735109323239947162431031688714138831401382917039624664378456671814801679402262815364997679000400642467742867111101911340145354724423769383752244591921491223899841054516908703358516327665667478728450936284361286081044713918545964577280210811469273953170779095551655402525770778270647345521061349811106360893645873532083798868797663044874087100526589250260179956750118906073695973784736479200071954678596449951085211844710103446874938384098258398711452531268158205006124546655359580214609060255288372909403354086213892925171302598784336628359307736567207390208718306849334129849108155855149465855528432170692334896559092778499088445241102101852291996258719227441815480206151564876310353660216701092534528479791659429295294055291365952926276216011339521069285949109560)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [46770907227574294671459710260265678294188537837379]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 324 s51 30208 (Replay.Compact.unpack 324 30208 6806582200236609961036100500226947598518965071516466602609690167523609688767557758637789537860026841117280683385187576464244887648596872162987853209637894664275529707405759162666359551051958911361734149833148883551773737405220094133261149195998620615783629813294882485779498497239195106777825226643851961897304464644443738652587542670745999106481555465493430109278881380558209754227198611732621903625404809082825379978276578869150634338290996148971733377488511205255513273533555708071424955023049004895946637497383750944659858037489823862652074057285898969935434758906450785329422654141949699187771512980401277717881039312172732455460441214755304441162258998447156793236725064180403834148167555919709663539971426665913718348103380801216074182728333484614818440365023153471136323610892997466649911850158563131413422665182286606166268667172897622179871291252506570251770074053408796900085807304859903650115623198241906424353866081980571413999494786708095869470467729678337206478022198554823846033684223765486057009998096025940910057991856689236980719793368888083237897911465876957180554172788008887913752666060135717945447753827630404212477692292158313414173386756590125597214131958508220562179772564456972885068317752091006578470458691667790686557100660444393077946476608535309749137657166345949885866010434217988650021663540937549293975681145946767994077161533364125904717553332203533755067335385775695341457646119655168335816490513351877265319079871709158783013539110309921250913308645824576881518230212184268107259749093257136872082621164479108729259382463239901845874847915474299913977925314052024020682557246841644519208275245057245544587041754386354815102011002848584203564636173958061637239359127594942325195071515743284069954037409150333301412708)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340282366920938463487658369570614546432 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30531
  rw [show get s52 30531 = 340282366920938463487658369570614546432 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have bit10 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (340282366920938463487658369570614546432 : Nat).testBit i → i=12 ∨ i=18 ∨ i=29 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=60 ∨ i=62 ∨ i=64 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340282366920938463487658369570614546432 : Nat) < 2^k := lt_of_lt_of_le (show (340282366920938463487658369570614546432 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340282366920938463487658369570614546432 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=29 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=60 ∨ i.val=62 ∨ i.val=64 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
