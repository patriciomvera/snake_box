import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,59379802542093,332092513292302,340888606314511,393665164447760,464033908625425,340889143185426,393665701318675,393666775060500,2911758290802637288882579902485,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,389272487235613,406864673280030,371679226531871,406866820894752,512419937161249,406864672362530,512422084644899,512417788629028,389274098044965,420060960624678,389274097127463,525614076891176,420060423622697,384874976874538,525613539889195,420060422705196,525617834987565,525613538971694,406868431835183,420063108370480,406868430917681,543208410681394,420062570450995,3268289863133344099724308058164,55572860981,58794086454,63089053751,58794151992,63089119289,63089512506,282920816622902522117689403,239714206650428,459650896138301,486040249208894,521224621297727,486039175204928,521223547293761,521227842523202,486039173369923,521223545458756,208928418009157,244112790097990,459651433074759,490438295785544,525622667874377,490437758652490,525622130741323,455251237245004,525626425970765,490437756817486,525622128906319,490441517404240,486042933760081,552014168559698,486042931925075,244119232548948,525629111111765,543221297156182,512434433658967,508035313406040,525628573192281,244120307208282,525630184984667,521231599505500,525629647851613,525629646016606,516831405510751,33021399137,31409672290,31408623715,33021464676,31947067493,31946543206,31945494631,33020809320,33020285033,33019236458,26577834091,26576785516,22281818221,3664450022650534889795930886254,66311589999,67385331824,65774129265,65773604978,65772556403,67385397364,66311000181,66310475894,66309427319,67384742008,67384217721,67383169146,60941766779,60940718204,56645750909,302267762492004626020765822,274910391472255,266113224183936,266113223659649,266113222611074,274909317206147,274909316681860,274909315633285,257312835670150,257312834621575,257308539654280,556419732115593,547622564827274,547622564302987,547622563254412,556418657849485,556418657325198,556418656276623,538822176313488,538822175264913,538817880297618,279308438048915,266113760596116,279307900129429,560817778692246,547623101763735,547623101239448,547623100190873,560817241297050,560817240772763,560817239724188,543220759761053,279309511921822,274910928015519,274910927491232,274910926442657,279308974526626,270508584964259,560818852565156,556420268658853,556420268134566,556420267085991,560818315169960,560818314645673,560818313597098,552017925607595,3723878398533908750322635641005,295011697808224143180173494,398064284766396,398065358508226,19797929666750622442888318721102022,25962752021862809653139989676855495,305892473645230301950415050,468440545136848,30506893365331175986269552153202900,2416735833167861125340178550998,454574999821002989960433880,468433028944094,3723878398533656513547049144543,3763492480381300689685440237792,36011917996005155180772,28883389355891336869634975299932389,345287726633195,111413072108,102286266605,36750057930947762262257,113023029490,102285611251,112484978932,86176993525,696956778759917285346620280948422588240119,113558720760,99063206137,468434102685951,111950074112,102285480193,295011403236843491831714051,111412810000,696981374102783361978077160749058582122770,101212262738,3733781917667420008022474756435,236619865813851644096680911161841193305,32470161148251430588763,308312981921943310526550364,637611153198628654787030661695863944155971267641053598,17282603826867026243898903331508652,295005647095979992025797037,696981373615926283982748220930853237166511,5223346499117135216590079530153562082870511374157430657520,646599390007682724249929136035233402653314321612804604,742381823571952004996703975089904715527556134396367359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 37501794657251868989625429258894105275174886674437039567605148007367745779106493019294555465636600066175928186142339568701101508436871518526522969044859609932728834385548228865375060843467553596744718586440046524056925754776816975487894489919623181922303136459131671213645717467481653043026718374226784499080729685380736925776037164856664714970980762701517590113804847853685648814757553181086533007897324578442646223344638320554634522460012333635322910409330307913069499204582001033493403250749300201545515670872129686886783424857791616294555978976030367304682918998355433819726145793141194129386403082092456518010674675015936816224837777998741752452728851409478579283769687495157846338915910679285404359855713241904397464479949073509818576306445729956218820863076324874680676677978137417950541552097776625890899058723703079225170160378057964043644749641873369996762213999085291170993150294508395832402680623375651986386834899388320620183718787498446099137689529419156091461054082077364681673501900851269417347943581049519740116235688966826321904673428321580843691546367911897958066911092803541214245006283557142445987976619787124343828525615222815959780554890621612902209909901965296497224281609277306765156827673444407836783083158394488524136280451908728877161810503188545299500741981925527698010747849507358423464983207726979337107153493167829152179279338703326699750043948017695275651644305219315534466376318812289475801867009228825091380992544286457818332824016586471603911963827902398480382692426170579823198800999469563558913407967949718819415565840336685728773857975688779624319559668656977878612964080889801929835827686479114754533887282259674013139630093403155426391630980358644536227146781619565716460780273213385900208139351213304719837432587026221395681342502232426748521941600154735101748913596295188219642237867149073504437856836731231679845648553743651361860295696359477530313452096470551969215785388385236978877275628398937940467099204956252574300176284673339997411591171719260088840596523658535821567209059456094669962552463077382764018276477827075200743373073467891163326246804154749306044895867526565661152211952605370920926676398118074603404101325235997294079664550584579455388363058890950385821428241348485290575010290420975076674636651294465702345233552630659888098160183646020426142504526317879571650751449178055543682842144181009508836548938494725483806945773453163570390104878598393061420728386317231148177909635705196479026188513925416137556990299139135477524838966813130666936270486550115172115119555057361924323125739423074303831151678887756317922349449132505670843834506402324788918139137861931924201431984013963571263721854644870497073570412173689464229821830157592743435571316071257818903230737000502095410417465952023039221532435524660261464627617564443393603929951934636495921810973287458492815756777070114415461829603678088666675417238486457399527968850330218564356070951671355482828830140557034860551480065620466189849488614536019299249912011691293635630226479605704436676947245255886975884007070572863782629264562919155802533125305972001718542963312641232139025797677807122027594891514035913936037283237989113998814530952189858341131765930726113189289467213786209891477680317774406607649371411586347169591533923642966064783638050673641042633318457605679255750471938132374284965819083150656577929646060608043283928068676368309739309928651416870404122723173592541718336613726902109381275444490397383957728792119170585868675297507183919437765762430121027540817545150056951537750754140944322611504328569281392668071715634880433936563583489113363877534609214894763960427686243415887874)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297431763849446150641553940,61874471430925549456012246001924873723971799647032966716199451,3723878398533872666546276143644,3723878398533872686337485443613,249909873983393047769216939650610631199,2416739461273719718727813075488,3733781910583005487027845075502,16771336546733791791863159814881778714424382022,2828570663971066439,101211738697,3733781915305948501027127824970,3763492480381300689685441286731,2069153403848387370242970064074012760347212,110875087437,94768960078,3723986006510153318635075801680,3763492480381300689674971222609,409051883999826,138852468925220766119874323716672135773411310473822,32470107067667943395965,30506011840789485334709264214954623,30506972598331164416485742591906436,3909597323735077509,3723985993964926163634930586247,3050483746679072898637832458888,3909592900726428310,111412286103,3773395996563080669823899800216,696981372966780231897218115868670190162586,696982703574168056091517481936670884893342,162183665868291610893845926274540934025,77833704945771102089319551480624739258436910945233,4179440331810156906986159477719,2179001770811017834515887461336,2228558062140731386156382589913,309521907741522755330184154,309521907741452369405121499,309521907741311623594218460,3763492480381354750475570648029,257530126738967899341624288,2468265072335000546,301055737060873274921718756,114097165285,2828570663970149350,3169355006441117659195662930919,3369037809532736488,1030864549952567975349746184357281362433711446860813318932211571547590739399213562569381254143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1186354725208604093258640354219902672140513817513095803042464832907731087546130872678686314656401460479623503374260118435478398946117181501410939622312976510894999261423806119205044300483087835345778245122935463580387340053870382433167111604718901728657262233079793347154769831731617619731827149747571100418222759064061575779436569201322449874653646426349402074175569306794058394489982979149439717887166022791022586446905088986082177751911715823237288905998674415858491988556249910068974355685838411025983036260504506000461932774986763320223428974859297618157114495979853915301074162706422800655802504866880590332059412613337061684725931495510909811548389548436064554669986647317867876903088249422545226044076624010457529782652113228715999384435078977001949200917706447212505519636297270140631245532534461093108017874027159334851590578209433081995476106868948645081893259845383959415977025377324325771787754896435213774219481606508527791551606059208117686547160175697540962411668538427460040685049348962631708403702749356366120468520343624502697456673146575270170194823907635052722539263007754684274398861402379152483612129810039667979365709108118136933879400454051869372209233340401043662403160175865509899262588370939118850946199712368337697904811397805760708717819195792388157197918950547809776836544863805826477143013159838007246216818931990476476810538522414967327542750150980172980371941669670094952952090791057578833519115866926369863579537717147053432086531563000208709042285872193006736753811392474970102120381515862042055516516543432064292819866245084294437385736280914678248338634141740491668738471389354103337657461773594724645282046765444613156293815339948138838929892151541751000860069394991518541798768714897203592353400472554677030345324311707722154693051804366606518189470262920313535007857735185477607609613817358990145219824481149226744202818245471514699722888933976569010749459115091735801977966573767629200834790772649635900016251211442193161487019661234396367625796319279056833066686434859384106871230238324068512395420381639864241310821723269409904135786911202600635639472536397574165940003072317391960526886749291255629160507278833774581201214683326486113528676727126376024506338499099036968192356649398394770199035311164625454082354903638522856165367657772178262604027159826980411479712603253573990917081086790149425293857319721284923493508067889429948742164585392095968462719390980649615868096548219232620434615312919195234927712134120627331427175843236111084990524411716437720150425813434180123060259706286469021588264490379753238579201498959953509630275659393794540805790474735478868740902464139169795650865278686405349342670403132983927391872993706995188223026047984174347432104102134757476415358318334812421460564023155104319586947155928807975008270404465856899854175242621317376185593364280419192656218574679432990150468619827132796060418486814292846924270181632886067060143347292309540)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2416686261009979831326678324237,2416686261009979831332317598756,2179001770663443881926211048486,295012731510465797989471271,2179001770368223919152820294698,637613710826493975887874984050679905760552788427150530,3603145811899356359,295005647204097169408267469,11285489340842026963568477662202473927070553393,33207976830610420045108,138853539469905245913234529062049234633521312437564,30506893365324092436534248543589699,39195907399,29517817253581004346696,29517817271173190391113,30108185121534821668170,30108185147923100734795,39846372423459494401357,3711348761659151695,3711348765417248081,26861305980577678693714,31584104822205691008339,27451601799733551109460,32173968282603196323157,32174472690159777060182,32174472690159508329815,26566410312165588342104,33650104160455031428441,33649960036470056162650,43388579648772437710172,4143711926126646622,3351060798986622304,4215751927441757538,4215778316257695076,129756600833381,116561923380582,129756062913895,402469848454504,411265941476713,398071264023914,411266478347627,402469310535020,411265403557229,27452034198080779261294,33650680691584670012783,33650536567599693698416,33650680691583862576497,3855534333513405811,4143764709665117557,4143782303461774711,48701314078768254817657,4215848693592888699,191337842972028,186939257492861,472847183615358,481643276637567,468448598136192,481643813508481,472846644647298,481642737669507,32174977212080062010756,235322603574661,508035851195782,516831944217991,516832481088904,4215875087778289034,20771713134087215073809799312283021,2047375332365407694500056957029581749097871,4486062474086585744,409780054101425289357420254657293197749889718538160708276448269733,295012731618618168333964710,2416739460830457272853517997480,2416732202847744546635873949098,19797870205724148533510801257305527,401551526218289095458814151990508995611159760999187862416175764985,101211411962,111411238395,3773395991840137655824617051645,696981373615926245292399104309513447020031]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 50134093767172035574601488809580242431552155545231133500344254831123875945597414423625330762873560716223537172545559042581270791105820893025131633286565554716395561523415244147044039486506767688844541623415684242464100072737393356254808975830125875706579110641039388506466383367363113092989811025376440704032987098722803244663019006515952377041524864626411030439872862666568301531300396575934442895988051977957555314530396768700256342050978754108819062558510153541379879075991271307930288433472250724562179924414079148184527871001016013539175808228406194928311632578918443940811576692011337157632014937286403222768202511876642816884550514215989745780072782114526143784163967214290279899886496861674239164601314171004136445598137247758593478985247870759474228439165955268652451416409477365161391034705396968343744031192192368219824196810093073694515702788104797858316909457528551309097444832258153726768632570670211262873995567091330752177297033738917761926999547799772287660445621975359941157587084997851379731886418721064887704960167518910879349298163300354972383111617204378639715155559156167005660082684095676815758288295426786844609660079473038478579353158069717250886261461120787423046335162893435669744357879518995012214348892341675385211623797904853728453868778769383634536225699846447932547174039205942236419777415443577779707702495245308249560795967065643284697075983264262208866431859202903989458191434701917214153071336672929936067629720958573742657704069842629770052023993130669149822981964577005592470587723370579756674168440777116700661082210166516364583055155096885982272331844377582749291748970765473630243423802578941415498158119699779626673193528848139807439276584109509462141952219236877980225878111892910721575072467314863456994025089154728188508750536686378155952304017923283112151269461747513149929828899139894574770901664589998789586427891817299578205671739765086270429127898028955260897653374645960688239977657267501738925954601034947191739328185477628964747468281413247863341598479795945776311640876053670597236101780345019664117923179050125760896922760646044053460857502546342985371271065538617757699541568221592861073058618366250413178558283627492674511680094557801382933962094377907175114670530807439612816687824337931427535684229575542873762117414247132892061372214458214146450627238469443417465070620614882548644943388360575315033637788240414505729603267495093080650289800155864684695599585822877886552528963559323873739347651566550394845122295042175235587209348385963876009070164284284561023983022809646914957087539243212310520288441694076715752488409557447202202634273756199697268139988424453707857463828139027806445652958881065956717409677377733863139837963628908994776684100499259466912239878417919051346405756746903256542340955430837444995958753414204722617714047660709482139069240857924355163778128356684621863416021423525520350093690482917051420989560623780366019553538996917382917446255910008662567379188789428259130449979100211174429597892842264072042420097320645711932314193793001180634577242732)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [58101693361881080312274279076918682853559925478913,22717170371062338806867943487706626,19798018802064361204413032713819702,37635699906033354151480,49016833681418294042571426930860102238408820381876464770225807,20203696715578226576055978371225236,32027385062549857801883,2466271571725911845520245135004,49017005371816762159305209184181785066809222717806834667099872,4169522296563682141103287572194,3050424501049752422387882792675,301058098604371898172446436,233964330687431858985564340729951557352,1916635794394976446887844935023269713549035,301058541002038669656856387,2525698738240509980494467667784,28558900489821458297997672529565513,3763492480381030438512956446539,459410703171527897864083277,3763492480381300654490598872910,2069121502376488532259658396730630276781903,27499846955717993708409846586920618280652672632908989451828042211688814504,30912660341609506204669650474178477,1125515574950397651098009421534073988658370132133550010,11374741342903428163909212233718425665079842753,15701113137996055841929145209621450079559751619,15482495632725364684552175789640362420964400224079731382944807416983973043501804394451,1137511580746470614784402671131184640104554291692738516,393640733710294,3224852227480262616,249912470448704741061580530212209956826,1181601951116881242089172329829217628231648,22828167910956715719948217948640569235092166979825426017621216410886572750822898767871]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1723264999982908192508367353106679970264206988656334559836424831926986570716317497708788830181739216401640780863892091446428048140274854671543725885681483766953256478595696170057376725367041056768049741147064486092587345426145840347587668309360389578267239513204501229665990211119985539858821333375418203873163970591996835308479521311461303070139091492861502083833709969157345953114459978758489557371382269484682821631718273047994555570074019538559660029955403458421991221462967067115150340881452575982174313500504905429060273382341996527867496565854098284276878712005132529345454312771547189851527616228364363727230541854498661746675941586179581767023388520172955260711947823567312275560059970028881774486935452301257813192731290649963488958543333564114504603063702979856233538403514467043047054542408887547581887378671495211220581842918784559498565261796479380972098284795680288029121195373604793552797646302614319980171800091500813752410320980617270106957419321985732466099433357607352591817589344142559510870241285061521434606268906707588149884057791124100664069272666338335822850809279126399471011928969282869915267884417321479586673215801904083841788647802680740525971326857973706957786083437561549134334599700873503930388589275980511836920559657304216023487995671799885464422527398473356328291437470044023894186333586260269263885239877152611475573817530071972468141531407936353989027275974487196604785845896753120863635032320254716710830808531330418772820384493120464833256983541891756839119075344984243242037631956579619868015522161829183860366564856463615213394014720251461915436016561452832646556196247449839712248856669884407710667760627963023421498249397175676606271568255797353939429030536114991773224297805051050009626837813696732116489691507820990797978631168467774097370443659987245757272374746098176063016487719656924599813590510664334503827904066922578882907231386176812583564920448549866958429736540078434909603855114060417618435022056729197977091814513875461696113151250623836151299407167079712745202812679776388486528135348650363927582879534408457744872118115202458212619852743454969417781043334146157731252389181183103742118433392143501308676779837464564972777017597263681963819046040647673975658159091713241808839429080122671226811162432904321476633941712637727550867376235102708056030435673486119946686970916663568880853911223873229417939111356584499396470838849288847409722807859110525868802817516934782719439556060761272651051663677108686675314890323737047248129364558703697416996705778093224032229014447056921617111114992698406188428866219149617544285605233792744730576203537119796246313346280537750328459828385644639470042744139430759307950479859551538706000202139442282877002832146799394079605592500575705932818264623818421680351408441302632487481908704325111238906148261214094571179192029035270324815725394235963794129141684950414657021)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5983500205251256596974973034751408608541003254571693643852,2416744296976998177242364418125,2416750341606096250388237949006,30506893365320402961618717065877593,19554352559233979247999911381571694,36011990053599193241713,547623098325106,218002235469401622465695805461166823542,3981650504696469760,275160580959274943604685319674409392386,295005647150023187554441585,2416686258943944477469627554164,251482546378110312668207478,113023687031,468448596138360,2416686261453242209024809802105,36749967902938632198522,401551526218289101304999107275706966022408439365414206256964016513,19797394808945982849787990059686276,36750256177291491481991,409779651606661734117758492193894418782263888917095415038244952475,309522645467146318597036447,112912420853872128606908587533472096403415660239269,146229116548539546457785675136876124588,2522033799097200599128036224824982468113497503216298221128429141667446937318357716516066338846966268478259882052484176375,4575800174833408504,309522645467146318060034556,15543241090885778233617489799365820047857516102673709054378704492465011406138338449919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 63612075088423809322401472979060192757179912736836659115814737493067391487625640800032013024560728584260092142398940982520382892916261952416299519084742317382606036254958850725252991115128266576525308182619375597202913971387015662112043100528192178673467472548599738327813219855705013342695923836214814957839372521209111260462130569712130559379471391422011382686748519557956247979133353543563889514577902539930974505630787001994286490711485430433613026923932045563081372022115866484974690282733723291891252075921323430294861926377046672723418824794136261543872788777929580446117349087147595263586944350881706543831484554744722626377909819092760575600558097760916879158760526297072227379081583878671570299793945896371321171122851526142831249437451899885973613597733656009491679577313247281464198828805854938944732849372331042099635348020504032029297110443225935860764459467376991179281875576268780136787433318491562468313864839565986828532476029302361685411561426033073193233967727532982247347103023631180326408491657722029787249505469137252172772022781817900375245499941344231564457069901024219062742197721273009015854705829439110884031677126608979161246739304681682286451047785794863151546589440328290522833131667458699978235712146854441551218203242371027967079889330053118800357792294212172727506213344816310403541860606438638033999921811645164886726692157853371488616947822082362422717316004127222427597553407970295459558795266937039617146864616912589131370536681549773479888697432248863467887781889543573634655369585710321658143367044257772037059138266883129902490853540995723722527775039427045990647238201427873281998844982035039807534041883300111641115420314602110267325818364526676998603398843372219481593763487747509534455385911376570908161635997363579072172546434830910875176132644336819277424326705224878949502224409062517397542872985786065532217896146532043147767653886557138723810943804646282058800113754593647502238597309143896319920147024718444624851433857452144890075613166278087935319723893577643684213211624685674750482626444495070669101025089819010432923026932955761130718318684544757978875253693112976527941151880789780740568290670797368684625806548627482750426584157631884697700214929053528688411202878961955747656335204341902867054952019213353445376568560040110932832451533355116711747087247602811122400844754268540882849867397932525946913130416665777994732475119139293018942548895163168063498558765536356366724696272329170817346041144101475571629803087274672988181149768376805266437787676210939578758459681136715558058115904262562048101719632109474070172819645033778055938901492843894724650774234606104039946769281762002940384433766885728560994022344427363396920197071727843591212130098775707891443982416643640235209938522736755480677519511456448992045881612010570148415556361431912890674576815242346877048864097282736127211387296433040)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2069121502376488532262019579972065099389573,1181601951116881242091386101238852461435533,3050424501049698372590720621205,3723878398533872666537954482838,309522645683396082896181957,4233764126655847193,637613710826493943986240756601555841019674156587162607,297428516934245611226209264,295010370129103360006691826,3733781915305984529824146791411,44196019524696080702415019468565121930135775464617077683657721,20771713134087215127826616226356218,309521907705489559727774715,17850630139226545456827868071795711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6139612729787551851873883371762124299540208849322251297617729338012313405280551898091589030291054092005095177450622348235357433453715330053362103326323917949553448490013777810959482082168987728152347132518262513806529196163044551820404748577418884478464872484769574275603457494978583105826652367023523467077252440055841950579324803129776170127222479841803068834965234754993972922841583353749156585997589812575701524243479307142278441544115756402421519883856818548516260283233420958880903343815730746726868960021341214232233679133081933692944312988674492850179502935264711388454731042149752423884031532047247763810894143419355462122134925766784760705717162005731277417743301070508675984320812979093247090485614796838252401815140309996074787467071832421031876446611606928663204212451509706624377557437059342283130180612672575572419381769382400060472708888931865001932358649492936690508464590380754088492820782804690250184623535175228333578773793175853458321991466552817518838378392369894799008188292002918311900907248326829416808746075898249250335287082448504565313454854035797541951606514115738780222637143013684863159455155156629659725242805483133935477475697977427417603051079195218372089317356276081220175511643630893926028434374568258161539879388174809080296849069551765565899640218682746685758607934266621770963965198853996182735815165905272857821925422018781494143257453737953095855691748551839468214928049253443257931700203002200855834399817486202662413531493780920314942196288733555840052176439646150652834326170643403448458730654628128863453240238557078683047464508901981908123664253747964191435164147391930417658004871052136556846680101157920060633447880266569360883764327789970044629398865327876369507862873522833010915304413666086216066779775460353488305155322387040060333372126772598137764750777722703202596188436983794411637545020882376683507961960147895210687734038922080305098268383156765123866277248309795850604044738157533791191857173939682442386144572176773499337017613003857180846163754829185348993881821981105785734196314820886708760202414687213163095849111914965049722460697950684972054015778945369171569300287088399868946416661669436103233745317644762450563297437033970369018964206976603316365354152338707638729663588873786031023960818646201158350020863091580004761024466469537723190915259562747128135507880444098057772642417228056249321649547329325033677082192675686813553965522698328550399139872496051547051494901985430745670206785514898806004285573795853758373704867231769154293142798675116380944899349308512351836494797990931577209701275295086209945324251257618730506149183261171491331864152322037173536427671531609466423042286171136360523205579700028645416373923267906470830944315335908391470397739895775209853973859202712103130936772425996703536)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20690533973234595540424794495196162,2535609509748563508814213520440,2337513710559841927693408279682,114634300547,309522350427347328759078020,115168025734,101209382023,114632465544,309517775202462680950512777,2535609512109710710468713061545,37783526058004213341371,114095856828,85080409416844732296273599627350252736,112486948167,3733781919438559667069225147721,3486308759976618446889656786264,3525797111177821447951516573017,5909940410886059517121080597777005979756250366274945031599,170161711675713076072135289223885757878,277818063226805817298431785350772956602,20771415992205140432098727211343297,101211872706,20771693319789193640304440762834373,5909940405039562193512082999937705816083302175357633174996,2505891697611853758122102267350,26947666773497544624622674565811385261891287358920206707020484167814487528,2535592584787088904005767175657,261155133526665655663468010,15118178493857027882129963825946072996079262167492173854254702082051372940412775177727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 150763408201598030802320502025118425017490554593740634168189461988249163229046201170883562847530386304145597916196212891456331652550054566371783468160769866052337656933520733183029043409792821504255772885519949002350422378047244980287092336320749620029214469321096292242033926077245501930123376132683746966562470390862690739310144848191913491814801794956902661469429894319564884195384263930895690865954003000042903395612835870236045868954953302895192358780152565242548028713151710271129065103917868074623857272299357587740158744279439305282708222761500107902536894170871415235749477042277506122741224694264829566168586122792327451246653536698339115352399110340957632456501638382969134133244167478836235081279650448759675540577682017208095142323115646778667171551304858234355035126926233119961145382764708588252151146356499685153528993414539152175822032600067493529774912376974987266560724292502328059280650692428165712667282964031943235251591770259243307007166321475658284791979407629388317914741739288561788586362100358885466765515514100191455419626160346354417953694344462754508894945360779590232012706499006483173128242605091879775597416322047932875505793665859352179319601490381660590955476048879956102723796575908101287585458369473867743950191290843124373681559385516390642213032902557151141659423753099080957597478202464324994903829084332909426704041969060243909395320772264993393162621708937901986767977562698079638628083110469431251519010366470951363036441438354793554225124141661280403905280616390286768267665133686336257899538829001413492608272073446366932085284074913272435833214078305528393613882316624106585220550479765561418134797314894953068111491710737439804735077290794686318215294804888771336252208478499365085094321798314082497884136744138264880268343698395321575140712601326125355043759699092357435284686032234387941664388010590386985576459757530353745581512658177452073568065115110399228643883943458593981682217907214527044164712562888098882293677947441849002506217835747106258568966541574245915240122599740749270015618149450135944843102079205526283416930640328731619631993715219422882065421051184013978625351848977619081424649812002805529624353241314463951540922294136012327581955707490423035551233519579224259722976937353234730884048982399105442383583089578427090721365180757547372120851013279115761556895237043423111871540971632904920499662276236884273049779156580302101710701419117545080439473819444872448608004898765179642085006193914328931693149909005680292528562632341555527733023754122189391998454072001017200450047523367759013091479336952340103892388455612752347155262596908385716311158351408937146457660734861380281990909568028927412496309683119638522739414321804499299563871481475280725411412834808546566147520661354625162258230452472536961383042553981069651307609208964878961679479173142230115777789040422845)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [237277583079404843588110059891242180175,113021460048,102284041809,309522350427347328489659992,2047375331797450693488095628601432407678653,2416724951801295813707712208576,111949291201,721428272099555897265115225309377418701657490044886848,275167477691614204853775309866681638729,362053791186159569904190954255298305658607456845098429267937992594,3410795307186330604815356182408071734174763411016047251445437652410310,168167139277537778100984269539244154832,137392037870697263606948210896552437964368194052053,187506220982964042837136667054028019354676205236963776867598336346402755879132420507049983]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10698244371172381834213906083692362041014061882657671260168934433717797903467120629319083753226501653832110360504896268231511059858891489282297178314900308945939675278907631648245133502701952986224208614703233514506898094053077201406219943663283658421320356821663813481073157720485720999975248297876273939776103671239195490198850022760716785580444845665961230693960761752025803965241232245592990601485543544634995182622001857273230791395359422807654831477842701763925676455560455822692358694777994126125796868936637853674374239323599447439152151798071789337389642141422397392883059773044226491869126365765751046851061707699175004422111239595305052155902677696608987105393394108519308238032359071045809617534650965284772284166983928150164295892828189584546328294724701332519493190273738005952093924970280140309339729777468748827887187636643077011413149349867451547647375260519576154681914717327668557378960347216705805828299607731180851990183179640781295254952386002180071999451136865711114741225041799667669683359714402767238011946016883704226084401850450219368339229836092883804732211659790872950693816518859899946804475286012372106614737477416828929221509792344861112897585849682625809782329655996455152221943026505438175608542878190595310300309207350282707375648221702238677676155360031288602176274806038376075024861597300142010174446118285213072875198168570612761756754964754037520317903978971798362092435294237440220491707628992845694900647922116643514413791586586274557088045157039828809013809150572282875664520254621370017436554104448290952814422209846211781183382954573799483127523875807529933842907774802853718536226559563775245536241997760425830814614482484627944691060583122703816259885541225102570326956987803399937558627138562202595132556689586143071671327048500005192032522124942217926721511518031703095777929258923382870620925539054593902297072948097362206094576945747966465573847102861677346183667556176869615567804087574127825946400976525069221044836016279027757382181039463007611027382454162773638181867712630796785231384387367375097812197162149268150240867188851056145071161905928522523249785684833438038880381505844229356823699587717187007626061031952069175694124422473834593704389904607455432816515132880304402025307599853373402881239777999573965062480393101116410822789741354128785388737893032625377148959019481563145827984143676258493215264622277509221287637546350367784187861361338925208546561062441802786868935563475909553179138618923784179097084287500795079522198394208973157178265605505677378766157301508205591271098988490414489200559265306027571771336030800490315722829214895434230684791883727505581342137551838228072447500838381819661752332929377099758809219474831940790679053509339982424510183412165692449000328521253438320280597602504276969469)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2900663432448319553,233964330687431858985564340726730334331,77831965416805733158909795267041256118176673308955,298635670749404501880971548,302259202013680962824380701,308312096280054001072415010,5983515176145553587961698303743831407216922363413180424497,2139403405146746744934171713843,36750112053307322605877,295011697808224134318661942,2179001774795568617424694124855,30506001942105612290022095569297720,3763488853161065929439659827515,113022509372,91545837885,309522645737434884141359422,3909566521305735487,3909566521306521920,94768898369,4558164037853520194,20528274693979708235415442967011653,86177915206,115169993031,111948767562,101211349323,309521021829358088429117772,111946932557,20528264756611389824956225522442579,2812787166335804414872466628948,279293744178296237845061974,2505885650621626557101383459160,111947719001,115708043610,116243079515,3441099793833468253,543216461881694,268413411711560621195207008,413470488450011326327759203,538817878434148,2139414284149948771611616125288,309522645665377284733542761,538809288499562,1822466579672259847426824642925,3367343204000553657863777165679,4053725690921361776,525612734587250,2139419128709628192471013138805,3367337156567550485514051789175,2828601454055203193,26043881727981985266321210938630530,393664624468355,372358007887384040822153605,411048357058066173695500679,2047372673909416101696358834950747172675978,308313424607778891958722956,27585225974511820179247453560250765,272039746142106232361492885,115170386326,3981650504697389463,3723869932510838033847187841433,116241899930,4053699299419365787,305885389230775280165593501,3733781915305984538622387298718,309521760131528172884664735,2466271568035752169513573982625,4120019207563023184390914056610,3367337155239348846021986361763,30505942512520507894589773817061796,547622561391013,30505942512520507606339600282034598,4053730104537194925,388074043542374220093333934,2525703575124884535462131933615,36601799413621196595633,295009779743183624014012850,102285091251,3377255188124370147898277372340,85080734143383198393100473984323559864,116241768889,308309292032646041167405499,393664624665020,20771713123204816301605542233121214,696978714916476474264982386933970236350914,4110115690790947402684741460420,268405146561409287078224325,327668424647111,111409930696,309522350427347328490185161,305885979526554850129715658,479174071467806083448592376126446961828301,3763492480381246631094869959118,3763488851832684163550658044367,30505982130228542017157719531495890,2535602259293131199588933607891,3525793482629349026009961341396,116242686421,301054408678979835053253079,113020543448,20528274693979708235415436524560858,229719520333741153487626715,2178993308330280545306609066461,2228553230422868340097043964395,35274264416836689207788,2505891698054791874441326797293,115168158190,3763492480381408725489834435057,2535602259293131225977212674546,2466273990020489103136084238835,3733733552221550857218802983412,696978715159736631650144885105955707691509,295010370147111160102134262,2505891698350282099383929151991,35569466286038946718201,114094940666,3050362845242548135563302150651,149556000185657659631186443031540834815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 23119026482337081587282821256990484104629696129272287335246093256771685748401753122091699426189982571694045126778892859796223496783627532783854817754011395409601682766273118508678973532357179216978817779110178016598841729587667104583579678724834070864690345743319568097622111062613827272435728441670489161359077950847369235075384466499817291282533298889006523987342641034635608019661948405998663258485703575781418362430386679905794389248797600705398251386545228115632355043910232709673607773157563646167580418163205189222228194529547181938186340393553399043202451341069977991057371132919500262361466946741943721118162504435634673580230194907122624061829672092996589625181955723473257818729349125372836443243330740922529253465697559391918939938272227172144572796088448381132084362683272365480010069297471034925655168511238616261983677254009549354333938094797229294929285045621818806821037690117095160763183657904477414992446002687120715798197750721443448484557250908791734881813530345753003627607981582077874526908040073651475249959200610981560046394390914265401391192299346321426967366452568709915107866069915340702203141577639920247540308625596873342671459782590292621705048902571886597893280011109658554711704746168232586888076683760558531736029454187978989110038967716664263673809142554769460551686922957985163456835891439139716326088796310137191511948955061960541395003128777297691353097595760580893763419421114555345953975802979395405340248778404817961716495305431094289949110093263928742177504857318058602670188129139852857738733225164933524129212150065332157574817394544678239467968744730561716040049834834813170049935991977105383074212422480969046205803848149100956641269385650323830556618592366154507206447170850937841046794244223879689540380046811453341020921487499540438473408156004555016833544452372247053485133795080146753273807591419090151618246748759870652756859461565597092213780502119909432711112738291968420865440066043852137772654927257458065950757476785944098324878386714519332986761436248990915380175623790728430350189865813344754564694718773905925052631479040024259006375407759153782672716537728909034080176565764189147306319850506149115132732345221678784684536081765445024000475720755472612789675922295372444727838023410909230932949705043357768189218786570819132785191050482095978683549080834272263167608782244679440432810059641162341251180330542470055349412636439276008744232127011760430653421819026944615407915525741972734691837973549697816006618208723119040258162675447149275893682740739080762200142557904490670482906855461223058723733549664926214880307857564509056708081962000226456460254310001163034073145393368529983654585182258691395886780334338045356688951307349854530501530441812500634876506500785095041071162352807238439053742513017529357154813704387707534718168234244548138714292907248346985604934566268169333690608924277961469456434794683945723308526685468891873948403917279379915778861644521021636935940979754284688990841409498441637191571475825191330005653210530126772992528842062331027188141705060702028059930784410041507717332358342849796964034986805140738256296901159395546682252256900311913761245061914323661132727342365)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1125508632103991030462686182256869025419969172814438912,37783417958417406108162,4159633288820155353187686031875,2466248598445738116050577990150,4125695326173929993,3367302095947641991225313731082,222468621638926662837903886,115707257359,3723878398533872664338930377234,3723982367187467326339911819795,4017683700299801108,2139420337929748923379275768343,455778612383807453159629336,309521760131561166825890330,115708174880,2476164204180790063686679863841,558584391508514,2535573240645719407059767665188,305894982168248144163709477,229723652836803212342010406,2228553230421985696149980946987,111947457068,76513321517,538817876075054,4630261234711536175,3405119383649788464,14686049306118177408229581032956466,3050435380791725033106872869427,696978712888096815043700384670390925533748,4486062470865822261,551988664082999,3405132584231772728,34399838300349620723728113476444732,2436538037502888989450579157565,301054408372735060392059455,2047364698541441415170712255066095569478209,205376111140952779020607747143664017991,35274390528624593085000,85080409565408419409273415886410097225,3723878398533872664343494795850,3723869935315049426208776004177,2525669720331436369244125241938,3773395996563116707419159274067,19960169131705718057456368527975000,272040188053505202720514653,261158970233148043407827550,464033369694815,3405119387944755808,4129922732009881355036944900705,32470161110855148249698,3367343204000643734258934489700,33945288105427861021286,305894982708768070848750183,253902021312825652406755945,3763492480380868238557358760555,464033369760364,227301668694507496554766957,459410703171492704633397870,253902021276796855387791983,308309292032635029942903408,2505885651211994240328923128438,261159413819881673613484664,2047288275071379202564536148503400390861437,2828601454054285950,213350911158652800849216742856032133767,631625224633317973171051116414000811090569,4630248007016653450,3377240671420984715371491238540,29517763210385475904141,301049833021617679476105870,301050276302176912354681488,4630230441943573160,15745023091536398202709564798879574753651925680,2525669720921750189614031708849,3981527350535791282,146892432085930503468685570847589278397,268414002115584923433706174,94768243391,4630261228268692160,508976661703661302822216386,80757600544266084901756893431337685036722810921674,85080734143377154207030551772196119245,305894244658814945802494671,3733767402735228284338795324113,4238846938763663436497638007506,3377240671421092814961251066581,276875892503018377040208599,2069121502376488532259658396730630276260568,189425375231147869802389764286326645470,696978714916545807370400921198742957761249,3723878398533908695342758240994,308313424697861878548538083,309522645521213707139392229,2535607095586705494855033201399,169496123834922489874507014452664083280,309521317409670403855229777,2069142770024421090913625362110526580728658,275160580959274943605189786606227825492,78562805465716443806727869477873631347266789745502,27585275527173273435013798521611103,85080734133502650473727616095751119714,27666474501114692461457323891499882,3369037809536082795,9817686608908242480069699531580272,20528274693987530789730627412206452,295011108088938316237153142,309518217924320462598316920,170161711527160271948743985524848075643,3909592909584802684,4125765703511384957,24989127030200700483504968248894335,2525689064472805861817576268675,32470161148255189771141,37783490024808610931591,272041219575793519569085322,4486128434318418828,57366838705155597061037238707562788833731428098959,30830500685096632955806379701871505,295011108088938300935807895,2254189924100148150681750292208917024449449,33798488866542830003119,16771385549389606205713556529441638531110544306,137392037848919196018428872005521506458925913646005,85080734133506275479650433580506325951,187007440781945798975821441919410246468751709029692529810707414768461812120770165678154750,89161948669896691995552934402070047006246983345151]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 266664931820172530823834393607860362663009642961868606272883299567673533224385356661360156418500133741124111092300915838928518590973202210763046844686210651350900028945052134694320490715281102206791085658968418268871862030516102225732798423391296816811537041720679555096140405372106302250741525239992930967342517641534435118078460820266497738159071567062373400148839350468625521910229498179203919639941225543673970649296411474079490726462189605594630436187164072765981595559558817035009784188574123359363143328391765327275415887848192403441987992227211449831108206422886678483736882015008993384030088979088541827033090845574007749358876385927487129211611564431289007322785089310294606222891697359236425791185589993275661629365203467134592633654877064523649333509098866225850587110773284643599510178495257768733472129698536332763220631371338403202152357241501435256487805116195255040835209858706590450688510644216112532994469483089197904158622678971473490886480290384049271840076246550113427874956647869471126674982820635186823106183931599239009467392498676156477438999596502023059479234851672914780406388303483447086473462294966725125957548207891707567211266099517528771123615599766671467718514643068647743235903460611522578836059740143805273142220744139567541735100173203104120786782051405443728138338368734751542271174144233385801711208913136314057994410267578046467525090904707255572511239551701874986181529856939892667017467098437263786909269779097592491267101835538740847050179208411153928704367993819711378194684336446043354740930068451337002348290389699163428402887675968845433817119239780631531572769971638706333470696208127452168782602946348470468642487875125996741092957815040196831755891124126633096056513323680569969151556811502857980406017504303622377946239969405534535924828924996589276640491026392435276699765925228574436155783530420698906412285929389300217563962996934192287526721963668920813255262361815883555353768917902459458236160621131827345462980384905496988359934044232553816592175382877614256836981348338009669280345681834108248659171160043361723594853663941055427836749849671709567176819016655979257550620583319502159571988666310032901316319152348800976999614936033588643881181085655249760182819405537558912825824194486690316866973635315722993829470286593489060894772148011311079058100669030566464614655172661627577166665064100355368795607960377654115367253477933829855946963006102430677200009062518419916677631674572719320669258967151180849961921233921258431462257756152357996386620480143346791713468615360346786301515851466197647791987932120470831268093246646063491544707915494307371883089255003392961159149863918171900437596319916423562195049819464223861624241895769275803802013140962804663252971030431752556203241392238412433718967420834104874538686578336040009865403841435687590132780710248581634720436392625514581728282970951129268877850733038773208142003400179268430420601622167430983447204323735911344723976781626389922804795236207991146867417793416801661271865317556332852859644288557760496871186636066461073595753745603489877132420984153184334915570244444066490918765402923379910074968898155153215884611623660533451477990172869674698509230537499790906748300298198431638175447302631778898286359452254192723834563205709)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10884026937243248534613395312752691284942169088,19960208737324494452344765805175811,9318321265368873911149021615724841558600435135439221466126,2387020436816935488611519833104,217135016478381409652224084068420904962571751843838175061051714829727457223709,257530865419563517665387562,291385068013400438760285227,24339961226686310250395827815457836,16770857370669050256147540917086097514274006061,2535609509748473419240485954607,3367337155829698741366789121072,37635573774458804380722,251480184870609704674927668,37635663831053085713461,20771713134087215055784415351219256,4594166460012504121,302259497341747723753038906,37340551996411657495644,3050424500902124420003460687013,301058541002001273374516390,3179184777706134175467579647143,35274444571820121531560,37340191303813672117420,58490900147502390790198005455852807343,3723869934872273547238477407420,11374757671803362417099152322682755375787091140,3367308141019678125708655862987,114096776396,2436534410725430145578361464013,34076300279830657165962690926617848,3729330174547207423,18733987222525320927270656802742948008827692389,924976356483030000077992987179852485578137957569275240,6204251408000368999289225971242150796932142760632036992418,472846642587043,225993748123297664182642430146966594982,4269801720039974312,4558164054496519593,4486062439458416042,15165900697084577683212991300057834766845224367,23041728497696921485452814261298608,757354908202952226587352639246071330420563221460657585,4209277832177764939280869238195,2476109802223759482598521218484,1017766367496576415380734752994621431878278417794868669,302259497341730100159817150,124604166245535766366358273303286643075496119248325,500954137036009880975372828121846432277965,11419337388782780924555013006094598384135022037,2436534410725430138979679413718,2535573237251068093545682249176,228897911711943364248205052023233414424361256019018446650219730163339203323384,2527299878652034893021344109972709126763396051518227843259064712463607719550133759]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1831767779402883473528499071591042570084350022556730497782645396285728676446000056368647657779253978078480214142492985587685145361321666041390746485636097294844453788034341069950018073332189829648215397316027469595843120069859312846863071978046824830691140524200010473391148232720334724382416997834477280585546604466002169511668925897644879453257815691594425674939859632087476429571907321590927628843168345121687539524100728685670615499658633763498197624185096489348991677233610103346442314982967849532458841501248669855630341658266185204162098234257200983102758154795332653150588087075583863633251007048003534294356578303166377908863306096346422487620349912882987832984126083425292617802152983214599309406110174848067259159233924414107488002188379948021064533462490448828351178278145055246657365010108519599786517334348040506307150301590976458218507788946765295962677204910946461733068921204992342127402188210857338216674512098448957256545554302529903493028265068401126524959896582362132391962155171157779163778046805998759829671239211445576081446978644199380513155734277356816987980862678690508014438480814604408582654771729207263495001764071545666529925208255612102168482649129075885279105930966966978820131211771626408948193502172609291767678250513100314895724713076764142911012073608993192233385647711772325747922186606484557289972471977329017372492393494972853047218874007918227085447917175268692471450950693033436944883630713075296834255192145138316021872738607882812232264897648213969723287964471759626224569932765270685945967149370518161275401897429521995690290784616718994805783579362695120485778302085069511159280083738105414735968064652983024514095827750311446774037626012745755233485029387631732411933733624492505317551018088065811337351875146580128777745463124534585794216840227989950335632006374946770600092869531825045671080074113787151249827355772683410358054629274165632702541154318534830322215377735493776928136779881427276618628293479684254933679515358104561741172071823659813924512281657350304906643952150433517539930308187007884443596911715771484837348295845757792006685682958181741671104119054880167043500606692745411632517232336602625381909878730718334402256910387331889108100545231144217567639406198682764380975826208482843692003877658139592705284021698652094378624224705551864323180147420984720657075401470853953459572229650986116512625417507849904952875858632477679114614257037290144985785744606859562293107548477643682104080494332624633813260192344587556525968554173208692417338868143238313261208470108766446319797122999414488657202435941668770392301565501724506218632648724249568518186495718770233739396122589228994815663003424974306447246882612860791788102446949446290263628665239686876565493576254270512216950244233825781045887862285470876401233182776624736004797393044262144098082052912725630398117061738394716985056940265720412564786909668199079723657132403019884088642859873030387486140209596039789386737914757267468)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2773168248785530329362929952315,22717170354137377332263135310554684,4053664119340869183,470613796431424,696978715322035523773821349377396588553799,115706865224,28485213716484782499401,3152895787706754635,13738620298054461313885115237059477290586089040,691534195341860557127450378257168260015750,302259497341747719458072199,757354908202952205319542378082318434998121671556474585,512428528084700,2436527157022794370221465085671,163513948826715592325604758328233830124,2535609513438380744113234323198,35274372424054317786879,35274372443847674570496,4053593748449208164,416360263960996955640151948507820427548970843542008402310144075685,28558900526089675608296530587428774,5397422866262004092265109251983708565042505639,5709606073129982796475721409966271971029723050,85080409446566175637804836508893456299,4594223630059448237,421299992220591011485236829215256645261286884382084267614868481966,27747218134252147845040,265991427100954327112656818,308311653612226236653709235,19797890041791246993900453969012662,9500972287084772440599494899652845978140420025,3723995678507222218809292892095,2079954478262363281442927650752,3723877190198438995841274095553,261155133526670056931207106,3733781919438559667073520117699,9500471390110868836696876260580092529588185029,2535609513438380717723344644038,249914742197525363140272459833973417941,29856974738307892383735692444313558,162847711562510269136046826814946322412,213516513824501852465582510885919661500808659874477524894523863636828069210111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4729940651554814765174192531097268120456730906910116445199148912728100134247356451261473506993105349169114224254305918964637058049083140371770408410233867930450442806524885279958123759751734398539176513043894823819744645877065117306387568912197444889390766511433274229753980664559367819309850428880785064030713169765474659468203461795003290256818116454825655304913783918227778501769580006866300203104887777352882946786934449524736834782287170970911701160790140965671330918162073233964960572432591864049697449346245289234392948272751067555675299453772970899596003414554905852360730911582260772890650341128100455020990440897017204811211042678879974847812238425601256840686732657385812420433033336976784556738770223188643030477581821520107034075510322463335169679203079823718719569418672631263561449928764651232576329042674274359016498922492481882510074598336883686027415859077090337074379880410985935021574470967531003560500475009187528172271749312504882301411012123766376283759863250800747447574471984669742175004734312624647822465490042022860674938493935461278445348227941100483233341526930184975037683293518730789118809568064429818122985160237197163033701148069943333295511913548339936573522423445534430231820068779776640008748343300608415803788605697445626547434217792758520144377952365002857106270979158837674665509700742424473682644432977271959664646781831315179803920620643339313820954375527247658671568124886679841864791658330632099139261371936511614720740221849321240955965412726404499528166823677193611949735057641224798307533277762382237706809363357841265122458141205429508232811345416076480741976258932333472705896805363096828730441303729416945616778420603500981751660367402087335040114431616787366746188815680263949701454646315122661815395200762028431973948343379020824036093078409791424264843548749619435753969251673522575460654494142003112798840691997791915409155937190864666252534446832957609896549298042601433630911972275937168926596735393877629559779325721260412111355611111140086317125156951922363017557635756860630424984094139848845000348998760911873879252958127273186308497236530547826996906680148815222532872178387799324208292722997134818282472056305729210145205578863815700600474175960051743883589872389509901926900688261885184228516307997662417644401753561547524763606867189138502200613483647818029262351576821893124416944489242311978252997669591181596944954067349053920658935825668967069323858741051008639666388384831588794505371883228401014193209181727942726930245452884503460568349692932918009303369868249999484044128733789042252142917888960664507497397070881485780001760776451334237362956305638268337733711669471355772495739358225604483860518990225083126809448743148178281063613831799238101658808592986017673564635621957694311511614367546420960816636434722273106219147661426396364429081921898573452641550794382586335093947580474979725433398182824291867932)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696981374102783347463882910898697907349706,733405280515422001255148760090012262289143035599399207,3050424501049698372588841576745,10928590310697895508841476301007671060781967738,2265082282911558126204377463961807548623237,3050428136091370625695794997643,811318243473650799548487119374744941144471,85080409446555289696609179166680164761,2864621454982064538,19878871099582708830576626893433263,696981374021653717518251031100181190551995,2535609509748563508813944891836,4594166460012505533,85080734133502651802055275002784917951,733405280649335418634649426538818579289960381254576603,1548271687759394804733728088731137475704517804070704438639213413666513263287147569317000686079]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 23262399574250208017830128133801759599387887747348550958735697739032974630345493427975428897300372702971541693518753305921505289734223444740080747996508451829832980858895723380791938168783311938199783656149561283974974928093210461430926476092348098609200476387859085751815933854387876518942862991217418092192453990571084216927501290169648245229025957316358579834178323662878875521020869771141209556276962481258587251924091874083334222316723505536072354869081627679973663622178289666503219353959164543763561132973122739544129590586160131958056785438621893194116492757304142762147765426176402981643093546264938873087094495429905978219877849400868059582423919570066477971363283366768133736276024016065691627340923716718907651152014632672125743779277109834176845919369647492350799867623598753573776483668884355292379880346440948741729938421737436133822421775548221219362914075369366418549602763845395650137809150705351957984635739637551889056876899497850997269958239029161614870768032445252876008056048598293088600062867269311952910010948023020307754320072986973915433529682931551226956650518761672007119738441852440631526107173373599265437337048308420040886305008733066571520746276325838719969669224983128373589812144178542463788328848959866060479553923392613676603839066226856520149824402827132618012778861773546565002692833125170071007586915501012450636839195981939114535071581109517114586512123766207966296041796610606088875057347501918938220852565669397798276980386539714047364665586783881294836643819041846532889785449761210084619118886677954802921481582307868123089464111112115582949824676067100821580252980232512302971643211605898783126515530213803961470618090440790117268058250267427716115055478259708822887738868014614456716306788859992771112873192581092433742548090123977252697060716544408009653299353365299515172107890631091033545547102395855205052771954427222435505590784044921977498323775790775064416055796539057594469711632756766285306815338805710013744952070012913546680794031998419134694743854434415430696663961975332597129266460779748577791926335700990831726933837954214882859744726449810551554192980975179668469606742572469115836662191965250027280913654351637420502173877703040390714907982656178294641243940949388880123458173352205152349935288570586382703204522818720937600147482878485991976462518050683630966531437872604164303639683305532943677387292570253328737390048072635400400244901062207062872521446245666708151933859905900412448922830293481468109374060392768605785900499938335029020787513911688424588156948036510265379465769601698983724701317328788179966843895302016847495572077284345463130981534866020807554845120435993603331755798576231782799718194595833589951115585993086519514034430530788816816444570231472331340849433122948287412951927327218149710394705287579308455219892338720)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [89527011781582654008532555619194179619444469672545,30830530399284500837738250574932578,14875226307609604745114690283408467189805924940912615077539287708105397542682383231604,85080409327713050205361769213288131191,2535609513438380735317409573499,169497097707537227839052557058704059073,265995560126508718927522606,295012731618618159744035692,24340010744287881665606823780428653,11374757663827587932588897824515811162559818612,2535607095586705459666366147446,3377255186353266526451082472314,19473341764272217500552294321597307,2535609513881156660471224085377,305891440393341992135469961,421299991607526943895124726003195605335457406905964205489510558617,4697656369637070660659939162937708334575888050907080650691942171023310994615771117963162801266326235476044775,231612341010571974898629635083054992690497209167166302061924879298757445757951]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 23755754304542898994887167730268839045317129860467052918590795071125522915532619866709054466107769144682231949276465730106771161710107475545784232630387703718739033784468675625188431406151967719428745908394794320384050016952958301517874911271082054737994215623153812440254152410271472937029278671295953747978398905916008550565858219257252950488903747538044991030548652924525862903235604585604144618187914006379965421113555815749472333862700393948344781658356561474064955138988243388455405467172699277441774064032030266089540627786757971639232196582316489333034296182086927945013147340605535948931088496535013977198905891680714262937334570885942159925196136896395281085943463193601730036598548026643198432155585562558759212088405066915105528461732247709290275274174760124375183257113089651439196161444759207434565637268466921689712688759131281397226320430932970783267455760563759096293445461095440059492614837915316091157629706280901722033219108751830197100363923618106240509660159807250241924276891714499505333054789057883346732472181402332480467374127308861152121813187453971008180659805493387482503445774839798778909638038174835589727894813785746771598522131935865568133547777067598521428811472732592269583067425490588385705861297437712972839892049899573919146715201555411962054144863473061912300069305440444113114624616913656908917677087013779339624436511818356282744445102956003516505021573139100571015887630810249389302684137720047990876799590250747934899426055549023008349739121344376981907322323631839614417271517609758611875320293580929320544702983625871134630998595740315134797289029664095864155188504553315921560925116779833645460453114809576838342264515270676974770114385966121182000982717331667543971638677056863439781322403198688154031328279782126611492324877176733530944162411881463149207569287240741535766988003416662882580153203374476113579854606442761147536900979569562860328320862484030785894433975287025440408742399320416784354106795905771504359834938840798750415486799564289681273615833396057008124059400672268639865844091078985264012809266991598435193543858297914709901814714146565909408711637188772987011817450755627353869055671631373470432968627433178118523484994178201809678583221123111330668675444925912886235947591167346608694899188918098675459818856434522205029906136033811599744006602853929201295029188789622458376657887706563875242371640898998848822105788642934330145720903529786044655434863487023423925318874691110435974863966952432228058704735221568438057814320569597509192855610663140413928458057800954623934475114547376974836049270714314122596586858379072199049114142566331677655351503412680274873740811509176855862192261605779855810165839097966752608758058350619829147691502585411055769491305627799417103941181825766236439596021612203166346639396813679261563111733724931332700544062868)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [631625224633337783838457141342288332074118,27586533274253187381373096031825035,3723878398533872664346716023948,309520579431803472500272270,37635916076618324094098,169497097677846010301360746454853233829,37635916048028336598184,3260969004756774058,295005056854177621121871026,37635663806857926159552,37635807867068273142977,11374757663827587932588897824425703985102859537,36011359356102146698522,2228553225847157128276899802395,421300393807925632531091691847070609791118565117006469572491357525,261158970827684766871891288,2228553225847193157073919126874,78929162184074448003051555082097475826168443055462,231612340889211071657205602231156837460604081022764433578024817826282097487252,261154690570570116933528982,252570844993723508733944868938359680409,138854074753141507656866020903814147242017778773408,1897341155363966024771412013282794036785196201161703302204765924065173487361600949,5069032781183353484035836360945258661306461251789031625713718275222979,2535592584787088904004961873348,4594166460012506565,20771713103860527412232160318303689,83086567334034467470276515978724126156,20771713135295107641551540827729360,16771837385879624552580341709830894660703006161,1529994602086104729265390968916284338384343,93547479394388467022459631552115124527506373225976,85080409327709419738482046385229803001,49017127980445708872144490754531232395122774853926602871811580,2535573241531181024815543692799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 10681154312840607271311522165955939699088668187266497868919016735170456018008535043874230639055845824631877659584975361140659718152594865774936610747535087704058684002588913583202494384405619139599748795262542644155683033892091184003562542074144550665574515365654881527255152081173067048041343164436701219081233298415757986577445255946737199997992193927333740301066072509037839878830746737892134996442693313109751183347071741415629662255752028077836029162272501045578131435280762482981033945376762389953108970259105863661252882405176807389472659069917375766907833983119287747600740305790067178552837589227555627701935088046168694257459294136413137798674463476352678189739273822895357866001263251747750097332148762709072347956898191701753816599217982083922005748312291405647031239721665201662538510328535461350030962104009418406548378917914630401996287900839004696288747201953260555190047069064948214796615077724449284646037457283408371508492517404782443720664906443625354543042985051958787757728683459365654438743019475502752322471407736985659319735501586731205515677564140064377736316468821108705896991542246585493804156663182840346927910094688417132255386960027790108218604499600295059188940055066387519198413103758697156567722736248148227510822121201247394855585670144201849406813620028567595903603512273096149026967315666024961832297044439746092021773773916394565854983640937197676952563818590392354235790576263525938576395867786762832415538331682901647672598294868494378193502136810323190430340099620237973102970665154281838710437467388403504605592701462864809913216239431002815143920584172675881426036981354073303173032346266879576919176003524530660214136762662131521572960480130502904115927682461051576151946654762624129550163042894645385196226082202045420908432875845699757955028890866724527046607649598159146472644235868697207131865160356127563258537428505745399193674600329699209232991461565617816308592975621204543384776681167429950503839242531414934221426166328254896153287228489738422044729182177712290644364068149640350381927680446374994781669136686883444359726028994117076134685106394886420026935612219386163056847129895797131203845819316938686285377128763316172859268017002242815435525573842481814977846522010054125880176125336254732112148367125482751153101566051909065766421462963528355312011964145704504813050423985620397944859348874420084168105721101969232126812019078701366247789243235773679924266879069617211048899263766953550898378246770715222556959057660599800449228354059857688222369966491206466178374822004804724413678735782949678128355159949266047695833942109444850278379622179836023551695253132871877890077272167961178695716297326757964368889712881765852384031009165717717095967571145391537289264124516787217354317093498372891923074739280425821182738355685567374649779426951830649415313512627693923439311358772618347068)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [16816155845763527565027315323481456398024191614,275160580959274943604685319674408873613,22828256851946782815527547550288067397470450790105671231043860954577796542348508147354,51226667806268691787405582084147459260064233491651915793444514,421300393807925632531270097731556734912310670474953344998569291550,308313129117545159704915749,20771713103860527412232169717477161,20771713129248412454085742837116715,28162468529840539347885588809065448796784732144430392636682391117837512546,2525686645587860659281306333029,2525686645587860679074663116646,28272990799936128976519798273348498681170170820395918462244038513233637238,28272990831202523518326462659184024549834783793798558700954088793753137148,20771713129248412454085734780874749,2466273990020200852940801716223]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2648059355955238906864223309368863641732274673036935300784609460474198558922363800677843349372429436463862982488913952853711654546020191556436129427559790453514174165822409092664723247496502255202181709796614123651038510369342168244993793758997395657662469698885072759417286723382592290834592440060181353741980959272836381438164345616560276065610851375496117434310063133886159463838932227887001143394932758614733205507634904424964151691156115684968713519681667280595204619627651399332328694414765352131282402839324099375911686092039881883536881477127942844804535900180593872762701931917727883427467282452503099387064481148775947915557005761964774964478241772371418839063457459192565525579341090300636923934500307492841770166829867277229084813225750765963547725714318316992140649069584659210813949316748874022891230588516802631939545987653269402587629517142386592605334927436166494054424415099494303913936496434166606783792795346696600246236612409395662459739062167022064343371982207279145705632264874475818354267120644513300125344021153647025639059967499572361738724490905471918741925606265419285557188270915865400429027733527305389444368720030420612772413642040788851110379974292345146464388184206669692044136725277779142395219963255522934542292026582468161103102995033136567930305014288913577433613146158321232012027656707148503466378404355798528622343497388307564230726358083818599817591817242830968491611107195690806996941351604514157114017804766342692360661121268740062113955539567553735377433640883030819285175947487948357406003955817525875393385874744213164651925999153826042727080424927497701268932947457955470666157738840360670150883538924929807029844068175049375215747845659226631880623901704279485031179963702461378348616663591380633853021501659962868196912285811651956730144717660067883463024986705377591502251027943904180234068562118454777376118773736120686534251312061813563265008777159187950420538613992325614286854078872438143561909483271489657126444750508516672555902286226052914666214329081130836353283072099314011118041406489332601373189463891320973198886475020278347581667474614914361731808491631302661484163721656975149722359174488334748345234792692155955841834014018333378487478203574476829210673784038286414366111854024873893054520047762575416414310113356951143767820267829280785908907347376826628302977527862002360396333944167489257513589465755038772134491658779372104505853674612715342570281482002916138643579150571642215027147206574310422843522638671330755414239061606455573464127727569470243629361273824660841698874495347301811134805014071448437973160193289530999453119067410341947855983785811893446830611953017690732567803265593891028833165901477554839919790253104493973479372054096498860566937377961397110607449163457394912175099158044861506212571889531014908769)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [308311358410295443220344871,27585225991437814761618774327341097,170161873994446093104884662605880504366,4594166460012507206,35569538438201992589492,37635880019229707382984,2810521070353428681,5709671415985387214280922161650049456648630484,3333000207026237654,295011697790203145453449434,20771713126829232270789476226216159,3763492480381300689676313407715,20771713134085296324112199046672615,4594197233455870219,20771713134087657903736380098130211,309522645683371894986715444,3763624253738522689202814824757,162181069709958823165982806009686143287,2416724947079145512409830961473,421300393807925632531269558724287532145784544489575173077722345795,11419370059213399892184681947863272733923815757,295011108016880720856887634,2476175089826243235139169104212,3451292826074526781696164462210951184156663880245071621045787415687514,295010370147117771401081179,2535609512847940792173610348894,250569863037253999955964889059222499679,1897368296895957057968872710781000375734919164492722391851705915984886865263473007,3451292826074526781696164462690070086577327721202054718938995965178243,3773381483992360453135567303057,3451292826074526781696164462553957139808952335816704875966288680595960,93547479481512717547853156279814908455400682303999]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 16786418585999028141726932668620504377438592065952238224595567137281041327729381673372721188044331386440354553452182315351192023804591619071556473348218316484733578970518340587578677983787627696015010575579085733355314702281591364235932916188887714386029066481279486970966808951243222350669913222098868289135282249453148169708855046992618531764371255157328733509579465235494573899564031926496220520149844424705205384081857745294608732915198016053940741802830427452222361176172298411573160738549695031389213543723836286193029388936500687018624688135945233298013143575799575638217224748995125362242053297086288790649827772306217754609069275089773592236044232060717822901596355906295779018218328025843739786491543463484102590089140541785071027001418855303146085574328255130670848308516914360769103238686567089472507319061540453438292543037755916719144034692038949325376345377291054308472351793848038665361108928059145681704487549581381518024661168450222442459294252549213059773779926128652640788414542264408921138162582668628283073977811305172775751789412206088878157323572417491038169557875729884101472242714865508226954881136717414409070383380954534357382032590428743410075253775815774282806252813806271062857405689878125130505389669341511375255723575350897318370816345550636011755880830568131965623783838159468232739038131068409288720361218155514618033287981192437704926064183987809126658783357582157540177325240077362767654609203117144883716836975023009048375576539267180414394802427132587277677167711511792859247070117459860858245605103933068085653078357610204591125787909158851848387652808129345150318579356411265351910645399206228439624961902638516822456160183397698716458698679289740944687601459290755350249571864627044893844362012154609843820330895535710837829749471931648086734524165673873138133284428218494318327705922864828225386884857172840642936264434796199479740687117335531927622322154055582965507914953881675938268254832077093516869396837856004225601700618167055831275745893866693852882073693504807598733240125559828038898389623065078833227820370277670903053479331159084724294469876339139602893769617786860318221413028073552662834119681818399225936044823517703458034280983060522141162985314702177220086824419987467397244199902088477201019093000462217488751540900841807268983916301676221111915628384437050246537050154229490161539121623540396355834284290779977069754021021091566923964954213538593737113581587046049154973268416348889413643688669597973454959590765781541398423828416183110968314617490972502376003190352080799676296154417532115630534332776920641343592768800461048564424950159409995287001587021792926774696384206633907840094631419820872583355569087048077976484760708324154178720175209449926208625483615169704009672677060276124634205762001012268390739110947658201465412098299009637499901408110977329984698192182313816973945828778716229781812842731560195226262431395459148288196)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3405132584229155369,1125515574459775812213600940895481980455807484165894779,3333061792829813372,51428270728506546939852227762768593928587870563726826322408167,37635699906023689302761,225978171401102459143261777304692011754,28883300214535773545686455465161452,1137490388571315917745805659114979001291262270352569071,275160580959274942571667651546674279153,3367337157157936372267916505844,309521760077484973330576120,6277865072220862521755482696436964256736529312258858562297,374539887879742620762053688683005110318439056097971796320641702723779740185346,673538885071468220550613410496124794393361114301084420,26505739321147592126867873604865348847884872117577695268727384041853432613,696981374021653712680776631060793294467905,673538883778155733933437276586771028418627169363047238,295012141214655439283827527,2416739460829880724130621469513,295012731618552189046371157,16949894967450083475840103564243658275897095000,2416677796463207175065404617562,252568654493521373645191966818897376099,26713858069393739002726,71516589888515712203701161196498006559465192470927030321427309,696981374021653712680776631060791145673583,1239249994932720803746507193856525703910140692605350835,696981374021574484518262312653613795390392,327693661156281,2179001774795802811204803113916,419651474213021232288528336733266878637227100719857266420850504665,18555445165272461705228487024661951207678358492,206900552393192304171705722410760188687272850335633751313851347174854176343901935978361831,308309292032646025866490857,343797080735246571212754625324793256145531504260269654064771101575216338711551]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1237006830247117255947305096923847065601535753051562327522917137546198865061799514293748768950336997715386801444825708808526039261018144792828840346862714953358537809756161801503905012273795242546949044893427933184787428113793102471077267576021742441272443561371588008812832240133930433013784987832774327228173963308177886018355822182976470981827516452873159246052460237270595361226042042338764525684733302103758770035606404631609136488631962133661725437182167598951150544340330602014192831992656028802646943814539445601428925424327149011290937853107956090109650449187030314771414572815095522159908892024349001708492419588800280886925617057380589522010625091352518713918228137520689871779543053260961842629681916852436985343992558908829357835555313687429166063101562641363360778095577471463529205248793689967677319382161134753345123114733972800605355346971047878441691939332998598001706472487021528226206437685464400173078381056901069233520902839982740575858862227423097103044243727983982645746465197552500756359259478441883404075008542806599952876132630406583134432257592111745367827092560618481894864138449695857058101011406025354876208003298346982462991344238250718988842154639296807705257415866020764419015203444991344100371843859299965784795425617907145028932375879571337785010409584578125956761704803418933957245593821581837521115094367903695144553251307146056165108155152123099737679059173147782327163285302855833134440277480191944021591204338167780583133085376023250257157342395783177939589846504921621883581448308435785108960195539918943475595783132761686473632396992006042936645848232439129745567438799143967684194452289796772053678811608743020185293382832791469140706943338716423427548067837778094702050618213790564421854370964492465490407794622022851827040990895844517218756209689521181401655736366342108270834480000539671430789516074953122450965857661792609926931259664862001577824383054102774222656951588675766780024908776632222392575145777112551650298306275297021226204075789396386051263984071040928458466030573180099167045887510128278836437588412318567542084592419902808369126321690036550022065331500329414367431486249386129769454817019883344762779813352166514769231655125033361953273565514277914790150587476008550495463992878619977925020053567692995685922791491042777077326172227408737385330645414206197514735035944010883902778204533756400204280587163307675902708026019307519868560935906828753472171215307518157217632241677865776963914651085069702558392870052015584502989863935007072137008683987528310713885457093646347789574283968332707937439795931759595836374805524094251082631643947077188448614765390996590676021342000456348357360982345747004930735878059627982921943346506541317399963145140485686573600355454124892151853938500885550272296984703263050429809016688984573764402502105133212688726932265874548048407770992156900726334403030484908039276686954994601)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [21842746550680366232580,16950417572040057576789806998971249504626455566,252571899154132694743625041960933307418,3621195402294604827,33797804233620110849055,1239249993326865679026268544017819230538438750105089061,141579090559563139274870355720207610931,3437784876753069949882175218335714132305254791225784917268533185230067,203565078921635350452963444200694701070399656486355417595902508167123702265094,327668424520968,261151591571659518334743824,265991279761195515935077681,265991279527001735822718258,17850105204286952136353837123188020,1889930461431921924915269656793472656809628908516573666423364336800294429369185614,169495880515330683609313323183099524436,3437784876753069934909090943880613735308503680047465380893504282441133,169495880545077516459326008310153360830,2416724943979461872136325051864,4716004352822623612479308774921071820755957599099237574328417392039912874893346252227586263311239555255252467,1904778988950470036940956590730054910141526961178201731252717028102282503619229183]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1885348798252860588904624187268078107924063929070251867122401086543825089379412079815701778303851186932343139616356014960756502105830804550470113152292654569854887021733692028083673400213537903423745863098253277437835863843400785676222335160524927666500915162538491303711591929898696189618825266718973391843451725856416683148638422252938113173141677844880958382458264509561138664663940381594797603360947187607424623838469456287227669641776207477798211832219860058156507117564106539867139325265791212904708626259744431451980794776922527540885622849653073155694449911878316542060847087213067215584647791991676974740074073523830691885260177944822007605886600012518273939268891348628832107648563587198384030626769831749477468483777429853953979882007231610425666900032458557919912118128413401840423278288327912842347178461669782678663426506210482555037239671304457228790791456838296280299893326536466547748153320389927971595153241703335208321303003265578886156020396205535176270220198354626651978965286294189466646660934880254594038815753743147962266473472366219110287328269478425220911745863072627350611567002254919583384143574805713457300732632973112943502387224239811366237300664858163221392184399777791279964107937930499027574191431634356225141534250293262793251184310773164531251104810725055379042106402527421002430554975299280796155342279281452065921938556382596904191269433936555989600292794188161548279339258030064572753726646220694293750036751877054087096966597682788654392252597297994258454105391892187341790162171887729375346583239331927870975150522612849991667155906340826955011106241497100818393150558490501793078712930649796036059528287661874894014940927881554922104249273526165957939821682587755584365671688423594750219969796076287401887286559466886275719411839877800513214565266657484232657906443454938927368460850126310084152763710527062030315182145083358659877119169595366647014155280335312663649781882470346416473597804159025958046509529698718753885016607706565928246289653912198674743337640789812208686593444074725671021500052982112797726641549884252085475375211630447636580864189494826131296857719339708770730234157797343420849910132773762263389243357465485859894066016805682799905686697645901987011289265872657597031593334265588763589132721354890071447758753765411896433187887964163395068467250693201740432276613349552850407409827929239287409608772372602040735163080834417950138312896126478304361263774415489843150045984420140445042365881558926861008592672002046544496265519128213926926704110830502009088482558906235819698483443553584559060301566370553464594370311148182529761666310841858657588844321749317756099669856304623926033729973131241428968537684078124375045866466931400865461322951249130482895716370854052650178332163756587007408754124734227207356588704808088814442)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [295010369138117904313529906,538787542873652,51226986598269193394595738913060805270339279401398545102026431,220755175847961727740733964694410057280882640931036515244844469640426854692576,51226986577313816472531370562664124946052723502409360997758759,3437784875346925586402724272406967631369884788879021881542639226337083,9318336232972651068844007160698746324367480808822454236998,2525685437252084528058115995470,20690543876752105810274801710053200,28162414600074177849816302846672188649722783872400371469129536893660575737,36602664210315654477819,281711595204945775912859646,308312981921943319115446271]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 966452677062719651997529939666078796511955219918014130082548930251476744680807111029402642470157707193049169922639141189363478911617855694530372675533227173976764386642654734270420544905289536648878469656795262392367312439542716345482119051613173045224196886134669430190591811303380982293826406193226140010849430872339660656077384739703540871121514971490793750388989705957370837643352934358332013268614783846717405233389913917898032103462062330072710003474836333161359812815748324712622353112008486174557226334786214585136317400570736018437520810989883096390526800888247679904973679404453427528497162247114447210156246847073339370569545862004634587803513881227642353398261263166891365243871255241148871399340387409731634553645079674443651303500857416951059435573067816356304119094796523648516689637944616260570582045125840773269469801893184984345947518833913990115952924407534789196120116390291091991950198815857426175229930502387807306291864777622764378973940158609770080830332887280603449402691337844039712398034457887302721804626312619208448620114162657100655355062671392697978201111714244043584587927729994152526468589401513879587104332044682314694961712392428528559861750068903257477183299858866756675657305428457127192325975522260610015653027494836999097893640563878783518721040987396776594113866976744017215489486519150219115328875037740652397708252898769822244585656644816358296334708273515370404378979905304728934646444119432123272533616060498710837525620301642939291165121397573263989072465874045376682824769636835214285388341544557548144446510561512819043578196582714095142545391444827804547552819212167643923974302570097275437902767086550065975398281535774424320820455910722547965002119606422314257129487572492062137604645861736293583156645783139370276221925047612809658237440173088921681202709795394100376121693856804896414553747103486036694915834170712589382735657958783928236570357463042658192481007470398633660505197442660533012878772144278839397363284023028120309667880189358067601017267402497426102167681883007899067832532675025384057148379745927064627240177332853435927443553266127977490012620676030735053931940877746420420736065968899454716044057013285955992638880319732735949888965933827314431403509328251388556203891808190096764784362034929136414094673475886408487599249948402276618319157045724015499393057730009817017146048908120647457982323341602032583797101154212168341649633224001879058753892261978630587289904757193947675368143249018199382988023506595115214318941367191277324789711995464644638525022173351451305074716356214427768950263814131285376455332279820648811143067206930393755560079298281366579796944314602784473434020385830969891019915889528181210574414611617275039144187995453302539826509625402265070546632629387304490036918269609251837)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3050424501049752422387882276967,299847991454552811915327592,265987294813891301225674857,2069037098021378679838680594260784024795294,85080734133488141592878647091749599403,297428516934256610372696305,6253294259926002987305748964511423459689017145356504676734,125340634514061352133636561240756930075297311159121258825311259321068428499429048617154993,4120019202840044132796371843506,50222674714807375009282067274133555046300913727055452510894524,127827554267748471110824327817996820123029709598950333110510739974182243826040104657762815]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 902085964585243090442707941166790323998525914436316647843879101215140994096083340933668521702059195778085322527925705815688432553588564059828427464300612982745676352099282992109545945633601262277524646413934111361684562581030693927282500073158467253109819951115379823858752160994607947352895345270399218006935060267599567167259118079502243883760946824046175315441575046769334696996210134758639661442071130911699303121405487595367760602850629136115301942141607221041595860680773499865169816467123727125845223627218729649390982376996883569789867962072299413608887164930271099922261279912351184185029343730819304998245403500676696211300883076507197638239741694894338939447974298773974585583464810201955824157914089013010916040743017434535108170895157175277699875201138501848193948669159914879891947251526829422240172426871548467777245400769144339963909050350028265303627595978351130706475720077696701199174980960030054388165344035366529124957641554526483395433704131406701975077889443433640424816896645255685487367294766569586399769090669159553474305219129744679349185973440726062679110536272686459641058033920252375112820157238573817822171352380038687598042256529619807427864206146364016820164970275816079498660394976231199016157566632616080739181344135081381779262512424724781065021348894246747610361086585340303151818450389586432180840070401403064330236249296448523332773467582250105668118265561257909349457304706414582404263501825566513098548418713548899321920303750400453794941326406294979852138768981591873369337911499467917030592413476651887798321703602878997209476885011889491131747828314362253878280390886779518044308492968250698592328864250280633397026855513773162582406628738132758604856861485878723499532648364432565307105700868925901194708177601361265331248446451369566051630334292783456251919369051567502411503537876974084543268722628390131997015143825932817709091913720078235080644795861996955640121168598977800098474798058227438391455755208202420169977710746469456486689955999477337666634112134578259267735272871992189666457819904025987860931400493578706980094459517167021363069801278860245081800468838476781327332948398314949606288309217452897045784075298017411110094667326702149929077537745016478897664107106829176636948727860879539438613783602586566894807330294503342447761057765118315248350936669229435492633332265565793745123725560538961032805964448826160156767364460693142566811430752237696718582122047426678007027896825490922249477703418831850294754961358879222667745076296133197664212937764003183804781729102177997436612041524474954885897003525454645520401402107644272031078338257956960966327281550504526592457332623811431161795223302516561870222735324067151910976711006416238349712243322469512788207300765794041684747578101148993560486606835413434816)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2047343430893508856515712272018072604031542,34831632655246777530936,3405101791461587514,332092512811589,51226667803275540627497780205763630306972360898603057995463243,6253255347079533642682826061851831180474548051238564805349,272040188702045547884985109,10385792154261403776670171677899543,19797969280835569518417393873238810,763336834181757919693273229297840634173867794824051607,295011698258590702987819928,151276303452568752868967935333794168824870958906278,3723878398533872701730648800168,3437763482984064266029603043034715389390987770487854837858603943476167,2416724952245188607386301283283,763336834360294549710415854800096316204308485865094103,230704402043743882592421506110309509723750495184994228174804865001285042453481,2786637970423268807811495892577401445306129675314283378929474358775927805277780976,1808419163982704310742755984075051810063292022786607092383891003505382073721043967]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 18326267318224459680470040181914021348522690282216519499822748990234963844337833719252040344675784719373010872214947995425590367211691650228143917150945293739808740335673761683539138765010823982876809972153048025487490474791824288513911844774697672797980039920380689118862509828675184909079038550402576293127498653632958993574189876997470608633024696210174547477904619354794864798500490123690903025067330647234681813283803479591023891977253931691067719478761498443248914386016294349424429345654264204750452306217458684377100016598550242004330901353553965288294747152046506339404752140745644336904686135454231506449380087941812150478534326455749464616435406276352298179328936053075817113595572418721270139327533640810816875290114317043898716431823072357949740566280220702641596579073010033719841882089080768241073132592193271291353871409569480026265309865969229203338511530222933909614033764821147250831867615852688349382757780455252269086388951583670110108890544162851319203790265475784817508232689253118420800456570262803045224411922757081484092380295782945252243127808507368929159576855385166869088728210948375977824817361930241147415699535090175805956188100680947229116618184820261543182025370184165840478521586051334764221219204947927037137248432766315595039565927779610411023559976005525545889327865469582252280382978746879686326189160243010806570982730426080924046936082786972455140298153467152650520563409773941394794053095083125180473254359871517983242912140777729569888818470099417670536901595344426221119946379402878778292450421012920899163870972277630721438482931771482361583608002351702676301266953153243831673342188874692180980198723096285409512847056180419187571531141940948626807328400217391964616919577229337339688504373984321540321719154599012769167423220361090896743262864858504634102709754807085208528191127051751978139227888394663329950484257893368868168403770982054760333357353429100470935658791698195461423718954993040986945586254605063615101032972114201850757148541562783417647147754890561882307739665990468726915605529344659358725455309256689629076076115834190236635043376129454334878902519117961438172928403945877929688858126172094396337486856694432350634847089600838306936778720849218011789403135459467772749281285342991322006314897829442735116941336229299196575062155433149113831525038483210988043178721442616345301586607211673064776510117734530917725202436970849777231973367918264661339923319634142572488265624967280792655619327156722207856212877073205624942670697853167947745438873121106890304785515963123716379663752029016130461077917542939211021314420815364184015126818135820820424092005438468366374833314168525690015218022622534342827985002739432418086120729039205395648304578730602357520238686060037792062013043971236189898845875647194772223898950933848688758162084426341293484)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6253255345617897814319963137723202639055075098924908166388,51226667803275540538207687125709377494182863908507079309409537,30506893262560675186602127021325570,30506893262560675186564740404755716,1181545458683631829659652038791913268493573,35434118406,464029343235335,464016995138824,36011575443127452581131,295006827147071980487458061,3909313615108521232,3909335605877947667,3909313611885722902,295010368921859365391842585,3909388382436474140,3909388382434508063,3909388385120894242,481642735680803,3909335605878340902,4017421996933463337,2720464469087763756,543190959209774,3909313615106948400,3909335605876374835,3549128999011892533,3693384937729834294,3549129003306859832,30108635386924524420411,3549129003307253053,3693384928871464255,48598676320381411998338701348762647218820802297154,538792912633156,538787543924038,464029343169863,538793987554632,4197618765568032075,2416732202847744535641564790094,4197618765567114577,3332927621004279122,3333035391398329684,3909388381899210069,3909388382436080983,3909388378676411737,32469800785501563272538,295010370038993982719671643,295010370147111172987043164,261158675986180504375541085,309521317409705596817259870,538793986899296,3549056431244459363,4269685152475921766,538792913157480,4269863279803907434,4269929250501573996,4269685155698982255,4197601170159844722,19797929617176841428231210399317365,4197618762345889144,253900693057180352771145081,3404994012745973116,3404994012746497407,551988125056385,309521021829217316309450116,309521021829358071515528581,393660598140294,2792522055609630088,2792522055609695627,3404848873453010317,3404848875600493968,3404994012746759570,26861179837989486640534,2792563859868564887,2720464469087960473,2720363298985622940,280499716879306876570189216,297428516934245598341316001,2900529274313129380,2900384138241260967,2900529274312998314,2900659049165962667,4017487970315484590,2792522048093437361,3441091004450422194,4017551756753845683,2720464454055378358,2792359320372526521,3441027207811513786,4629977527156751805,4629977527157013951,4629977526083009986,4629977526082485701,4629977527156227528,4629977523935002058,4017487967631130060,543192569822669,543192570936782,551988661927376,543220756856273,222465965343991384744148434,261155133346521670568656339,261155133526670053709987284,295005647204031185825709525,295005647204097173703245270,27747218096864454393303,295005056800169633320156632,37783111678449780800985,309521317409705588227325402,20771604159083880686265386021043677,309517479982482315373723102,309521907705524752689806815,309521907705524744099872224,309517775202462693835423201,309517775202445088764476898,309517775130387494726548963,37783219778036588035556,309521907741557939702283749,20771663611648759644268030440979943,309521907741557948292218344,3404994008987876843,4269898481625087468,3405062204747038189,3981597727599246830,4630186451814727151,3404994011135360497,3404994011135884787,228505427822304283288059384,3404835679313477115,3404848875601018365,265987294922175630145371646,265991427100947726281358847]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1187879991176510411592935560004296095924878084282571816824027422246876644232809636438746264098591229303769722479811890838549325233601432652338948725953320444333061052598972553917606723577829699952459068675683069520746104938657121012176312162977325637506796644556792702386848122100110146126948069154414779628855049765235963776969514915618458754159315816935223095503529048600099857358532189690035396101032927172746082003986610310991695653274035536182748898321440882890259456261371004281623487543989250865559722695925901408462888993142678087848291488182261371966434595781478688016682496095188886454140075985804697559476992018279113946172833067119858403724908596828803171795018988602160984398387565762909738614698994210220054222322955312694738969428445236535539457399215518521660211121713712866113852408486931127447479758845461199607175431404550666842201825167965257802790882612099488710329323136414313394812136351634858099625641217741901197240993347831685192959532961473057900937125213917811315665099070445983868551838835200546035787064300794019435308631659731138919369966816462742491804739781268180238960234344941192749592138075416213497646459375681766580902288781526308136216795596192409663836841985820719679606442041319986971590031876322492808378176746489739166901703600391685296454209902757508523011440925425134018646651798058264378421723433783404357648580955490278160285848066343423677627786582189888937085148804065651557116863595762276709775677269995775081871009070058908269838886571495663068858857672063897198285628244078403760179180084582470382136129287395283400468906382400115966023026285759627650769325517226484609033825862663625579157220646943128018435412933277689108053311274113590421312701824246112254549464824599511063821375599354241140977204372272256826671542439461631932540094651685559599317255790031359561891151637761468170920078824380904060841792859998318141063961192844405132217030107938395970935154708555333183397466586858152093010004077302719226218524161182020665073696172747341768862321681345256554410674289032143488463793265645719174464196171630189956954647720365319293869946522335156182954528750794135912023925787367130434611984280069557729433377761340237915990410562055264528703785115602478981396038363767975510023615504776770859859729514929551871443629780613270584324007800650639894034400402558612186034534994135191696988308053654416300203422075036419347534666472258421657416280959627450711130608810581833514752645966636933739627860741614702234287427324650634818155537472759914806129861732639129862171060559431015637742891079226653426598090120240212840980668628286432702900986287602300362196364488338388268159302965475275611230372094311952162190595704781226034003971344251696239571082303550785775874784810786280145675978708197950148227592674979388572463428993384330628097172329332680787603821765850833863939761866712380903261623560348863734874009215437694657779210520662661638639281061225069171702055823197137794559382508133804184810843620066176977081796591704601816769075199085624645057228125325921068902510461251810240680006288703578580684819776090530439897761028888921785797569439491277267838141952549341401096126478183326680288324516474695800700415761091463698726535553624200924906319680139794879565905894403684238895667877182406885564764022374469)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [212794558642941571084336640,265991427100947728428842497,251482546378114711788469762,268409573888082164520533507,268409573888073368427511300,262354761052225871796813321,34831632582670418066954,19797929663126354065530604550766092,30108635455098540703246,267204780931709796950392337,30108635455098540310035,552017923554836,552013628587541,552013628653078,4630252431102328343,552017923620376,552017921392153,285334240503034159461449242,4269929250501967387,4269929250499739165,4269929247280348703,516831403195936,4305958048057802274,4233759698275679779,4269929244057288229,295012584026615990945005094,4269658764196855337,4630221644776750634,4269863279804300844,4269685155697147438,4269845698623716911,4269863279802072625,4269911669321383474,4269788524017237555,4269924866682535476,4269788517574786613,4269775323435253302,286549955228785302861954617,286549955228758911361662524,3188794838594633279,2540322667446681152,2540322671741648450,2179001769039697793960267759173,2468265085219913287,3765255598414249546,3765220414042160716,2900529274312736335,3765255604856700498,2139341748600321390945778548310,2900384138240999001,24794892297952102760027,24795396701117885103709,24795396701105000201823,24795396632935279279714,223678138114639618760293989,214005550966207424289488488,223678138114762767283830379,223678138114762767284747886,281713661005989285024939633,280502669871779273676963442,251482546053851139497541235,251482546378114710714728052,280502669871783671723474549,2540322671742041718,3693261792425688695,3693261792426212984,3693261768534933114,30107626648766975491708,2540126954376937087,30107626648766975098497,280502669871783687829601922,280502669691635288582143619,280501489100014571170840196,268413411711666180753931909,297427631382417280946880134,297428516934219210062249607,297428516826132819005357704,481642737188489,3981663682461056651,3981663689977642637,3981663682459221647,3981663689977249425,3981663689975414419,3945494130235162261,3945494157615644311,3945494157615578777,481642735615642,4017692487531314844,4017692479478251166,4017692476793896608,268409573888082166668017313,268409573779986977370619554,302259497161586142177214115,285332469507516692287602340,227304030166014491901705893,281713661005971689616752296,281713661005989285024022187,4143764709392563884,4215875087505735341,4143764709393022638,3134881389465747120,288967807336567059718848177,4215751927169662642,3711403721937436340,309520136673969689182355125,309520136673916904034287286,302267762383909433500450487,3711348761386598072,2576369085911154361,4017551754606362298,3152834207538495164,3729294959841918653,3441082206209916606,146228061744377357960189449778980863680,2416686261009979831313793171138,1916593254474117787731016725012141701086916,267204780931709796948557511,228505427822304281140051660,228496573277049315358850769,194651372802356177241947862,228505427822291087000518363,19797870205722967851824703669190365,30506893262559937046592414670405343,538793986375392,3981454772028718818,3981632903649836772,4629973128036499175,4630239236962795240,3981454775249944297,3981454775251779308,538793985326829,262354761052225875019611890,32174922995128408391413,262354760872077488655482618,538792911585020,538783247908605,4414040056906137342,327677015375616,327677014458114,327661982072580,393665163968261,340888605835014,464033908145927,3981632903651671817,267204779508510738827099917,3981632892912418575,3981646117386993424,3981659301863243537,4630186459330002706,3981632903652065044,3981632896133644054,4017696910007615255,3981632896135479065,3981659311526526746,4630186444297617179,3909309213839212318,30506893262559937262784987995094816,3909335605341077283,3909388385120829222,3909388385120436009,3909388381897637676,233961733657485314798940380381366468398,3981659314748145455,4629964329795469106,4629973125888491317,4629973128035974966,3909335605339504440,3909335602118278970,3909388385118863165,4630177648204595006,3765255604858535745,3765464512067813187,3765460114021302085,3765460118317055815,3765460114019467081,26861684241140236861260,4197726519855431502,4197862859297275728,4630212847609855825,4197862857149398867,4197862859296882517,4197726517707554647,4197726519855038297,4197832090420264794,4197792495115190107,4197814485347745628,4197726519854120798,4630212839019921247,4269924875272470368,4305962474826907489,4197788097068679010,4197788104585789283,4305953663701499748,4450068853925101413,543207871758182,543207871954791,4450033669553012584,4630243625345498985,310712384565024142766686062,310712679712929322119511923,310712679785004508343484280,310712679784986916157439869,3909531332636327806,4630177654647832447,3909531339078778752,249909873458461736281574923807824297858,3333035391397412740,3333066177723907974,3405128181887942535,265991427100934532141825928,265991426992848141084934025,285334240503047353600982922,285334240394947768404557707,2900529273776127884,2900384137167257487,4017564951967121296,3441104198589955985,3296966987800657811,2468265085220175764,2468130931916423063,3333066177722990489,3909456565845639066,3693384924576104348,393660597944221,402469310054302,3333057393710481311,402469307432864,402469307629473,309520136673969680592420770,309519841453954130643533731,4089701713528897444,508035310174117,3765460118314434471,302267467199971058545213352,37783183744840985624489,3188911412866334634,2972668238117617579,2972668251002781613,3044796222643257262,3044796213784887216,2972595670350184370,2337513710559445538330243383220,4215751927169204149,288967807336567059718389686,3333066159469379512,3333035373143801785,252695900208876776013217724,252695900208876782455668671,3044734633616621505,3044734649992757186,3044734620731457476,3188920201173811142,3188920201174728648,3765464516362780618,3765464516363567052,3765464512065978318,3765446946993749967,3765464516360945617,4305953672291434450,4305962468384456659,4017666091199184853,4017666091201019863,4017630921591046104,4017666099254083546,4017666088514830300,4017666099252248542,4017630924275400671,4017630922664787936,3585298547746291681,3441152570390691811,3441152552137080805,3729418120178450407,4161763684406018025,35274102256442300448746,3441134978204647404,3441134978205564910,3441134959951036400,4233768524702367729,4305949251964780531,4305958061211140084,4305826106662469621,3729365358919303158,4305896475406647288,2436561007091750084027724611580,33945288105411482238974,309521021829355885647773695]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 101223828095815771375835223938808365144572390488209748271116033704638981187075262435763877255005030072918530340424578401085310323848441468817261781367619396196853079775008526326300883200026753822273404488114889449874763415570378547074347547308710869092898166384291363680893781794277165535027378056129294949722443829721880004943340543719238941874329158495133859628944813794170072333759532431976428558815055698546736533202705728276565467424989767704740048381330057618743901586335569909716024475890032921268819904942544161912580716281071460209317362990720337310513564675296961995922748124349618162313736168677560958164231504121857984538713001783501096400230919015587887586481874091079450904464554231036589645299452550775868796023206041852778566303262659283715638303901685527876602940425398805285589921515610826856288170880061926762596882574064743011251927616176815598881630695890233277700415478496736478114713853312519470011543258673123051958652704463222162080725237453757617299533360745051247911441411977066006126465038410278271003901155452227562345056213635484844721834598646107886436711859505325136850927012180623993294604164463827190275308656743893827916565587259145629609726050185605861123684906556252252096522035280864587876999172816552001932918069881996293519876422508596967090490628180044467143404418488478123336868421490416045555360144289971026720012870917974520643499250381492416700842340095443706463746572309034250165070239794195673045665590252047574795649491621097603559704675009543131213141055463728187143832040257733529184061614248604171641053488758620683455629248693768683562752603980291262366491577189537207949813483276586576308806271343589208155809033241941640730979691001374075129268858403063074228798555249712329963891000855455878305084645429527632138179557572143710936269426501005142351461674918742755381617484740125638067129862887646716715046321502738876688733658648508760211931842224545787918687141939756474013068371474065384349757707757103761879848595591615858058524969046470516233590270206397439675323899918641210272541672588828627579438087593737763785442471569474618831037768974465594217086190444725098071458785788508497495256533241817032830025646488879603952778178010588818307490695935164777742736442386797178529955976890689149958075676545379338006594048780947737818555801998457431938164188604611974274387458486825605120764031687120635646474504516381836920140890636511420417812231365622457085526016417650119356753962067728466724022041466282262989604358326568458489415672787703765548895887995526005106489866547346093063177344572699218029777655225997274368409354478619573882433549519159331201200634126557899861659165302525228897297230900625796904955719304216511507642871146184781136722510027519916178621749641343732693040373575386840374851730133791732737194206692850776378578133776515901530825558131777402010328880577676348639662231848838897365768078905730718178355680182779313537221843704811930282731435462437180645307485498681035801543553802826303486610701128679157363325479275866194183230649354893369250660234353815546961066599676766839342469578038691250722971416427598329509370734183094583935655983484914350900945285845683764924321139596279915207786508280599368673139912572437308772192241446245984776217755912014500143351874929963498926611336565898175881295174072002622198253884609695275809515954439030648574441583873434245316748610584781982753400809831051399129110331132020575512861642022902356187094837489511164246259425636649271680333367413050685443068387981907615734867965849702668931984167902616596757930192421807788576967397116963458193204374230149380723452897857072595189486015142396398192103351036520557701421313103189217197210531376379852363623550435346532273937774783750835596589201349091233265705338404226966298982974172286123506353772727695327856994156022690545059279462330276869000183101344670581164598661782164444938027335300614993131446097312190923912878585870704632141566)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [309521021829217316309975041,2139411874859382312565744091139,227302258882196275537264646,279293744088092273029693448,34388009956585591947274,20284826289905448847676945359847436,222468621639056402794037263,253896560878381844193493010,253896560878381844193558549,295012731402221048802197528,309521022027578026697703450,297429992673582371053256733,19960169120815644304629995424497697,223668986674087209810542627,2139339328387931393361793925160,24352170440183073259562,2792522048093437996,2139414284445511014554293714992,2416724939404651450613618491442,227305210361248067991781429,261149820359863701973778489,261156904197888751336833084,33945288105393228628030,2535596211121753634608466640961,89521257486978627782945050815474646603006338285635,295009779653006064391700550,9634608017436866636843349838511079209856024649,2188940354106518711008780501069,709458572217525611984680449975043992688471743020810319,164177588377520222639748260990042161234,6277724370165843471061116714369653680199899152738939453549,261146278386880552751480944,32470161141624292917362,295010370038774063212281973,261158969818808070590873718,170159033932141251440337205470414127225,28041321078955369513085,162183503628755323419111549355014144131,287757109908769475543449734,2535603468218824695829374124167,20771663611648611601989458031820937,295010368723722972020097164,170161468177813165923924059079623655568,288967954964510066754928785,15165900695090572202071140444275536405828616340,2367204931050850553443844571285,35273904049691459272854,295005056259511152869818519,295010370146974803480035481,3723985993964836054261940633755,1125555037457071106449221045326632173673062644692172978,269604626044585372315238579,2139382852079269301783479730359,126951740568793922108243468373501886651,2476109802223452991498623008958,309517774391616823043768513,2079954477524385385892320919748,421299389471635987807389858686266091526692980214675164282139066566,20771663609228546569633141534507208,34536322565486465269962,34536232504485276041420,297429992673586770173771983,34977260795473318559953,390028974789336061561261849490563551006762172309600441281945157842,34075983291013551070379012080156883,261147459050506075830665429,4522067079435600086,34684058707055683256538,309520136169463166354866395,4017487970315485405,265991427100947724402311390,2436527156282906741717714354403,2900529274312999141,2535567196014765604528758210793,4449939106989621482,265990098719082874792460527,309521021757291681923481840,2535603467923100116571523137779,2535603467923172352289665990901,35124870803259837333753,163513948826649093879038051512514003196,2436527155841175675877981110527,284125609867331494414270722,309521907543375366842171651,309517479982480116350468356,11419310151569971976482688010827401681598791943,23752211805450416477053120091589243943122266112264,4269801719767417097,1125515574058329688326262593106151469727911573586723083,35273453658931121897741,309516888839801699788669200,766326697141670804887085690588060937687608651774574867,646556636088971932679932606695682823868442570597482774,23854430621211252308024870489101953228109557998912206727930811267064152345,646588792738165876218186992039690159699936928000786716,2416657242362676021826424553757,281707020430324315832631584,2069015164136825738992925721650736446193953,261155133094205713235591460,19797969277208054009418049148829991,78926708726375707912177012906345878239090682773802,2416724952243531265129094725931,646567597886573246385894037506078852065923809516339528,77097958248334018903310555586730166102111486886217,340888605999434,297428516934113639766049099,10385831768338971542009828029907314,35274372424055123100020,285332469507463889959436735,3723878399419406515654096601577,46807490056940041001435871662605538189461162837256297653879283,2079954476638653215677201793524,10151956932135388810852774296193578437441442315921503470079]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 7343657311056416183990447791933246402350511629204483579114214048419347187376901831643449026977802426679469472650561875471096926846696261987877702246312263070694709497256211755028228309030676319685329396321988633319769680828201610314515554009132814070089131447393929001309633454489566009717639294271589904215524901896713973887227622516054194670068840932705334195040688595028135854603079609768792908920837397225651393541860241422554953544139331695480018563158773299147116007085038916030720982851466596445667635565988072957068851288204651571516616209315884156563504885971750741437671926484532128524986078415477644441087347425310181722454557762358542436230468269112044542324978977026626200969942345153989369646561434813175548488052533120347976806433779355143366988543955041629638930958819144697279726249687679390273448274434582034198055953210967507793652971979943159405787798790748884638957388877487566585879354910394378680066128314583841005114516699936464885024286649153700887106196772342878374262031001323215970608393421488762670257399215748453637614350988734278376200689852569145198635349683173964543054270582884061529933904825161187071121561527719514789489948321794948619510374972461955456443915453811758878382233344695025066723067663028764108326759238366865440893566788370278606087824738112552226123370701069782347822727460709788413705239558312522807951322240241943728434470271597410427753366806707919995451306231575583724664771998342009887717772765174314287453809837376985631104627679688723681740556927276916835181307118840488881582615130385615082722302820389819381738000437339618884769035561913708204109004631484934347251283249545530253378508735296528036373821304760434884685446849560362479620244005746229073747608961760466097855293488217269510570258828627347336538321803233647711323811208139287471132637648009470206466141873848449419325456327112995615930461960672063605140661637021581556627760005185066248271836633889021442790250495797616182205646950300485490723530960442998302804580632895082422033052314671644448420181161392383164398507297879955765141546667863987990141565557052092906096032560396133976101212533095849371864655632646039627202414301736355919954751509111988898329290837210524038697560566409472595996414704164799104289099960512322300842211413649692253890957437861361871441007056592258196070463204942636260947036210668867343931880270278292339565703667092726425241492763201633058886574790537670627949095945775650515115398390891053899425999034388846043768201142153113432692275231182609585351173714587151510474942377626941697066815170761435333531367418262779144279843693718404083709621703697760246718328427453900873426268897049409377952316734642829647372233351053439927787968757436425281362955575323935132465976250916295787536297479545186957306161362737117783958385761054391499065569900667886159658166484773894040273301415868235271617615235956615739874021998238796229822864156607432986842727154124168613541129331846730005109835623056573463117093691426655763837919773812852327956000848920703461550311540354768419975141472065487281361778991046714202769907717630933361227378874505370667747568019716311379371966185227352423602393908844297437185233365698980278018430881737868797)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [28558900509164714133691718383452672,2979411472317977743094457503358876531602385265450573754810493854695947,3367337155829680722555200913933,36454964027177931063824,696981374021505145368362236227499430134290,5296918240159771682471857977377329764954118129335346283027,613631927203181351738639994784250400001624926176297493,8600751939835201032889619040191001,309517479045548845933937179,3723878398829110705291095982620,309521022117588448206275101,20771663611646397596335467165925918,253228318989209752806616308317693297188,215211524946524076824805926,2179001770810855669714056528423,267203747914057069894877737,2265004514635143648297930482963120938238510,85080734153315734698247934338394604088,178940502614072778361291499,2476107382895786155508455391980,227304325025605710206943981,215211524946524076824609681,3763492480381300654491941323668,227304324917462142935253910,4305947072536494999,295000774993570393043649455,20771663611646398244932978344477616,2149291208982562845188321854386,374168171368516596812006372417509510843283242758849499,223676071773181737152857052,302267762383909416318518237,2416686253778423729694073832415,696978714916476474264982386881187235283936,15254204377536866687000707178316773,3179184777706098137872320185318,166173297442345738669527156241127556072,14389284860840032108275437166287372717449225637913088398256585423911162321594168525823]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 809986275747796147286890790177804913258020071883366994788952465916103984440807484523292897757562205943672636862348907337610987459522970969715282638351911542717423458970149171688620503102353209687507518269041178535045300226101753064841090727985321875196683832578962861913446571001568935220566917767930443295228308436567107905217690875728981749926338944454934521594665659699800756652373377506939845378349444828961985351325053247614588026285912382260180713999180829665488901142595543002324035353497121168613056170405045055821067210925966493740553613686285993512439883517858181039213157983308352689976032081901027570472442523690104573562242712176508003056533138476860025023856271070262077469613881575340242479579875943954496623061953662568407959448771721781275282343063977447648575146127173325230786051596879435455057014757027577134142352983777214620977063874435868651811659568779103305224235723550871717639595673869100111893216749099237658514496075637475097151901155279141918091229049539642666401611642742611497004207336025699897320441541867645303026087058373606962720185862976188889643402083740568153872377566551495991893916522962483658456937891874778447032653441782021487088555684662476223895950706145314167807090368021577181882019520077954402234955723319433783860271904301773000780310342837240949524423498190847192189610696822899812494906076158835218385492138098080122494096263460045041352960746164190285429362890183237954828877469964100354259812197905110005501962452920587221076012556218630147721365369524417344189713832943838772889356159182623578130218254510190825157292225569538136122843593613040814731934810477744755796378212622605205488637700037300726761374785626422633340806047631245795330856331455650306535687014359034556615320213241189391629054294903701363186769098213366074491816881815926648034739956491988211295042983735212504310006385717709562298512021353360542700236226595080892579418965345312530987245905484901446564323714444538371805446150927893661998832026000638107067092685727515739816212194108906452156034702483714088318059357304310949481168332024431385214398451348513565238667969890068187496373563337694558070044545855075675449231451650142426994340713102255433313805970355542472260961363672833915464056135981909060564332204999036991217938671760321412660169305310358643802894832393767036013118080742000757898384255464059863309448772028874302961499184134768258916303397031835729787959746469456487159080861360004562448334239139776597913487776449561075741315118514982328783162644156749666017425656025665132863048314034222728225067558384564362252993263017652034426057355323183767742327735675667203634070038795547579895926649167789051650107092336122325334372385753017913356288913343429965686338557751377989766133319278495828848966931390427964888297356579851916675830875062163602916333988873053942514378563508289850508440566870371061139803408346478490954380128005359569441949580772601130389478)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2307770510242852293463073571869,93547078084425386124579238983620977641053162783775,20771663611648758941677901268861993,3525789856442185996880531571780,114633655365,2436519902286258062873483035719,297427631382437072156181577,1214212565989171578701367990889923564487770,23752211805449751863055242141057811364511756993656,85080409446566175342656931329540637817,143571390723706983691033610798794294396,303463109778391991545775257,20365975771641299059039754670261437,2535598632218290407782499501252,3179184777706134175465432171752,309521906696472113339319718,309521907741557922520352167,302263924560206647998694825,371175016015262904976906955211897570462619473392584112,2416724941175538743136236750263,32142022397895087176896749010561665514655930431809244436514238,1465880602580131108274844878273,85080734133473633745173506402570388932,16771336503528364846031643914741271408909501897,17526081818172608158343801437373900,2967201726937838243078971760561700597470486665574949995989,287373608346178027560588219565154543919143064909006294,5296666784782467396323894789347068227313952259690377659886,30936990504192652350727330422371712390812441195805877196965371,12982049563357375938761503558878719]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2180550290373569575474402759780870470583098163406074444016797901235980413072370725632413973504622487069370097731755194162025338001752958469958912942713113747247218666493388365478075204703834794112635728223461494552788857255401997917063288974601524953289348445034827569869130739303119177394760661253263274137046263449023106970544108967359933509456078803166991527050325089944402989524764194747020557446307919712821959334214874562212677756798604692853479198092904939113783917372863953203625195972553033301544848039574315622727632392918911951417456024534825756574926251800522191345313414933045367857808139051883736859718196826017724257763685842004334777202059004761325270545884021530898877661517598988097851484794341205059029613589533473449411363138456839628627749826947366593106421353769736213857018399882564315312852311131780138064043723714341677448794492217151091216208896123320898037088680092491572380018394121875073869381815162246507537062141901195393210019655457584172767793439196638673408980658071512426335045435169473989238695570298649709812300533798049734511056453242361835607855378987904052924304510052101906075297457312102506337587856143839636506970196883798878100801627424787248373654093452905917219062255528155693592702325248393005377771499434766897731356677295219982174680684105884791339478298178375625619499203180424687694340338489827751967044904578905679639998834713598596756641550966754876403981886454406683639101112182859094270637495423579039430837121158959460451981748730500463194318688645968980882907031096689349376424609735348143175486337727979886390730989922998570387781942137404436072259324836411040623481567550199903825689853999581720793191533417571347398895572552492776796024069739068995230695004601847619164508396579479974961197615893198921299433196600282699349767049105626407179065172914225465447170240742797622349936033071453753728320998682616170540701618835797747953075673622377531572594098673787276042682694351191063040287878075698584698282505838658621282285464932705033093677066362973354997057917355397861168505327831673692905847059198941307791620125865791057431420013512033964051396787687994465840077646372886461769086118074539675696761356500010141925771929712849370845608150573700087034404083319711357053933901109315699805747953689872585318882111043897804051647635515299543922589612151214638684104823186725634292385124799723193756423344959723224311880281174536563236982297663066270418817697060918292145738756394698506331049478565558646554570556727958121354474300248177232762778786040101124516569571102065176673529912942282548221327955972391213214310465197752625938834143454702595547621279767842211335292293374999498567700043150000614357810363935705730176014644879157831452651602700812856046382019178254098323025525585264706188006689174942963833168598239806447177960919844180890549531047354259545416993973687266168011690560645346132887813196600511697976849370912209854200871689)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [377181423841181776978873595835271073927130899921913385,295009779274655323624326698,261155132914114527249057324,297427630913871382464185902,2069039090078490595482028491952406785705522,386162717848425277666434700847235289240792871668696651,3644782009966909983647474402892,27155877354625513440851,233955243335930953367348563517127804504,23752211805447093244784573932065054956092238743163,25714073974626928494960713751906086609980822890963954630542979,33913100087572523981766689873872517,85080733846266708632088552369308714638,1881862310573683169057360004752,80427056746302973590760540080161867416,27747218061667197404825,30506011840789780536712614140757659,309521317247553995839915677,1393963412008169172878099115097922611332769,3644784427818549221701916837538,27586226269962689858565979925825190,236621487644028318372981568469512668842,51428000841637745109336560097624038178534266175853194627139253,51428148128849754674569676613999099854439687480885135651784374,20771663597138697861373962836723388,34536322565486463108798,3773510849090826670666253616833,411048357058066169668945603,2416739460829466498525267510985,3050424500902124420003460171466,2535598632220308038011507197643,4215745322583246540,265987294922151439010514638,691536856232048346562072438830243671099088,30830520495764186554722439661012690,268409573888082134455535315,36454765969963087644373,2476148492572930182280358282967,2535567196015630330859840882392,4129915477421837873158001608411,284130922385447976535475934,208698694233674632574857093867522311904,1257898213499503969488221259490,2535569614457565370476894111459,277816521605200270749173371189756315364,3367337155829680722554127009509,2535598632220019807639113582310,2535598623364970281461831845607,295012731672595384574822120,1034580697397532608596266224913880321640172,2416681425307079708164027467501,37782931523471180515055,19960169128078940508553665413695216,37783219707650662975222,696981374021416008849682349984063517509368,1822441188097977417226865100537,10883939757823756989874002167444514915681748735,154208865959525474752351912087390701313,19797771170528532677318195191367427,19797771156016109621097509833819909,17526081856871222749514195301320456,696981374021416008845697781199944704378636,11151712112845340789462122867077162191831746319,19797771156017880778713777266509584,85080409327713050205361769213288433425,261155132445660990427252500,261158970233154638063093526,138854074704104950524659403341556377037163889870619,2535567196014909728527961311008,20771366353693719840076122569885484,5174360963117194696409209141979780315047675695,83085918346450797260202215567088699187,2139382853850444818098602657590,84416119897896688413538558281400731450,2535598632220019807642335725371,2139382852079053137811956057919,3763491271455481050865130686272,3763488851832612105955277457218,691536854203569667850731926251025759356745,34977260815278487684939,3549230175824267084,5174322840856977451371709639765039052998985551,288967807336604443114194768,85080409585220295445897991634620663636,34536232504480978454358,3733749273570877078898041571159,4103816282623949518489261861678327824063547225,20771366446794585816978292242794337,691534195747578101651962115841720429692781,85080409535697858466352200908467619695,15254035992299359008612283017774960,19481311094466365245297,287123064924724095604334960205500663668,2476162995254988474420257277815,2416739460829880829690985596792,1198462580962195445604309550970,2416720115655601801582084769659,36454045292853947484028,2416720112407803767952223389568,19797969265108021131307258585827204,20771534832029731627527569276618630,170161468306633891232992272972762728327,309521021829408666232440712,170158709324407545182366215014141839243,2416697142818636353835506485132,20771534851374907582130056791607183,143572607945603528713495913032230291347,696978715322243508581787191930305257686934,33588581498849345023593159978272664,309521022099644417903314842,17525824338742845138919611322615708,309521022099644417903708062,170160981271278016495393566037111687076,303476393019532904718550949,2060182498991701489093278451622,262354613243949748633323431,3496039392091609289092491397034,33503214829785167579051,20771663611645807696890254180501420,3367319021942404517527900800941,302264220284781501362620334,34536322565478410045359,4129879201086446822859093985200,11419342833299028947884925535744638070156740531,9679204061322215352506456779446945222878873540,10061184478593178805268100880680908,268409573888073338362644429,11419266594097128597948480922514613144755587024,5709649618637826517262840260381927740719908824,2416721324433108794108999124959,454574999820965605759797217,1181540805411843289944316802091537627269099,8544909734586080718570104906040638971702970882235774648886703765774968916910413669964519601489919]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1708006584191434447586049127524132843432313290146111800496220967276349079561906711362294320191083246145867739164073447029396239272102064799727836553906587421647323133572884260852189079690837154250433855430681908151876073686866216199653468482637644662076883479004071279585034732041257812641616350971968990237926788492531005163170331968556056486715023064510209434210759629841222229488454015150390930769321134552202664992619561794765553079761645052441153483580937271382835795122552841582400384517968709668732007667202969783889146768034373645188242617440900107548768981259060711682621516763410549412874309437896016133081325465505957127110804414717796681129690424748458137236227124392661583652933262307591784509515551422634978910874637108463909475377427904455209623993871089491998762942612011380179410237624187813924244329182924714562321898596806077942758121403464535869786062960787628921574984417930513344091168560574487817056988370972740711070581146227180908271741950998185569895293805114959343429738061839912909196919628499930575078666049810098898272929209107706266955282183951176798703606111315553868200578462211097995390955583711898687670011018025851430053519743283774137142378356690278348681283553066541214924049153990784399177141497004300592597025289908489382429467598401135068079535310671796159084360802546206118070086279784831991121725281715745848466190809409232718084571642996921921617530446571426279784335293220113213064782764820059367041770535668645767916910432134753593858068674444854079424265855605432693542541270822928662799725756076942142644508964775914736464420846511414736488292646405158586604352793324871461796181540520589301235175063209385911200033052673451000029834087588834588725597820796683846961242732632258350034006009563536395831290865076312236158847171317081595672434280789277803285907911760234589731503680125541210391411236275457664538640666301859722510300813809605315530293431425451413197981082979804083945619638459359423962188385314134332068186677655150872884794713945558174843579873356220196046035646441517996239672025690670487165824796398150995436029973833228774519702477910860124533962169091331256943712457987282920107412412023143640809350859782071119358254904052606403403803511588439962008154604160533861030030718697206711699583274728616903426079004770337374701895245830542137437249849851254367585653096961535720094576302631192034172968122999880585722383690427577439748680978000412897315125279705855290676312527716549598133437628004143862471683744556708318834117193237141564823690379765855693123874842242987589153172088077951025162009862552179020890564401695582455829222083514661575123571514535523123048400592950490723295602335001434244564406796062513804619263054777404877125684150899287894264291172919855024217746881519268868083502158027568854949535855648532955382806419753548753314540053036208115383292793747603921898112953311203759236891977996364018476114326168506047123516659368841469065313689042161597661220890293290398558153605959008965955737359609850846612020899180793277543500412784182336760673648718414602459432126598045641901565717964773427323441735328014691015494199729297639800399801209104357878023771957200260463388694654075098632553688672083090938159282095128778288563560329510193421124403585497406770553686616470250384584630231512840075247810356508687920)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [213351479155282400882130539420792571952,1128513115254093617036184036216113145672915427898968117,309521022117447692461951036,46772379136650417340661682266801398224351362697289,14442541518403454862587088683878476,14442541518403454862587088683878478,280501931785632422989285557,93547256446837478030520227552928802510721870940351,231611347037732192078156580352659053910834605191351070325023600425323190864143,2052709523987686738443253466806365882829077,680645159194544257772083873558729446967666,170160981429739171913475427244425791861,696978713618273499355357021874203723975057,43591161661231515122079868255958046809741383866848676877322655,680623226932811883109472027836726093695396,85080896432359708217188662077546973608,2367151726802740031521340148167,2925338529985344053764360053295408188792977165762083879871128080370142,83085918257310651065329669654350285285,1608229102891212856292576252081739041394701957646932380671433697002659248414804479]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 53504365410834402924082584724995191805351201743150446262339738255879436442770740845964482378424662094342436529908291419416598435533753667098461756474271651771672469216785523590907381119106761170949869479986877213555602617503941018211569982555420192615982145613574462520398858956043141181693360119206720588623150752351298810778286211972696446413026718532582256901755703808203497954647887066585227865155502643237479414541015895341067334684035309779011620752328849238451957698509837268310788150110341872361316906493214609464203972903050405395868751524513503444144785807929409261763618368897142543125512190962152759547665195838013395523734286784659289032210552757747120360805193974616380892888684852460318666416219988213491350918177946683312146701647773811725489578006406270287159958999853705066926301439949257368828093003108307644732083803307307426133827831429751650751734355784487198395098554299516765507134017714116119608511729017095785669784442872533032728333849059663783380981031033097695958602101835859053518140778061453953625149021617473121334341130857773864506657533704866680408250542887435674999533407960147147535379702589921944276302343831738979802608907648729842276290246911315413404283249641947906097801920044709018121214948609237675367136418405274176391501097087077300852584943735206162761763535606386368780545752918821229579566636909315457059207737450484421313902706882724387817644294757411373089841124795700314747509196889148232152659088629207724414086139555926058049511953655279207297181608274558754300189233432255734879140983030577244588774398417951670728485597911560963883420711322401338545864410399944678372049924808333196050877448224846283401691731558689099480976592424515648858624794808589673649379931721952505569745182400906186247144868297853329609091688906095219342914317629230753999652603004341061031563746062221910261509291468795202776874140880374704813842335723949647115274964444827393628740826128974532214452216533939046776960296738924960658733060882762905665677870182058664164358122840395637578804760269946172038412717448689623379874114680650055958674426480845228192531781975130249920404043503571141953221551127258426231050288827180855216587149029041432069240160749294950332490707934183947473494223456156872781099805504574785906808174709715780380228573371128019230561575538294195161716925134099602044303008603563686746565432002953483838590908730209707454712661473381860011904222605282995220984988657447533685187709376485064172103508617724905837546571545845693612678122237533739141172235765928742560559445297502570746240991726131379466357118809686797283932850059433981241209891345236940655767679870149823125055618178586622526206734263226038007050587390874758004551609038710669385582652878591046543130265333221181688446975056460784116052040474130410538101892166687923573958013252466446310284075904795106373517251106684984117555699521)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [37783219778019406105135,2198733852134998954810327845428,1293136659683678087144961562232299833111827869521168985,5983239774426843619267855323379569271429461493620719667807,28640030089544830149101026846624354,233961733647573330970902385238375156335,28041825482103433349746,15745017646351803594085894222851533967240874617,2535603468218554270909085993668,2535603468216824822681478056645,79292039664907733288313862540685601376182024850200,5321123857173903290584922237714091232666043782095232715598,1328605927468720335677978275793673024097103,3763491271455481086040912350035,31878207810898504993621,24307390199649279463905158037338386925977461548088709771316113,83083808856977126371533403804857158546,25110859221778774601676139083508968227238563044980106188966858,265995560090341356329389004,261146278008532001342770127,2535562346734827658153605876696,309521021829217316310240217,2535562346144171509243148291037,210644672416775339663395860699178311426719690281902949199946075119,170158708690548393374468855187337169912,28272707712268600838497662415627061174993607573430045266859293067696557055]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 10573495388231482067807647476705778855932417444294660520726014388739322315026036811502930515289985516850486746560663653707577173223761944515328093378024102976964325517491652513537139226771307090415616326915801894300858710478806702017076502060361336507111653753706613239992311818234109657643649725244685404309258742818998357534261934081946123017209257039983662077933057564621733128191064501151475864411212643488071370915755268796505209113235965392325730209419608270645458785063484932628805764337534032097037512683397017925467233524548421582078255475949808957112890300351752337820139731795083011827751740513909114312559414852043738604729280468299554401856003828825847159207328991953417846590427646572770532944804079784184542717932110559400018245076864644961286264760018430396259121828966950417917580393485175161762866547167623515925282395920087973873857394848981265691240999171339837557735570118811916250698407086470957304587346634304355556579950691460275859459503832583184878948196869402230381773856244218473795534332032462025853940459736809870672521293555300662091501161992531973215857535351368802563170248461034223406576425307868754655337253516616637708878378200044279144590670321071165378181943494913452289898438745912864005714913531959561094769769673350655793575798556231411875060289531598386380369645562348782194871362031488263315860809536519331252300546722477820687562910380380856137060290990973151970488023793960317555942540826493276096700924058363136087835070129318361630211133622175456879789877086587325162966946533285648405222374235889320004684304169578115971335743837324481266647050670758027649842431295577955916989503362628234345850366108745447619984625607676943106655069749875674112761249616607036943683047770019956930048964966400370087452477166225571300839428432468700633927592820473923345834963373043451708003394747796456352902403962786821249114881279856051741400168979666675695018881385203409461043738364003322034926581987286637268349049714521527185951697969150723968486068093890395457349464581167736928786811633223940935995995249528690361266531382657437263398346552127578956391628408372393123537151181050635311173308008753373696838556817230915465227772030750905129066559007848366638652262201907024623087977284078287469411512446318709958550615710390114341713065623086254119701516569867128336861283306400826476330381333201569934809753295236365442255637288088785525718020688247460176122266526673820792812810874306603577967601948907455822814238974749801365525465124282577451221081140467010134234928195132197531361350091266857190150710791494142428787872036825323752707771621357500611848373710475921612628406474686135825809858548361410463827337226237610746365546615370159478003393911551246748925213189272351306038666919087474177271754867869916486405126668040195087333128858637960451206593490279742567085889319797359915824201540)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2297877862733449157974850948167,2139339323665582940298316532862,261146278368855160199466178,17525230079161642781551471453064439,318459168138197286850740068898898056476360348463693371651817181945503993679132,299339287537174364741359448217747141781549873765961024,838177044918550883725201525376507799092232600408444320,5321210680969768661717731380112367398571825314074123357625,199128550922593285853724389364415369635744322526958564345758764529,680645160005840637081266676287012135030261,2535569614163210270363828637174,93546720629981966760006938843843161086967552101881,85080409565402373894641550811883785723,20771663569330304705031529480998399]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 316582132093307829828760659954392259550180421175378631209701173277046061891990686335830536111473676068558678007430775424088572848872765393865782336661773425325243601475240637417161004494608014230052293960372659195228977495062625964053597681603570054536807962720122150624230232974473516985313309199664750299858905542940383125400617854861313283437271183267147845745680465425572703556111351656138061308657459390661709757026787332673300516929636022486615697529231266523537741934076515991199262557569447314878948524879187751070390852564925835933852002620756510066431655796499260050467875941210112673999166611874353390762792425416209735811428412895491806387944581772726210735845927175685893131924982967677152664476928613089444177253831821462400071616040406613718395575874439621929856987553309095913308009449062231345608632924832921742491483095860473580511837885655147709206162349904090882937348816107451475600340608036604421631314927218662899510416092875524603258334687828270899317807115573458276050193309170804316654141977799170867805516553192011421977494832504483536229498813870625432486412986617247997641100954875461029573541876606468673555977567407693497452538644536051023069114622429572414301933484472118456686506055368707374286450696987004458299028767851796858109402158663778895091623309561396030963663414259619784830286566502240529333680040562850898304700688231045250343877887920968865970401657246841001755749815818511779025072824303019413662948109524016984724354781274033070644444302115282946055707537681874667573516013673410836505932679484456248586805983703818097183330885868395222854413052115441740648730188267230776496617890261273340411171765939333301349086506353898467414953995886215424105167207634439219139646394107546853626789590975984761577016410282048524356443929430963826117281278898408618539672285005996078661571417890863676623349332591086626138097937924554097857521964308768385642014766539993851912997823539566152666347431098514902841353700178665348421965219641897803864843153733715764395206083331245655491737120949835555617559796469612734312867240516186063572998496399387869648337316580642195943443609979536122951664733840936327150048647902465306085346611302733321226595174128806638764942242515427009744409957763036270754964440650504765495604337354590556719246996954979643500129123941105980354881898865759479512486399039262035201344706660066873455951189143167962841723672800646022749938195810258157651517536126178160026724977553663188201538077326118406081583067309189683586296096124781316003305193400945977592848860540497267447287370185636672856256793777800820870031583241211438268967268953904358838483937598452314693429298199984743044611731944125128133679158419994887843239342588808748942360348079377381814056925986057848882979489314867806806408974979027139541765533107349782037492804896021429882766463235914816625840)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [35049202243182610560976807781355177,362195549955501837447463525503209041890912220574273262,2104890337443917494606290515342996407086553420348875041650181822168901627343687414,3089798377051756098058463041597091449526662598796515888920,84416119937478124540912013225721745179,27586226269960476249261733025828757,2746519375897796993786193307515422192396065035427389001687,5321111884552490275828216313127941620875546760695840657385,19285316399692926171373545988646994768875124509923835654852601,25512912399127475261534371887360332612525274199503759374438399]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 214498179614116725237618294029052933368492738396075847296159296639131773327950156533370356529779674206369041755329187414567787510634127469005953591320610460185943240546349109555534147827151158025616325412598588570772199064551597184907551253978960332218340150399465957655286767053550188786946287772977880449002906777309878819566398937202662258098700423832840602455253861299531372863656135876082863798154760095348137360130560162940366922477500493335327297317185032111425672846081270531873918944268450260198909972615506516705610723203785185284552044647391424079064706244291321900014354146033165859326679856261720813610651504524519893024762621173815234935468214608215201756475642591973501392230384880416652022789912593890049090783167689504310115423794844062453916896335759276175951444278995681244504803331562337655933874394042884577119962849887553074799274722114700568935010375557706662283481260241091903407735607594632142502081079252945893959271483428656222064924040336347703833482581267668558198323811011613679894303144275687260984514415362638331898552758677359224357505568580541310441045051778026753840947890881531067675060045495785737007616810155136922537080640984222394889434685630432166352042824802627456697681453451502593515905093104624590226171919829855198526835915813336114678752829614393852404468699525170613969744495192975904828414006285504922907032166835556726466941817824637938776139849988469088469101424257298371552340706878860918120380439594626212833632144373600559534851012528079052448910199676777843164737127262140757718573809459075206892205024522441542294307813330098150999668442575145113271033863063446554537279318164857439839391806463532931859976270566755973449866825958669662221030005441171861809296268666355532284898604698770205778716963702527170820769287744995286213817309556983006557720855311485828331542718785775422664418870074963528371912833899898336917005870047041650822963253609382045124722669218753480606499384601516626712327173222121049345196350124141130501941099119433724798066147096832404079622779890963182330573876625698618135409790509328795275588745612108463604506951343946250745849071908751782923789872387135670562760742390287453427778129054972292705270050413856152851400749372245408404336797956809142674804755883574586606883160500980576566102724058085551869149877953732091749124676208359220392563522990217696771856520043489719003564538604690031231613759187885336184757435863376512569169453425886890650551035048185784171840672326131035270395245848303279845941706410266543626907262426164055551421555807234659160247485387358627202957743914816357819755181859686783463125723148792299351381763559196628309700165801874573243848143862612000261121696591278160616516644285724324791404635116457238907455040519990567445140598744140090709434771264960049714745817860489)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [236630168396481928782963299904695980062,287366666124159608035434862068135351284528474373902402,170161468306616960515737064056525115461,11419342834629717435670828586998769538481213540,9317947056635972775412903313185532657234321796496267563184,2899439917657521542609023448680312236075798828,521216030265646,4305953665045811503,47139003344156788591232622444944721356012267131184,2972677039846904113,31879288692395890233651,37783165745836175872308,5395012901551898231219002581296559591476084611761696035125,28927161102461859156278,27156814112127991042359,32469494366986883977528,31879504871771583697209,31878297830102413660476,34241048387993196056893,5394794401211110711909119457599329176299513971222790951230,14758908595999746707780,36012007788691680153925,34682941583427567243590,37783183533699854127431,37782895303323702415688,37783165730425295491401,3723869933544035845960016646474,3763492480381030438514298638667,3723874771755891354516119671116,454574852319145377717309773,265981981647278481251651923,302267466641313578116731220,297431761831604795537117525,411049685295701477432807766,265991426614281858456244567,261150114426746624975327576,253904972629681872006566233,253896560373899528607060314,3763488851832612105956619637083,261149819783396355015102812,3763491271455481086042254528861,309521315283707463119884638,222464193916022786269401439,3723985993964926137249604325728,3723985993964836027870440345953,2416732202847041974098887889250,3723985993964836091648558125411,2535603467923406563660082729316,19960030464274294592935707227738469,2297844012811094458693144170854,3723878398533908750318340198759,3723985993964836065257055867240,1267801729533547841065360970089,3525783811222792113375952392554,3367459261470054914375728943467,2139310312397661472357356458348,4278467070700948196155867681133,3367459261469784698387616649582,24340010744288619535369772162503023,28884102429907475285752259675836785,28559781940611000341638938524406130,23123214749892437849155330336510323,28558890586300848794992708804432244,30911660032861337989466492813594997,28884458940920835214720812751180150,83085918346450797260202226562204979575,26043852017422370636793523790074232,85080734133473633892225028234083619193,2047223800130499284337253994523660445864314,80427462463834197409725178481660711291,85080734133484514815455886989712052604,80427462394501091991190860925938225533,249922448552422044208484159472370602366,126291588978356365786490441421923307903,2047282288028295518681825068084712668156288,212295400209466024336826053002108006770298178004891852885719404929,11419310151569972006240404144317350303599645058,32025709624505047568771,5575540235169884891209245309977396151989981574,377172654385342887590751910895560410776045734207050119,730398602525105802586836620579996211694269738391065004,9317947074175687476032769822726045221186948970849258328494,114094035375,111947927984,57998473091917868847538,3891376191272145331,32468593693245193638325,32765308862096431927735,37780733498543997505977,193450859274640665521836477,303472260372298475667935679,285339111073832814094209473,261155133040171328833475011,222464193483615634893590981,286547592640418585009410503,3763566225299019050816625332683,44396690611808064107933989728552576850598483366662877447868877,2535582907033158461037272191439,1267796893830773849479407358417,1198462580962231474401328517587,186766919199930102154062224684907024852,85080734143388031144683692537586274774,615302306143272242577532168291425498747351,625321463201215416383265905981741268030701656706474456520390496729,249919852403992775761147759165726052826,9817855000187427831535869195473372,10385792160306032874743317551567326,84416120086088964188185434313077477856,5122692664909508210271578138128496099000965895083817093767753470726625,588077058090127572922502815432438207631843,1203382021391119100291639982768276772770281,2535598632218290407786259173866,3089846267537408157085286739941689896688650684394084127216,3089885178557000455044580994846676135007766003942108320246,2608795798127035745041872820938470915200589594656037718028541954044073310245671423]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3069549834030382550033756176331195620959964935060621984386522611187337482501851065448257490319460676332345187667609436691497853362702206016399287018183655123897463352285068586551173173315071099465678155269516410030117705046273341694844175623397656824684672901025114475302947402188204109500540939088174419383067853794697583578087319319055756077142047520011440837029198287446669961620220722138793367337476947064546454484919031308060456460364465024507032988430208493834663151338847889008221460640407757566995318528311970505177807721285006755220799011953515989423720632768418362233147304655253247100630438835141869954538534979394834334663431379846466415571027013477781391003028130801080664280275537149919706154533465900741549735500651950379671390618347458703497805418683705893329041697622585122285764396084895123149292247401946962163244788229653278630652527132992627358149461540350365758961136561270699363344884033024811555906629985182986602598530837140909242072228336130574024403348412568644282304753019319498262615745488877103464659089449554959666280407760026742185307749298236646460127932673446536667970003900233907226640844034703875242830992491579722068497674577606889350082063915151051548106704095420813976671733654043700798940504481571939325018741010178328553456387371678634279598378604147940842513168854777282682889542346076620838770083167080832806344395026275852074800925998562097749961394721145637147506286244784314852567784011929749862928809148981628069338702316692477168343760937682031076694859585352362921317370802988561515115023792122031268079239466317387963168715208319067753232446726879564030171252151718437046986138268784297625697370433956307046455007144228165860973154986755795352327990314617083097508684097983181746674818094163546852482606677289023651078594641752973378436803227020752730668964328025269904068376858054306959679405409224168662243050383989960253192495644720492030781128204951931262106213468326740945448982976141811159388556985528522015619816572083189254724515337903652413246848696794322442218289300809266410293372479458129949068066709959844710024061785359608103639652719418602676754161275383354429701459641842065683236234513726156849717518943552144431518153976235847886231361257850224395637661481242112554649421242928564540375512606258194893903663722316439803721655078879936327521234395706276856144074376313929798527737731055088561469429408770817481360642774334753300299840428109852552944960501797858435731863973418672447840462371937307803228127508515017389628057510924354784394255785911551992055350246430282316585605921145742106461651657327503823936207050466402189630233409495299509014548555941659242782413951852957804757611425984251930482360382927653132078977257277631506816172704192258810170097589980627038228230367912637597892818515981572439236909363504646965869139749829728449810425600537632314740983546999658435364237130926072106739507616347318063507768178375710425294435041704504167357508461082518718984288317879200952894816434047469072279782838832297237465270850642605397323418407690206763883758514680015743690803090707605881346762493549375350289712798391278269851091021540739509334126261591467008617564967977963684788898698047417730234745476640475382665710871792869300370032103175240187854685)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [295005056259649692946289308,27666464563740175296339029747847837,128623027654649400329207783175858785424408533029540,2060145022143088970226807100126,2436544082131896858645331497696,10973219020360998240373470658198802275475706594,22717170333582096533880294559306470,28558900509164714133658722028540701,2416681417779997295628741399365,23752211805447093244794477452379356014888964477793,295010369642650810051089253,265991426019929860462760807,162183341349698050092445177477407363946,295005647204031172940551021,223678138060719571755389814,1344958095141238919487567035523473047606137,421273474358667546859608695117046850232862741511195076374334690277,209003386071877184153489060140427487284429497952377706362840699883,209003386071877184153489060140427487284414990547376411234881917932,85080409278156758284847944674677740527,282920816586862700989273072,10883972486082852686502793218097122847910482940,162183341567648043034320309976511566847]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 150757707330694308275412770433217466833413016509063410605655662801359436113214930942175980833517330159283347232911295525761488542816790517159471954003010103388285061874119290180395159868344329025502522185845489045583333157195944176596036093615718654243981399789262900625492098512636418188846640446429942919195712709445219324083542339535999780961579702555558274867320187846158231951404994412642176030551094365205862636158588121552148083845360435587617104236649480524841037313142784644512698733981616738571215445611051244565301154493041811775368382216501482062433084565561278168655092703745608872278335001498163025982379347085740571976245961816789596136528110612389161804579727987851182005089992280616926661250079208182675945713106134043755911659102233053619659099946623046564007190768855683630651029609574098073051196513608928037963014789388285754099011466014130910386771346534567276922840794234757015772885740310618460349648622694416630566764837100336320993228256546422807347459836185213035175921705447677146322541250393238525543803998448961657991494579826165083766837642378181208031222612456237140202012279117142029548994680520431071101209540525401141424473162056471236940445936610172503000844985945284802068092804125097057367575267436582359088492570987711856310696188146899051356856319167127708661756066476025043247978933550349964744876826588255377104620510830956109677677012956492762178635694167446659920857917474167355260126632480351941116915488709067510588627403650079451867192554663672341580505571237090126717317219366820672820644733644215313871806858181468952201358884082695892624862676374972495092133069071458932223137730007836302747982971687126086415212714366610518464150714097671967171071478658562342658234738293970879505480270863303834469846270746461210132507677255132122101349331369463059485267229662925003599048178151950205341692320035086029387588413709015669542816771508566663171691160068358347072658241235324093136033792717587554822697550508930327161940320342641026182221572927466730101558374924663407834039609906459095875612996231187318515785514220387975375434580948657247808097305965912771797455655332837306513936862969400445249467888387223512649982670164261281111720845173954716906667124473256552132237527023094425770793977307132596392837290429838167244041020005458712912880476831881727158424799589555458037103454300350641548974490231845970795217370541809632443223055799990182306939311445103080393177168083813177039335624041342629676515199977118711767252464726409095667016499344191731847237376409868838400453051576078450066856411303974595184704317194034788075404775576371496079403804698035408069041513050302203510092266730161661157323520616824160620970096432319166286459251472881400254613026167395868085113994554457869798709863740405794619579812186320912632777719675579383684168674442263547699511348259107720079009249115623842159223976763253)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2139407028233919880201621886007,294999743326995349807453241,2476167837747515523350016709719,14026033732976743043183667269855232912771848682544129720792849841991865532,1238086333625235969100424729918,84416120086069619604328332739973502273,33832327020620519832999479015527748,51428000650054245262719617271839553567646142347218951908775338,2416744296533159259623604245950,335264093998237054384286564163601705925245260009985532,1393958758574250123861843334967389369030143]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 37824253651370208555608348239171236467243360045009621007984263082017223245957001545637096448850638974783304561094259737644754730741824484476649639332023653705376999934374619892140748892267008269109974704061601442774439587241800997301793923378092608073780962178828908963140478180690622815066283158138376502739472522612986515916888812409593874892827615865360682057841518815557060908854574349115490253412555216202146088426037194601588559990734413324934571612092099736931088180670803801214350870767097754644074501015128358622565753945065548832066048998133322831419889510581968495819157731861096389133084903276265957196459871198116265391449179013874218714344717366642121106759227297203957002272038088910424172222560619332526230399408227258090719381595546749735922068726524620027887421362966933090388025798043308985876259452425930471730437082769372582544817060056874870124900278867690799919809219907136059029219972142200866436053183685157271877867956944503894858617173270576871742611874946035002476994919926854631506457986740851944383597311902399442231413332815064876354745304483644264147859441949530772282461642653644991379860568145214980865405431390679093064650011553352417302897173605999418605437551949768231095844246236668362031373182092956159832099166306899706096546704103111620749850336608446270954594264872175332038388618412020077583800771932562650641497734140543649559236902024883783702522126351938563503287895071066061154307114352391139092880567830417295211279988505544910409126591668595239987809567991441726722525928672072333835427607566504127600500042517170355776411337810274433367894474218646808381209844024666143411413877611556251378567902513712790337692393176192708384061634952079554299128932522266856559524869706971110353771996535879448928309914990262951717481358662803024113427389550822960173167909849916585150912784111943381399545180950269583575978879834523815997852972754285165522664634965124279552969662482961544267483648187389834462344432776685040778227421467792192316585341816619713827380413399803706504571566017029376074918037410916308331720352419296096365663824056760646129997912629270969323447346175814748720943012455266692950141965255031295680444959300879171110075698657992204480865784800430900617981143770468098433073878369043295263891870021951521789595390990214162674120593729360968793613391471938358244032909139954415775582774439506503102770757837793069816431127843487786332857916449422786072401091018890137361397962053815111673781662225289571128535728124969932446728842424551382914739516292899895210678341698508194369658379469740555400532041035269723451938097550776107241556593998619181679066019310333422523313223932929515210831577898095503476385062225592322292561600689367669612909430513458749896189931169830284519809937719763336372302168856507266511741833915525863441482323265906473718247490257870320852)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [295010370146974807775401502,9679214949694722147363090755812320948532139559,295009041476857592047621677,227296355059295987581736501,152879232176882277075528826136543385143,3549056431242729016,5122692664708346631784084896425660819727899480264226105294660112373393,251448801885115340576279364369481253247512173961697102,730410298418681158212733080619571239235108521703528287,3065278455340123894744254642520183521781415404029646100472,357100202301574454563927385788084445248030883318470062410127792127]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 149241734833253609619130945131276865943032000876954799271066859861414515728063686455123887712708196096394836317820452858956539465185625986897455945738637134782410210895089691024153299462868996806333490141217500615841516224602911451309194174271047055825098967082985844760917518909222969743438438515462089097096310922819923820352205849489663940815330952584996862959685293686692717586533256209692489801004508802618636522158023540580123279583932176787504424592138165105471379641750747767589470945118533621409779911938967367401275029216840187730933544841361489886624096735971695128862546202337756252363303528248829116994467598067226258913880212813105678255121744784073670270736155496722591209858928359233405837264444245079334846966492556491148325827099955693991715578700645091269841439852032777997224971766757269182953102468540217749912259355382875167067882050919868832944743518639181942969491300415300411045340300027945256202411084002189169852111470433153096014996920323079689257685500845207571250669353460694846271350000521505964037418126075769653434035737733715942218243417395862395063057923315243822697709839016451428024068482983096459118261801075922457490243070589361754621328630768466277693137291772440777188661654827045573777235344039693151028738992934074068512725382542662158651695132913705876462662895359375779490769903764588958738201930735608324167725271759094395856759671298271752544221804165943721510778345268366818723320596954349381747960843221566994451108963735763172206436364076982383299928900807312728344903820540154588910044161402800790324008455576979997789678875253360387508217911188783093935305911761871293027022463708057666061592208410437959903738797763334323306405267601055409628552289867992680051769785161361049621470636872016092913267295215821424089918739857886957203660055115221989327184110164125362620752536885290851873183694101692869400985939359415156558818162313379825770013521048495251249583748853109781421800585424876867081793867056596916780988241260381711292692393416455295027175674181551551574052346814920101191918340473467115660015569668656139664785303708315364094580037224196162881598071975737990837261828383140018884061721193711320653438203946128823960909752834672281343709632495981744221929375423999926077020090597545957788080722818855766413053799050380892318119537709550197355116094126189420347889928335494978863904269735259992150622448508476142448335620748168510599894627950512138490985148650154404766095289731196077987399807236200009836032453241881926397204864081141181347527405502435594238182507506646495068242391862378064740806900939344650861115444414987231255721741526055064412457716789336042315474669464134681308746071300772999858939663217698448504071625102878178624252226196327651392961381962988184028113252851356034628066918064225868720378527662356142616651420489344946745730775515897960792277034615268)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [525619979147294,20771663611648759716404789316114483,4129890081419255752863257319571,34536322565475725695125,30694433823866618398151974471572008646077032323244,10304702164987346168193954175965357,3763491271455138766296455207088,28640030157249989430477396732696756,302259497341694917129951417,23123214749892438353622262155466942,3138925035864708898514706717976236210157019703749747562723,295010369642523277441128677,309521022099574049157306754,25713362815872733524202199160640808520725619867755470282709469,25713975814089079879745542499451668644399067363404343723579886,421274880772642479140822964945848943116249515359058979135655664120,421274880429363477986863860673579209034580258228461415766528776701,15165900697744484973474817563894591738637769215]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 47128898659679909119719178595736365693698379654202140715810292268682420480158220971365778574357644239394227352383414214407089085599494633470426255909218665516306802597144644378819884265677960217004941164597007725486412667754510776071804078933595371685179025961429902635570075695379104058160477520599667704518814280604519161519657540156611700477477299667964583660962723775844931068888838674385853874815966266223589987653548077485879890976187883729164568413563622951037353869856108054442427395199408556790313917665828283252563904649946058570845998065755286110259285916808032656028321439959800432574852957552604241844134149032845446603929336804907655513418658304749942201127731055988588256526997307515808742434799797399441209847772450443593230601060389022062190226901064995996067362286646380411184354110527985449117374124825552089985472814194171647404877775912338160796287600555112942090789550375355363680637507481048874296044202313515078512340144144747979654971579799032747559539502123485004518197789871993382282384620813520097804030388111750522571356807093425168410773635784099243984933133609408130712728675482960346115834673529862898116033497554835077808229158978334401864573383393598145543822375343679050047892012149944397282795736049770830270803420231320687031259910212246558666395025865539973671126390022930602399710873046611563091025420070623885619985076909633114700799829522931965536533362347210815027598534801423729512898065481222850765785809377901376793722382540094339161443107586216986007272136555940136584876292712664293582496771340354810909785880671977389927343160252477233157024359895920484828985396335225170249009461726783507382072329222476447348057746756977925525954506793469427153855247104833025189144350530743225685800486804920649300005999206396411869894421559876124481864635256603357366415458099571609200452704822807052708443624034996923950021361104392028705828895941083430256051109126096311802591881492519443077308216326056162898883039197134658168537865152967058556628941431577525410465455732421131713645618836473548746847035241799142454134484879723369157957035899457027466429161766303057400956028848122412263460429509942744484699934092284099742770272997625141881582159853090932580347274551133512687584730166619629850075381783117464816890010048103794575438380922393293369490732457226569502048938878562501374496738806784408819321970930727810537345206069837625773570510906655426685366565175966932026366172922110939492700238760790963145481232866301043451301406986954945429082783901217920898232450852960754078844360662341817346444380065860034771576811898909109053039372314346560357689537012641619479373533765974997148084325343777996486708342358205882923173261969103103441250214910633748207022414045390944756323172565416751441415860768792717066566736055298708382391026053901506747466578314401347518696794602206279018797826285290478905)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [23752211805447093244744959850807940803892999510920,85080733895791564791943529023392471946,377172654296139906796629418329417537685452288183131019,227305209928726561501764493,51426627534060957000661257306441996665346463405270487492090768,2139382853850444941245515848593,2198811229291168968606778940306,10304702164988674459927425531796374,227305210361142496621648791,36012007784290412419993,36962542216697501044472937444279522431416400395949852460473261,19797771156016109693227671639186351,205712376981766681382794604680796392712530578919532043420580600755,3065353288974861403471922252522314263962294372707294665654,2297877871588480788506247715768,730410663794313753393846797327318275078567845434252217,261158969836807070031829947,302797949921218253961450651044153907192761990848901453812660067260,80391957368080680041390338171469328434121346145232,162180744805114668380779995450946640852,362054595954851670745477708875504640988941078667281954477005364209,2436534405707068896059181259763,14935875381514413548810703640389766106072995168180016065930999242472588503481794190335]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 63508488040612208638193822222060857868976479902327006227051955110236186572878764493843275771454246202196095847575137384383992820460970932592185776391945502020713334157189120334692822882836111208701688862601673158672549283822852181314008536934803177717970009609948062292540406918043005625265790500273196903674607528656883154317961620308337473573197726039033053632909763895641153381776759631169481286846574992910812340589133571307508968356092791089570177807997633140466867922848457841223578327426977344858285330432263588154160280006922213681655814575759386226978004265227456598923682343049589627090602527449879962183634278080838901740662299255794327890908965406637856805486438947980245327747444202830446815134516202342335248751190590517247437705492394029596733107026129143087626976782806724593498767016654996294448458232028116672476778613416841972641873446512232863286183849558409724628348786325886514423984415796739711015787795755346942945171300819061532266716442524366878714064988292771143013111068751328490961656498231842564844362831149386189466085225081999272093431372642303879154085982068727347417951017623866898837514992330430040750244503723788002673465949359925018837658729782816109280904915400400160538056640507142514898949096300829976669092300576435943723856424579150383968404555879747894753747703470904504159902364267913786712664179578812165146300956776937646837966402267582829595245166613447304933923330029176046870148236795156245845967251991360596374019422912967733659123679833899885382019870481415695363438636721557989738767520002283531930085441791097488820624619764524039911433561808636325407576218609703463985326026450288495726947079821997405402152990601101693497974147883721627742555986711064700450541812089407160069390434541327133701616679403844364934268097296288176492787301265067205374010549527843353859436120172793098293565216601791246648737022902437429502587762217730465876692747779627994238105660500941840670692934903441366573627414098303859491888324199410838689193590736646705950526556636005399783012019089438243552758960740359051000068172681424192176306312206013652634512785919360191334695845610896135749921904631436193170582079020539023031454347544956054252532654244300757897073512160754264372384153846653684641936706536955739900170981895652057146855815228326383224954579925807138202405193768936154148969829152226215672931156775562794688164837018115954448366179077538354630978883896234178586094975298354158179210879575212219434065102822151252679911582474554701107961343228139635867020159406338227037223386349847765236959969245291123268727400764529980640673272165565759474320987876647645028678496977345565440586266981447377340001839597444199966735308165843520578176840628240592902139726623347308710327073839987722570696130323769515701467225918943794282627204008495666226789558714861898919940705744092235637761885480086527704536072065122862376)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [295012731402225464567684122,231611788641658605631856870760985287437316361562124901531707046747916215475293,19797771156017879625717491373464678,2198845085706867772596064836888,253896265442083553451728162,295010368489570968790261027,4512029074801354319263946264813520136509834364524519906661,2198847497065253061516075752806,16345020544996508506678759015822901360959768413110273088433697593206660458,23965343836862592286081326409805974708950935829271258160521663952103824777,6277850113387165890703835145504464040411108080689647213994,196324096725063270876703141012246916263460863148511250042398216984458359627191,1630548934374172368110411508929349280034285781759666141572086428492064767462497720,766328893631932715193753310297226063654921273053502917,27156273680172707110343,1267796895159029499184875363787,23964561991822204810685738856243970841160183282059852727410351107496893937,8544966783032156160011518833228392256779641444270715137485484275720349815246770804847613962051071]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1565530636278174059174891558818526723529206861892120621319087796123995729329946674854401507327632376515225325699871375911575946401139307415236486598994237414295955862223268015493605111305533202917872573180195348224619548672270152199568562352964072005903964510262386205198130830290720225411750545953542686021800567690323898301665496302952182307744337380892443643431101180223434393904667954213624126727020469313446488119415090934460980727406155151036554655524172811063207053992972832686480502887104420120059493439379447030086566629754077380639619546469737932266387665885372914369986079033026042555997668657662614780216640092269329347157860589396563375218438890026532863729082337059005491768535973255350181472538312560291968644742028027446725989883002286264499857695738888440480393750809979516033538916107881413720405344045914523023677257104124014277316929252056437561671579689184157536753733522217016516749003091805873150007924671391167634987626215108586490159360801648382242134860013029074640263316416214382409310723417835654010837014832849794124407693797595242527002658514732404935500723844411535534015197005106379776897758621302692064091807130136069440197604499127939231030868836113215088317472429290991092027606517728660920351132176264387010414990705129406329443954746325353490307275305915766484139846790957163981137269351060647475022439952612114043611819461288860869459219596572794365517825807637239180396712945711527546606407324723104224229061243322279139882443111666821868277532429404604125301673543321928759966760372196884075114565631079048482921477405367614882993765174986383321472863316563909466543612827606419366876772582477889476565407866144380033375003675718953358053121046929259904283143432653968616425406564724547935964013458030930916834623658675416550456793210174316004254834879786332600964501607518902296738810541365433084547080183680142086973256180703090180627623550599764470131193506282845869202551509969747346386275090235740827226455493100941152160227158033393630934410620617256580406281039013899485206259333350670258306349330758566111248148991937854347986363675320567107764826397946088188171088749810275917859930823495884112972766848607151628550616073850257455469495736436780291672185059909338905749296030581216035106614111356663942391980356122548700236948825914756496406693414160235906487370692988792303316583478016329235232891039319626132100557092229305425966504068814200782960197985289957810213165180803896943368192088389977132054352792090311298189656566511714286344026925336674545392668702767115133657147732945222899129386766872211862117554071502420896407079706545411782763036281003903000219270646906326062944806548109671243972824398943232653239233540548473544865021300897994867342687185702247735194872833768915318603081129105065820812659267893688041903044192105863128715797447591177536869746269220630874298196)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2139382852078620761446905830966,1725642294052671597028030344658752642903718949742735193215649595154003,1822429098544362923278727667322,7359970121472647527230670983669873502926069432,3302799179102812532900241556164191196412808550069412114232865670454973,85080734133484514815473901388221537984,4511861450428510072606951203916270174292445378368737009348,19797771156013747356886596829601484,550784798322647985942922498950988262212407673796058884,12008543421196725100011542805438282,1725635712034123493267523670202563040440282422341523246748257908842327,1725642299074034166401036901147924808408435486166870136638938913595225,2416724938961929592845931700059,178940502578043981342203785,1725635710226318193476159610217855686556474494504044878742615969128442,49013989061373500300773641453595478461813928522241658644226045,1802643815333760995982570381311]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 51765268977405015982855385972037386938054601568623114867584198037493389840875282465618546963146525003279953217269245348570291131815548372897701961525983099812619211078664699097211398965948659400652466623214541730012161501208487989033690708448320994918796398608293634968742468497444834235016669261771840674322785850011971175690136764953631226343711008829360972394451812455246774451260746069536638587838312260709386986252800487673441973645839521879410343299708589367855621040230238318438611359649661579168085466620986710385646387910285961641296031240583786184892879366972707592255898101631325714900084130217943169747102397293594567670184248046377504960596873507879632166829863208080661854728469083046110988491443509974133070186772322981199415299328514947305099527417357137924978712762801298516135671733270667443005437906845923907210602420838612842179524472344122198419610933063595430832293933154877713493037428062415211711973597740920508505883806972419626923158151958642093842064676195220501498352858492150449046688782373688289003650307252330567949119496061803028277104197316778529908347122788750477296017463375032516583936317308038234140852167193007455790903051245900117770358283985781436427167557512217721103365866641858553995496438705342106322541816012484391157277220336994692372670561656462331150179751011203733196197176962197509023854938088647098369105205551211878700292559660328554787154442441397564837537513146865047833906921587888834113972480868661378165391124857108017815898466171209867770245600581152851896794642815712169406497255288718574171220058131205902610454247951526225363005869475003543321369737123151541233282217032845517703109095938432995640161269729605972835881697429712121352782547989731162122505493074604759053876122557433572989544314336510711394480917055510402929178311749507479394583516873362274844379955625085407704072438175198398931623927312435910408239718682876952908843869380470315799832034711748054062031484842958812256736017886917701203689200054555400486346142738206143440542954499705463049860193570528697969005378696073742015197708362275004574612944148212232904323577663575481646372898106815043960561919468448857891170047129479951559277716647862495549447349913856831555252219726341266372170346667235257009878571723274269109972786082682389637710482242160271716822031455845874499970684713455863220782234870037335846444060305945753555971586050593186150091741649313975003419671564994573426921697848113865487781217414684074874713420550664633641779260236194652084477702550304015713676757839046550828522195729836369443372776929237645068852541360479610127505887340084891046644157355992991753789619718460838317199554665849770401163858321330152797558775328221265545070891782190604297470596397814439105754858125055444290252543548917629546266248954990236131695365503212113992590626179938990595452972987438310022553658883671348055034709421578503798903633685)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2416686261009979848927722758144,17039175239502735727575826860630109,49013989061368385045042983293381765564899421531672862880325748,2476175084216883637907594043594,2198842661361938574202359800138,44213323969177470391536068845899349423301761327537,43391250635026156000225714437880259438762499774645777889386933,25110761106146294945744934031525422641013868539398893274030591]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 63599625885772615860192389834115125794538330345105397143488292107506030546397643142177781504396398318435585920783924635348272268708538264604183534476726237329471866527653454149041069326175671235221315729126746784187656303038980625834009645204546904569408135568763905564871090226889073336458595779814381871669115797636667686460303309544408672732551560341324457415356838093267490692674889543789120654826901829080271078753393337499706257188226599568418360127883259066485064343671002692378406288284333097314218267091237432079675559418510037072376578243821887320834887617364990378177591139178668345227206787050371872162141470775751041768447877757097370216921350201666362703710588314219782693230297990760753216853141908336468032552747551542837826226389954985468787914317266098800824440876167541195928250091336376814675094435858178642308121779640270180828403536757950966947676249614297695303782792930857740762781293596017944639334370537695573746492466880600983282867448866300136230080644679399090832393139828468010123664675132470750810537526768806141991220890410363046052248677181279548649182016834753623479348906065836258137601194575027549077254826393414980865998756269126484917530877969562156230965169365750366180888232928474428987320895796973258680786858126398706522443737183417712476487957062685915746662171369822643124780753620363036553711299269346813054286483279184061166000637495663381343813517561877796646928271558430229698781650771876224684154849759924781791002528281654625033340097907461821357054982361100484195410338590156853643801140021883194301374138155590479513774753776074435969882376963518716323726964892701981774005741968128210190913697671496060868370847576680032462468855211513280455837613401238478544597428676511120021739388516849421136964035545898788154735885962564061467326098366119326622243723666834842395890384343093646631838732331373075757161833794452870414419382928790299636263695086931788320146381158853005069182393814898062391366552558012869459356716171958233517219599683735509231168330234023723339554625790765115783367965870749822306632312756832853979635194612672254762837829111554891380036880311619653108760799838075378624940468025939662531355247900059366725173419126582890723517165273008124880370944799485448525650041535681366153589020013006176253020566388331468267489779063223897259618140340118814467299969072002577030374801153928478202734644827502747955298747326632873155361037827525419933782954749035599578747097681313033794324683479512421966863370052460591997756938747950647785794132865130586740492145417832937561100167225895769407270612193405409619174876623296704997691537286795969340125661455868241816124223149680765363485298028251999106758953733352935632674910890182801847132470280461978692728438568512213269888082165943282740004610999404053415614987738625622469651248597155248685208475190154124062873272682585162994893173351508756150)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [20771604043019327310904456863998672,766336932425644076751192572701981812299770163114959585,35078938735859327152763038641422580550452182934479,3451274713469001300105189419491578368467638505177328954463110058894329,383166273804451405027224727446235853621009623535969277,20771465463860889477785903441077247]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 309162950402995790963719473857655119820121552236022797742278197966730372743731280145333397647351534289170321086600381369011950595304558683083595732142856219501945957118208213673047115214696815895762918659249402503162194769043554473670887543678316132377057825482586560679180036631888216956725332840260369760316947045154202049014240328944288944515672792751265973886696177303988459205951814325239897676433459328252439418306789568396669206571640684622849908629740445101373915896179764257847175368955532351607745377906982808703155022065540560688236728898988208065474896530445198584463279737618523672646785625082772212831763568174647611123554683310644653954980069464762695860270811980267359495209953431215782942608796263980351942524539819275865745233024682455066176434108503366909935992966977815205714743023897966908745480655518859337176019469025996126058986208540752854420920524458569000861509398735105856173863615089529132243479185356418779816923107043919588436260663545116584016723759197414044233671872655890733541655204288164481246688134007270388108900579991155905873917503190134114747156427450504983067227650905920325344093631350299909709171288908824867723557501146629338056538030856503503093259377813924036305057481861967603065894063954421356201731060536312103717110317137742768158072568157751632450275410893523760220222832409038012733682670210283899605364890780793468630254029059020414045961592823579603501258190069943899661174022301344899960622179695254437559782329909418362236170109756261202539819766324872921133489339584529266881791147121657556890625963908689005334786234932560481039966338778052317816039821238409211131427171766155383180661889097962264675266040319917435042934576620144420207343648160316386869718906966187793549256481745776969013337904609061161570478320284041709260214882955719958864818040299221819672307007441249285980888243113471782303412804434436795335199216809492490357657696404951650318646402656348391201223428693434121865175953267182633462586837439165281505484253133739204583064187587740942785315851150896610159057142748907041705432289670529909819266930788423307724563978193916498537276727734590196928378198921687670616435213545487492525716096759094127650960386577129367275088013710100408204025464734532026854275471457765211331439185807663544394012845687886485115941077644101133383901704653719353168782084665752701072289314857851462577951148582293746615987067478101279066879050557618414174942274493057684899149767822277378749545517407646549216001340439958741644258961906060419482489488530020606703973620595547666213001535472970201936247898120037703603448943666636047951360024089492345398160865039524238301552905092289746877882812785621630580752360818098407834626257463464092106217170455509762997286810691247447077219782771592860153945147676086891282803156472836167921184)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1393962748367885430362649093452349230244890,37163507527999612795182436953912283998504025446188636514444436,23752211832674999672721884214170309116856099038393,559489227892136301294507938982754812476375233266007720841173165244,44397009370880561759723662737677166346332245984990508056208667,19797771187438735099141446534194461,6277832097083434715859646409767540503133617506053284849040,261155133310233358740514217,19481275078863485691306,422931834763594883560618318406041308741374667334702725154398954933,1712162319915676300844820114295107601463480960970134458246310943679928,28382461500447428778191036667508184138201635159642351280886566931325674955,121358040971364098802159248840954649004747858400842716931768621480214465081919231429600721,401540073694877475672444867604396221149868646385125985789650822636,127826885978712527589856779729357271534075258937776547579172454840369347943972903368156671]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 44908472836755638025966697201332398442932546082490582755505639724633642489616986963671849541193853697303504704494925477581478888827472284038730122845679102097445672774696056915157301356512164201188212622163619970000871880112399773623397915344253461216993271498512012854782638990386995738843205896120618456866572987919552359432765665671778946575707063489272804101238822157987737074602807175855346767386641880363500010494248859492428813159686044826903449534378482617574919157256586395769131836886273993087696920011540136465580487452497001896224619132261820508043341549858962895954929340057828255889350417901944665663500903861962778593348815792769264275497139688804063042652394928487755176273167568224142518306994914722138334035272584486571677520160614132286959409558253229974240814415547320428933382796495255662113088533278745801645428978009063722195900245256032516161217252121726893370535363877931093684468937865451082287835163246303065551355311754242170737790792377923163520149615700675939181155818791783118945430504913434564361018679386463241061369486149362386213754072837866319455401600666089306631500155285773712951273989695316127938008835129399603149572897574251000455620210364166283964543870812543717480448418523485082557427180712282336889326204552300372812791784870180510600572257640560620869781708176183800667425641316557040787275452871975204426274374104597239411076374161172201457267888290858135199332619610843486381028200086041588787532634288383190098857493287133936815966549507750164258278293794694932345803755936610801018969923044210568003088401471159769057411140527322879931422199603509471854397071003169618220319127456795249683974033852164991031157107000700551518476338193019551893256662342227130132797359191316371124339955305603204535193500033151866608430611212913891855572128300816722878661448372398486434706065266517273482123516557069649995878692359170662714171469346973670438539426749224265951119325698752399343009038048575037465737319884423161421272125145867379147977252876714653338146915529152477252413527677969165170574257284839574431955563475789155324749864878424214985098389585258439175486313457747446719785222606843675522442792911089738670010401304164182371625485808187639530010535352928984041630290023208655485210878816719680416082330942574141302082162298235436019477611661540307238421918820951044114889909803513981635925955396464862457129045482819441263863915857967009829793177118773648026915122873430885618832082082484586855009335963452059875025575498718290039810875650619694301507325321498713291177117408969065730174073296413579672715903432161473499083447742686070033279355337708388391003710795267699517842237548333730169482706993497932715724027507341667609786341164081446155627562233535341435358784876711057632603572095890435034243003199661678907259919749221543465)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [28383270394294340970013981311800326723816693223549807203171365428094461481,31790560051864795586804747767810943756226334713543,3746879128889968066180660946236815261045253832,24990275915937265271761032919574218,2535598631334360073257547163341,162180744597126237475716571027415819989,3065329343732213779920098648335147328045978931462393980642,374179863470856339113025631125546352942364291305465643,1393330746615699760845100034754647376455140383151204364935811183409962506911115093,3289324143488799303742391510214837068162227790636195555773503494317952,3289324143488799303740199257758840713784922263387121131244019595503612,166172729089218430249624300748259944447]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 552383778094801267576140866877187718809917475615552852349947043988272828866337871967874061252600335240508074100653766982721046308033546941888713930072045315193896497491101569516614337112586807697653539878620369976718414728176937300662146791964982403591306875103289263887823888707300629104558524629519746739481356232789086853933984241485725270724559465119945371277250293927482367279321626372987527243951888754670427862174715506526076190144710586756879807561077708607111384677378387313464180953323001110913441669092046111810446389710746069731031011995677739388087621408072134801723228943961127993130820211290383920024504961130065173969361966113441211016223840467083401193275155006189851807490382439286728946672674278315617019617412741679689589337667496416827462500882571953576611507027928339196827297663874748871227184148021595091221700552399880260922767716326878063628013522895819971057217288129107384768118242199352878823925016236106346441955082711385044979590734911519261007438278479513164271427737705678480949804491494225751939858805735411712019356581430154642435428613270090963410342122329147647867501194757937504697329330346019760122463734514128940056091946607420677329338635318242576492508810043341796471320833158483566121538229945440428146266637477284256794075231018210902528968904061993128257738920919999490755108641678147088265600088680475087196995176635666313881027031464672116176492243908814953563653943472610274439887956059001969513355433584670426453347989632411414830291544800898292665289509162100519668162274329599664642651015026036583231818746682527615026633052463932319243742856649899816083861264089441547606917036247323449595629555610216608671335838006729944181461435805826476603955189982974771910900194134879436253624258839882278480075330140364907747045017333684200087461662386956783658260024411905348758716554405817226914324596918905989956834039222158339163463218143427258718533839225411176353978916010085022664082101117935238286129924154597019358099231166922685922346743559094264149781390097036961790942666850466494419765747360205497755903442198114770599026182337292952234432745391049546560099213393702039406288672971059979984284763392874106584114386737659348700494292195692505200998823479161445171136019390669204953912398665214362701459595572240019539863883901949347027995738433147601406695161787392631185246237710132043293573958984763981366271528093144094839154085325853041395108130674144074900397724071741819529632067142660409150963099003311599905023846727442271461855032065251781466373544708100480580086668501141727018710390997008727584086248869208417847659999334735841705485628849753994738986073210887799385992805079313638805362466278805646364202566174648943243501808718040373727355736333250306944365546277366830550929205393674583003485696710062393786423982309014282643179516840024979207497)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2416724943979443842336330508296,170161468306621801532326334147916163269,35444314145192052882313950177899910445560303610152,1393960087801413921185279660305341567789556,374188267105270991804805302313334471569727312917588478,3050424501049698372586425674239]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 9448364706302222326785645840349198875646458216868568188374218497485939174309120379771815448068324936436724695286009736995563450731958374882203449270106325535455538605592306180389943314561673806724366566219731418992952133715915652566234677920045582182483877078373321797334751067078653880409498682207015807429644431975140375144873084359266568418517582656209820654420751701269625413977402487956201465794327665179643614918704246784584088643117612817985366357509931256359976823769708476307626333258941470442382719756373178589747608986832101960545393209019621503062650558633705569697618027882022187500653971387331395654729739678263018672438117326282309932767753952924129139331228091087859651548569867613853915560432651783629546143543943776419549180543197926555449255133797105500995096236003459271642168701928946875557240432025298630864417076510168531680774463237300344772905104719761631387594123537893221001423005670465430369517279942739612680158774402051263898934625090765619605585475237645766508037536574915591032858779226544148680627941912678025965256587939829196285270178189654328100311138173405541227005364018837097489930371055978044820227572115472620014573527468653552545451912180341343334208834700592253346987770430742155979051692264145024268325301805980776778171496075362873991369476775013443268558560493151178941361245112138527546199666564541520059900616281489166922783911162467657428630187372045265096657756809618739100749468304750032706200083507000354363303845021761207805202216051528710743639350899902139762606878476444616655598258306889746413648473335545099709488018791813828146100140288006373314780423498994012393309967991666697147469901298379461841640725391960341200321186624528305413741831824621850628424570440608541782886922877499627423018600840826094558693567771993564195940610836081255158567447278057974401028455926906112771531982449910777912758990193737124195903751283402840736194217005860853575026202577608366404855124743996159840069901869008449202336725691058954597254401931943867616822538855797876447349384398796574211054842561393302307293722216502738954617882804436168794116434372967615029367017011176933738259290436047699492558731971772605002798808319186050519294916821652935197961893754689353633715273322581537927955213734541218689239025471702808350251393404652188106915611947176350846022565282421900501307501878225088225790386948639917780473063544188717559197305035938453619952303450996234036326426391059308820897406315704248782502355352193788689963000754088779238832793270556922166502248736992465816446006403298133130392671795411546117703977511947578208227683845799011465155851339398619158323411437827162881238929925971884589719337749078833075745760095156597180955199740525010410431387442930267091631063456037212768975921246256955039326702361979629167425072684064217629)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2925359925763218527206823800532896598818886761592731426558166033656379,2178967915869959563756218247823,2899439917657115874592984530047218903939443390,658562871192206088920123686008770672685306504387390146,1881862310573575060661037984538,45676252865094767958133011612005170036908092713834,2942678812801603604742368216502717402061621772837009648506,279811905220483191107787495941193788300,374188268309522126214147464165582380121697454119086999,25111349599399764213345883872411020931239453535905917702663110,896403261120724233733165254535931712137824268791890803193597959205724220313072211619773967317,249135306000177740312628145364784994811637286892878087293035489465252861594434838587414371790303034944454786839127341985891249151]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1318172206278555274939083717854305401969812405196707899534499094038321346951276323736074183101062557729094124649841899185410123148965665332621620929225392190179642766498874350148249014279803330716141045952720039333879225697059527826045082062108545842073062016545835945642890343210791256589328387726902327887055338369074709613221552105702289686915876116376839192930518945168327760244355375704731245831045753933002059967504708770694957760422096877143029506000609776445995217639919570481472599217003730568658278865736496127472758816829148903357369718551685396172012729885047718770947938980863838038595296790275304834824772953504075163712989705668234627562330277626537681150695986425300807027903495635636565317086456019234570988105012642717206240173162153913434634764030864120170726741225605977095978108231232233370165138677376983447699505654969717318523822364846814638133352805963005635456265102126782966515396450815675877457219109786349440601177157420270096496520551688647552755018623027079413364237886814253018871546835013687104879017956870188367467431719077466884112203985252704458216342924741502402674185782267961773944794822506194825979793725961105972989817549078881885759634135084426251079607346735408369790285800795335094036828177736128017452896938009908360932997696872482078550040928191923468076553368274810623339709525288248814931299099809562606431252638402734010332437552243707730518436832627067957915525217981900712749992699607886865358314412595773850231211408729815522580192743765588249036498457797976698217200533192221306491746393349354790936172818607180674490389104537107234893415980175529490700189027765200481538708753809354446474843463889981519236219424160114306771367677949677398524196092636302155442199740332056418067406995207131729846294546833730404039651770282586466767813728198450618671208096055943815026789660333926223654121018735343507492037361514479894508726718753139132845828231067014726263552732551087129086098849910592487479689636244509219375420158983490220689082300674771884535835146635651691127752047654995227124968894181546767134938993895539255101509059038719151720902884245314196544516598661617676303354836649291740724320629957753639273125656096759607039174636277034489931575687299935755679596989897600361683452989943772774780345927469171902960385701767499395799730757766082605375344336222509580352998797150627741312061220733578908723697135385143200133039998950311876981079976940748460093174332796854418047081059294644543445358116528423256224316078835180318588967154344877038766881080704609488639328442129726417240168646571917398541943316899692618457534294087967979213324398861676422921643390664715288446130196174044827276776288701472078784561726338966923570958793245340203879535713207096135826700609759376113968522151070859464310764850759654307009399239207288992)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [44214394415840688549959062207796524643468064484428,921934235249058782857042012994377144137056596896672846,5575540235169479163786589844593980904535649460,5709606073129982836128491982981179417375993078,1110787995878109743920830162261934053551454,9635065410110130610344713068551730943549533547,5709518950208928758050626553136167551410695533,1043084776213990874866274344445887521138316411249045305448040780418967505730865438283318848895,421299389201806003944487975604000249121587078439358807898888039821,93547256348826185686661161265708273141832624139707,152342954603481341079875005,460989772349627977923164219914058871306241183809170882,380174577811778370158173263404179285451346737912769988,965662487351561375263530730294954200892323355832047929627668530201511681724505817849803468247,47610885555201439841828586127265995789584955567070095751278048,10883634878115194647284109769795268688760040944,2535603468218842565075165736433,3451278016533854175805131923182651892383385731087803014914991563632120,173312185815089997798654917035487305133147905586953299402996803662274797271789939285382880656567345526151006451444260667535027711]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1050193955660471261297471793073874945948902931061268363501754224401899121221185396666686495970323867181813387604558660189650893679089365198731816398704376895674579372918107000780724898971254555742407165900665928869452706127655880808653811896610718973798965844895187520274012398307212894443630118237896945486226415014960467839143675625148057618253317853412973562358390096836871760102877968128489381305777877527334568187761671512266832069143507257062890505558023152593841325726284607579020635114164343066749616641284194054787356638811212429802350404460267485179129210754954669765177394546647842157018959295695142437214913693866232665928814535990052747460933735061130152598721655830565207484437107565286935698311440362517951255867708981253121173336635775958325041984635338253484457103734317892433291158226850526274980454946965478137088537247695740541734748990414142208939760861937531902095970557548095148675487872046104285317373404046394219258094849299256838840140397306980674741359953335752404385152861114871267684516533299110005396091412201581084220576167234086288769245305729364663601278616298665271205977215020453894446298446129152802504098613958771604195708830422883918191346446736783040288959483221956153456769036408151888813152912025529237018827834935326691435167651554169463334949982988610372021854839991758398624673146406360101424429908528090722439838386855950294157709021959085357874957013259048341274004955074400248097907183851525219213527611350181888319559490151689482712803728485861510290757309184027673297517212349201100286460223449741377906709746100234646334439954247942395627579557258678463884575126356650145299506845040499737298931595213518781066295386538524180368252141968566291789252452762788341214044292090877710532778436604847219571248650948169658098097487364807729237218333062672068586458599835018588321589081084286578789748256994246270996828807106591841402662629022347102231397042701971017993671106790755231467779502239660616232957686657882032544781638985417509044305426515273351265191319828941309314095439153274677163014302287384155945964954219855239919523421155278441906189596654280332435081687181342970341379996317488062450151278059537520634609252490078771695944587928686753178263700416924503379037989179476653330707764357178519198533764063666425584847956935642193409380660113713948484422100536785077621847872525049433410459914268179231714159556074148332241320752992373646236345243892421121213315044200267674229385795828094294157831534506343759039044283299621492538399302942704099342150897018505973024911574281120377191265002126011551849484589605991551256654836821503064130975463849519277158562603974453258701334234588856179416325557737585423405161327882022660519866434708463982877811208462923041544106877026918649426758189876192305557734082677524999253661941388208881091237114594511844542449)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [353935536823378402660276431890528040546195,2899439917657115874602656231788069913708883860,5397134273581234178654305279040447924964585365,4282097013654703021577519365408029849665564566,2899439920980834920986558131612586559431667607,766293811570602462305187488394190154679551342512861137,45675717647210003223177614755947254130144425963507,2911879952228383596992386878298881238930564859002015593552711172648959]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 27820660852063197672005653049288039340866314812355594463239100861846829348019417935824452804939740719831373312434651677159891196035972894590674284244683105433262099687672725733606171820264137248607963303648499561065294336781255745024920819612470522150266527729186728812857505451606783052297226755989543971455504387984926084507825108484841135679297311647504577706150148925735893725401312704195314712277149396979044927916336300430575327817584267175262928930400028223365585506159728402965750201928609419492785131767079674570408513461642970788349510669441399578920001939517284843066562681759156261594826304716680551785986888238933988318157158913172462455271588588120831552635881816406824195606258027842139336764922709389485231865563142649419551606416670126416933082144060144878193275167294408786100141310662070221419984401976830848959663941905470918835366669115474433786507471616774381110750430623164925228628955886537732268951693492314460046704897083408765491942438580671751306891278090361229971503410554777949520596570516945129753202860914694178778523573670387294773071036103860598895085311249256210602927545431940702405643690970962219586050717094983555128382088291076318354885057987120671052340441513290804779117065057911801715523415894172441213097596614485233623349249394463955056968327478626067903260170871958186091421411496479010498262680527309349883702594932289095330526934767397156731777109641898160041166086126704843899553191541956160511810377948267494286942873005849383369194265476050937063150352898013925690609818605129628525538616881122520179706911884448415439306611795351774735207232454354828806895974440941297939526309446147531284456396902464820389544648690159402493384596188596229906259739266890595365946758832314920142925876032300111389779268894991316292514023302682506675839184295438224117330054456369292279628406644879558334682150265836015626493695350717405568461558625128590290645771395810883811353988266046984539064306388838245757815589425996927227400717459330316123757032046779863342079634651235912028569039348100837079904328866350677132398910060389806331043105752322864104256989047331126049140220862805187757353581983942666740705380129604819092428230966993607859010101371250046685429392450593291200403494743257428904765268555520322174992011569846457876899863799644246535428777046347292580958957108502321554878938521651992171977099761949410658754416182205901898555575568018265826339271140818359350108492490221270810134788072289865019359916258673466997302279434927634278749490566371632182958224705902394921565411902720931690636788686571311873132924235530242357636198171234524102669243729895444015170602276756539859232648653016901153634765580966180776982284883385953947068510521025884595925555079171551896987860515361030173754765128758693240346502678669758686922947293996620577)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [353935536823378402661457059544440517324932]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 133 s48 28672 (Replay.Compact.unpack 133 28672 20162701855674863701941970146605773417441460862907469578889219684906873061893640245290482702960489266592667609931958353862281589273516400129289355076445176702948817299303201384100202773042549392904132289043099737681766277627600634099607993701589714357944590518562419627818443316191080776546950304617121869135724989490338454026438963873393873672259250322782585214172058344414886833657255828998346796016499046760419069952360027650627569982347126262857337475748334905785389537732296562274498447081575768179072888158340987694746064003494626309908138913501755613144984551468576205081708283643805151109704832107825043946994041849073628814590097948749216254591642450266394594023467185195562912382186211767528569003322297028404450356180501565705070459813040)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 46189270726913560576 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28804
  rw [show get s49 28804 = 46189270726913560576 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have bit6 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (46189270726913560576 : Nat).testBit i → i=12 ∨ i=19 ∨ i=30 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=63 ∨ i=65 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (46189270726913560576 : Nat) < 2^k := lt_of_lt_of_le (show (46189270726913560576 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (46189270726913560576 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=30 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=63 ∨ i.val=65 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
