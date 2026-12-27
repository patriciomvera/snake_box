import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2670142 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913358972) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 1108007568553951382) (lf 3473719)) (node (lf 9731940485) (lf 12685107355) (lf 1153045214564942032) (lf 3424615)) (node (lf 118207768879239) (lf 125908377247941) (lf 13503516619794991923246) (lf 10201423896)) (node (lf 1351843) (lf 7449862223) (lf 17249050849) (lf 123158187999296))) (node (node (lf 78582687194285503361908741) (lf 11879686289) (lf 68725987057749) (lf 3342663)) (node (lf 1543675923) (lf 139101174472885) (lf 15906676933) (lf 3539315)) (node (lf 6789122479188201341064) (lf 118211393151111) (lf 2056439) (lf 14228414548)) (node (lf 125906229502117) (lf 12396576851988690042896) (lf 3416479) (lf 15435874371))) (node (node (lf 2617434119) (lf 1387141674136125460) (lf 15101305045) (lf 3375445)) (node (lf 10182981059645083369476) (lf 1441187618913386528) (lf 16711999657) (lf 3473791)) (node (lf 990879889287708812) (lf 1794253) (lf 2056315) (lf 98967321215016)) (node (lf 26940786663461) (lf 5839167571) (lf 3522841) (lf 117661971955796))) (node (node (lf 22541666230281) (lf 106115288703145) (lf 778327) (lf 3318163)) (node (lf 117110136283269) (lf 1614019) (lf 1958123) (lf 15771762704)) (node (lf 53330676293649) (lf 14832771277) (lf 141304224768189) (lf 13087703092)) (node (lf 1532079) (lf 1531274456545656852) (lf 3195179) (lf 126458870415456)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 6376104027) (lf 3309885)) (node (lf 9961593105863934074886) (lf 68723570860085) (lf 1153045214564843680) (lf 3178861)) (node (lf 18143619768341) (lf 8412670170696942895236) (lf 2105583) (lf 11274616867)) (node (lf 1351717) (lf 14027448463) (lf 17249018049) (lf 15772155968))) (node (node (lf 11074117765) (lf 7084346957107568115856) (lf 12839492374438441861204) (lf 3457353)) (node (lf 10403111059) (lf 12685058221) (lf 1892455) (lf 3219847)) (node (lf 828750302635278472) (lf 40136939708425) (lf 2056403) (lf 15033720928)) (node (lf 3154452519) (lf 15101206735) (lf 3514795) (lf 2031811))) (node (node (lf 10134560903) (lf 101716973625493) (lf 14832804045) (lf 3490133)) (node (lf 12147925139) (lf 106115557171377) (lf 16711983305) (lf 9663963152)) (node (lf 1288081172622163990) (lf 1925327) (lf 1007707) (lf 109962437656616)) (node (lf 1333091880732508196) (lf 5839151123) (lf 3490079) (lf 14227955796))) (node (node (lf 79791760605864921497911300) (lf 136901614280873) (lf 123160269373646) (lf 3473761)) (node (lf 47830433718291) (lf 1613893) (lf 68726792429645) (lf 10939990040)) (node (lf 12953329809) (lf 15906480325) (lf 1153060609606779068) (lf 123157382692916)) (node (lf 3288703013) (lf 117112082825364) (lf 3178801) (lf 126459138850916)))) (node (node (node (lf 1335443) (lf 35737416622121) (lf 14967070931) (lf 3440961)) (node (lf 44533509398537) (lf 68723570810925) (lf 8634112179769926238370) (lf 3211631)) (node (lf 1261021641035644936) (lf 56629748359175) (lf 1153052362329948336) (lf 12885426211)) (node (lf 55528894308389) (lf 16040845519) (lf 3187075) (lf 13423370312))) (node (node (lf 13221798021) (lf 3557187603) (lf 123709890978005) (lf 3195211)) (node (lf 29138736029715) (lf 9298023808194401697964) (lf 1612345298024710182) (lf 3441021)) (node (lf 12550627475) (lf 1477224663142154248) (lf 1728691) (lf 15436374118)) (node (lf 56627600613383) (lf 15101206733) (lf 3293455) (lf 117661166649416))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 6510338139) (lf 3424599)) (node (lf 12147957909) (lf 9445602264933595545760) (lf 1646761) (lf 9664225296)) (node (lf 2214797329) (lf 5436448837) (lf 16980598971) (lf 125355600674856)) (node (lf 11342749833) (lf 14295916691) (lf 3211559) (lf 123159664394326))) (node (node (lf 110511187370119) (lf 136902151184537) (lf 1585320401457348688) (lf 3375461)) (node (lf 1677910023) (lf 46734143692805) (lf 16980484325) (lf 10201096216)) (node (lf 123705863905425) (lf 8707854109071898083468) (lf 25636585582) (lf 15772057652)) (node (lf 7315234853) (lf 1540282755446358086) (lf 3391797) (lf 138553766936676)))) (node (node (node (lf 1409359877) (lf 11215908654132681342992) (lf 53332555817045) (lf 3178821)) (node (lf 7674638247921714299016) (lf 12685107381) (lf 1603340847750594628) (lf 3342703)) (node (lf 101715631349911) (lf 118211393167559) (lf 811091) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 53331750412361) (lf 3260675) (lf 15033172035))) (node (node (lf 2617319431) (lf 12148170899) (lf 14832853205) (lf 3342667)) (node (lf 46730922074117) (lf 1581121) (lf 2040039) (lf 3359103)) (node (lf 10805747853) (lf 745551) (lf 16577781975) (lf 2031651)) (node (lf 88859811084653856798556166) (lf 14027399313) (lf 3408153) (lf 13422649416))) (node (node (lf 40134925950983) (lf 20804157462) (lf 6510338127) (lf 3178845)) (node (lf 117110136316053) (lf 565315) (lf 893035) (lf 123154966773776)) (node (lf 6509830161) (lf 6241755205) (lf 1711436586065690716) (lf 16644374568)) (node (lf 10994736881380318609442) (lf 51132995510293) (lf 3424553) (lf 15772336214))) (node (node (lf 110511187370117) (lf 1116998273120665752) (lf 1585320401457250336) (lf 3506533)) (node (lf 188423) (lf 97926090784102505085681668) (lf 1957999) (lf 117657945423896)) (node (lf 303139) (lf 7449747535) (lf 210014909087838) (lf 13087801408)) (node (lf 12684992677) (lf 12617996332616565440534) (lf 3522869) (lf 138553901154406))))) (node (node (node (node (node (lf 1106053) (lf 16913465468) (lf 1106053) (lf 1106053)) (lf 3288719375) (lf 1108003719927611542) (lf 3506487)) (node (lf 13758505101) (lf 1548349) (lf 1013431976714698912) (lf 3457383)) (node (lf 83573018345606) (lf 125908377182341) (lf 16040911055) (lf 15771828248)) (node (lf 1368227) (lf 7449731087) (lf 17249050817) (lf 125357211287616))) (node (node (lf 10000343173) (lf 12953460905) (lf 68725987057741) (lf 3375433)) (node (lf 1812111379) (lf 12953559213) (lf 15369543845) (lf 3252619)) (node (lf 720660063086346376) (lf 127008023044231) (lf 2023635) (lf 14362001443)) (node (lf 125906229436549) (lf 12396644407632502292496) (lf 3449251) (lf 15436636262))) (node (node (lf 4764917767) (lf 1387137825643986964) (lf 139103322218701) (lf 3391829)) (node (lf 10268876947) (lf 175926222913568) (lf 2040037) (lf 3506559)) (node (lf 990895282853200020) (lf 1925325) (lf 1024123) (lf 105564391079976)) (node (lf 22542605918217) (lf 6107603027) (lf 3244315) (lf 123159530176596))) (node (node (lf 40133852274697) (lf 106115288703129) (lf 778319) (lf 3375457)) (node (lf 1237015) (lf 1630403) (lf 1925347) (lf 16644177936)) (node (lf 10805780625) (lf 15906513101) (lf 139105067180253) (lf 109963242962996)) (node (lf 1925295) (lf 117112149942421) (lf 3244331) (lf 15772418144)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 6241869851) (lf 3350935)) (node (lf 96216999387271) (lf 35738221977645) (lf 1153045214430625952) (lf 3244397)) (node (lf 13745439023113) (lf 1630279) (lf 1941713) (lf 11275624488)) (node (lf 29140078370853) (lf 14966972615) (lf 141303956119745) (lf 16644571200))) (node (node (lf 13221601413) (lf 1466419) (lf 12839492374438441861196) (lf 3490121)) (node (lf 12013723795) (lf 139100905971885) (lf 61029808136231) (lf 3375485)) (node (lf 828750302635262088) (lf 44535120453641) (lf 2056371) (lf 15301640227)) (node (lf 56628003282983) (lf 123709085573265) (lf 3547567) (lf 16912449603))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 16980353237) (lf 3539285)) (node (lf 14295408787) (lf 106115557171361) (lf 16711983273) (lf 92368640737296)) (node (lf 1288081172622163982) (lf 1794243) (lf 1007675) (lf 116559507521576)) (node (lf 1333088032240467976) (lf 6107586579) (lf 3522847) (lf 15772319828))) (node (node (lf 84122371432583) (lf 136901614280857) (lf 1843297) (lf 3490145)) (node (lf 1677910023) (lf 46734412161093) (lf 68726792429613) (lf 92369177608216)) (node (lf 15100813457) (lf 13758931085) (lf 1139548160517701820) (lf 125356405981236)) (node (lf 4094042157) (lf 990909030104334484) (lf 3211569) (lf 15301697636)))) (node (node (node (lf 1597587) (lf 35737416605737) (lf 14967070875) (lf 3506497)) (node (lf 79724190736521) (lf 11658900734477227950124) (lf 1876069) (lf 3244399)) (node (lf 1261025489527685128) (lf 56630687883271) (lf 1007715) (lf 12886237248)) (node (lf 55528088969221) (lf 14966972559) (lf 3195139) (lf 14228676692))) (node (node (lf 1105927) (lf 483379) (lf 139103322218715) (lf 3244363)) (node (lf 46730922074131) (lf 12886466746) (lf 9076870067985174806694) (lf 3473789)) (node (lf 119859250946194) (lf 1477224663142137864) (lf 1126035161941164210) (lf 1925155)) (node (lf 3154436103) (lf 123709085556881) (lf 3178773) (lf 123158724870216))) (node (node (lf 1122313) (lf 846777897163456660) (lf 6510338139) (lf 3473751)) (node (lf 14295441557) (lf 9445602264933595480224) (lf 16711753897) (lf 109960827043856)) (node (lf 4362346521) (lf 6241787981) (lf 1135045110511911098) (lf 126455112319016)) (node (lf 385069) (lf 14698602707) (lf 3309863) (lf 125358687682646))) (node (node (lf 84122371432581) (lf 136901614182553) (lf 12986944728738600452128) (lf 3391845)) (node (lf 5838675991) (lf 55530236715013) (lf 16980484301) (lf 13087473688)) (node (lf 123708011454617) (lf 1695823) (lf 25636585566) (lf 16644472884)) (node (lf 7315365933) (lf 1540282755446358038) (lf 3424565) (lf 15435915366)))) (node (node (node (lf 4630585349) (lf 12953460911) (lf 68725987057755) (lf 3227973)) (node (lf 7674638256168252850316) (lf 16980091067) (lf 1603340847750594596) (lf 3482023)) (node (lf 88520954912905) (lf 127008023060679) (lf 811059) (lf 13422362659)) (node (lf 88255274414894044026257412) (lf 53331750395977) (lf 3293443) (lf 15033983072))) (node (node (lf 4764803079) (lf 1482805) (lf 16980353243) (lf 3178833)) (node (lf 46732801155093) (lf 1441187618913386528) (lf 1892553) (lf 3383707)) (node (lf 12684894357) (lf 12175328519692063703106) (lf 17249018103) (lf 2031779)) (node (lf 783718705347707014) (lf 15101206673) (lf 3424537) (lf 15772221512))) (node (node (lf 22541666164741) (lf 170427658059798) (lf 6510338127) (lf 3277149)) (node (lf 12147925125) (lf 581699) (lf 909419) (lf 125353990062096)) (node (lf 6510092321) (lf 7315497029) (lf 1711436586065690684) (lf 138549740404776)) (node (lf 1433773) (lf 1531274456545771588) (lf 3457321) (lf 16644751446))) (node (node (lf 92919001391241) (lf 4094124083) (lf 1585320401323032608) (lf 3539301)) (node (lf 712727) (lf 117111747322053) (lf 7449927759) (lf 123155503644696)) (node (lf 319523) (lf 5436465167) (lf 17249050873) (lf 109964048269376)) (node (lf 11611185293) (lf 135804653068439) (lf 3359031) (lf 2031723))))) (node (node (node (node (lf 1204357) (lf 7449485359) (lf 1108007568553853078) (lf 3522871)) (node (lf 13758472325) (lf 35738222026805) (lf 1153045214564941984) (lf 3506535)) (node (lf 117657878806662) (lf 7822338331541218279556) (lf 16040911023) (lf 16644243480)) (node (lf 1466531) (lf 14027448519) (lf 141304224555201) (lf 126456722931776))) (node (node (lf 11074084997) (lf 11879653521) (lf 68725718556749) (lf 3408201)) (node (lf 1812127763) (lf 139101174472877) (lf 130307497435301) (lf 3449251)) (node (lf 828750302635278484) (lf 8486430125394151096454) (lf 2023603) (lf 14362632278)) (node (lf 8412490009117514285188) (lf 123709085573321) (lf 3457285) (lf 1597547))) (node (node (lf 4765048839) (lf 1387141674136010772) (lf 15101305037) (lf 3424597)) (node (lf 99516071190675) (lf 1441187618913386528) (lf 1876169) (lf 3539327)) (node (lf 990895282450497676) (lf 1695939) (lf 8389615707) (lf 11274838056)) (node (lf 26940786663433) (lf 5704933395) (lf 3326235) (lf 125358553464916))) (node (node (lf 40134926016521) (lf 136902151184565) (lf 123710025195735) (lf 3408225)) (node (lf 1677910035) (lf 1728707) (lf 2056427) (lf 138548129792016)) (node (lf 12953329817) (lf 14027432077) (lf 1153060609606910172) (lf 116560312827956)) (node (lf 1532067) (lf 120960574963908) (lf 3309867) (lf 16644833376)))) (node (node (node (lf 1335431) (lf 8781505959783715618958) (lf 14967087323) (lf 3375425)) (node (lf 113811198713999) (lf 68723839311925) (lf 1859683) (lf 3309933)) (node (lf 10330320810210796666888) (lf 56630151028807) (lf 1941681) (lf 12080021539)) (node (lf 55528357437477) (lf 16040714439) (lf 17248821441) (lf 138551351017536))) (node (node (lf 11074183301) (lf 434227) (lf 12839492372788973043788) (lf 3539273)) (node (lf 7748434236364146507923) (lf 16980091061) (lf 1612349146651181126) (lf 3391869)) (node (lf 1269787) (lf 1477224663142154308) (lf 1859795) (lf 15302156388)) (node (lf 2751782919) (lf 123709085556937) (lf 3383707) (lf 16913031292))) (node (node (lf 10134610055) (lf 846777897163571348) (lf 16980353229) (lf 3359063)) (node (lf 117110136283283) (lf 141300197695665) (lf 2040009) (lf 98965710602256)) (node (lf 1288081172622131214) (lf 1925339) (lf 8255135803) (lf 117659019165736)) (node (lf 1333091880732508168) (lf 14430150867) (lf 3178789) (lf 16644735060))) (node (node (lf 110510650499207) (lf 106115288604825) (lf 53332690051153) (lf 3514795)) (node (lf 204823) (lf 55530505183301) (lf 13429720636300764741676) (lf 98966247473176)) (node (lf 15101075617) (lf 15906611405) (lf 1153060608667254972) (lf 126455917625396)) (node (lf 7315267629) (lf 120960574849172) (lf 3244337) (lf 15772450916)))) (node (node (node (lf 873787397950718084) (lf 35737416572945) (lf 9224371956933029675162) (lf 3522881)) (node (lf 6493974569610265067656) (lf 12953559227) (lf 55531981545509) (lf 3285391)) (node (lf 1261025489527668744) (lf 98530627489893313900199942) (lf 1007699) (lf 1597475)) (node (lf 55528894341157) (lf 8781650092566125265038) (lf 3227907) (lf 14362001475))) (node (node (lf 1006706695) (lf 417811) (lf 15101305051) (lf 3260747)) (node (lf 46732801122323) (lf 12886466734) (lf 1892581) (lf 3506557)) (node (lf 10805797013) (lf 647245) (lf 16712130791) (lf 1335403)) (node (lf 6912598055) (lf 14027432081) (lf 3277077) (lf 125357748158536))) (node (node (lf 22541666164743) (lf 3422871575) (lf 6510338135) (lf 3490135)) (node (lf 99516071190661) (lf 9445602263833815416992) (lf 1117019166727536808) (lf 116557896908816)) (node (lf 6509830169) (lf 7315529805) (lf 2072701) (lf 11275165736)) (node (lf 483373) (lf 14430134419) (lf 3375401) (lf 126458199326806))) (node (node (lf 110510650499205) (lf 864792845361676440) (lf 1585320401457348640) (lf 3424613)) (node (lf 188435) (lf 55531042086981) (lf 16980484269) (lf 109961363914776)) (node (lf 123708011454609) (lf 5436465223) (lf 210014909087838) (lf 138550545711156)) (node (lf 11879686309) (lf 1540278906820018198) (lf 3473717) (lf 15772467302)))) (node (node (node (lf 2483200005) (lf 11879702673) (lf 68725718605909) (lf 3293509)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 1603336999258325028) (lf 3359091)) (node (lf 101715631349909) (lf 118210990497927) (lf 679987) (lf 13423108168)) (node (lf 99517145063557) (lf 44535388905489) (lf 3326211) (lf 15301640259))) (node (node (lf 1543626759) (lf 33538661720085) (lf 123709890928845) (lf 3211601)) (node (lf 46732801122309) (lf 175926223011888) (lf 1892521) (lf 3408255)) (node (lf 12684894349) (lf 1695949) (lf 17249018041) (lf 16912449571)) (node (lf 1035920284480454790) (lf 8265082710607389065360) (lf 3473689) (lf 16644636744))) (node (node (lf 40133852209157) (lf 20804059158) (lf 794719) (lf 3293533)) (node (lf 14295408773) (lf 680003) (lf 1007723) (lf 126453501706256)) (node (lf 35736342700049) (lf 7315628109) (lf 1711436586065559612) (lf 105565196386356)) (node (lf 1532077) (lf 1531274456545771540) (lf 3522857) (lf 138552827412566))) (node (node (lf 110511187435657) (lf 4094124059) (lf 123710025113761) (lf 3359079)) (node (lf 5838659591) (lf 125908377215173) (lf 7449927727) (lf 125354526933016)) (node (lf 417827) (lf 6375989319) (lf 141304224751841) (lf 116561118134336)) (node (lf 15906218149) (lf 1108007568553951430) (lf 3408183) (lf 2031851))))) (node (node (node (node (lf 1335429) (lf 7449468967) (lf 9076798001593970114710) (lf 3178813)) (node (lf 5301739535) (lf 68723839311931) (lf 9445746397716005126304) (lf 3539303)) (node (lf 1253401) (lf 8412634141899923931268) (lf 16040714415) (lf 138548666662936)) (node (lf 1859747) (lf 14966989007) (lf 17249018081) (lf 12885778496))) (node (node (lf 13221568645) (lf 12953460881) (lf 12839366271999406669900) (lf 3424585)) (node (lf 10134659219) (lf 16980123837) (lf 1062975421309026468) (lf 3187075)) (node (lf 828746454143238280) (lf 1646665) (lf 2056419) (lf 15033172003)) (node (lf 1368103) (lf 14027448521) (lf 3482023) (lf 2031683))) (node (node (lf 9597689991) (lf 103916265447589) (lf 16980386013) (lf 3473749)) (node (lf 117108257235091) (lf 141300197744801) (lf 1876137) (lf 83572547584016)) (node (lf 990895282853150860) (lf 1794255) (lf 8389615675) (lf 13087604776)) (node (lf 26940786647049) (lf 6107619411) (lf 3359007) (lf 126458065109076))) (node (node (lf 40134926082057) (lf 101716973658265) (lf 123710025162959) (lf 3440993)) (node (lf 1677910035) (lf 1859779) (lf 1941613) (lf 10200834072)) (node (lf 15100813465) (lf 14832738501) (lf 1153060609606910140) (lf 117659824472116)) (node (lf 1053944579064430754) (lf 120960574963860) (lf 3326251) (lf 138553498501216)))) (node (node (node (lf 1597575) (lf 1450033) (lf 16846135515) (lf 3408193)) (node (lf 113261375774854) (lf 68723839311917) (lf 6913040483) (lf 3342701)) (node (lf 1261025489527685140) (lf 56630687899719) (lf 2105521) (lf 12080930868)) (node (lf 29139809902597) (lf 13893165199) (lf 3162371) (lf 13422362691))) (node (node (lf 13221666949) (lf 3959857203) (lf 12839492374438441812044) (lf 3162443)) (node (lf 1220629) (lf 16980091053) (lf 1612349146651181094) (lf 3416479)) (node (lf 1270064576834265106) (lf 1477220814650114056) (lf 1859763) (lf 15435874339)) (node (lf 6912548903) (lf 14027432137) (lf 3178761) (lf 116561655005256))) (node (node (lf 13355835527) (lf 828761849185206420) (lf 1826911) (lf 3408215)) (node (lf 10268876933) (lf 7121298999747529801888) (lf 2039977) (lf 105562780467216)) (node (lf 1318945) (lf 1053962173398220994) (lf 16980599003) (lf 123156577386536)) (node (lf 1333091880732491784) (lf 14698586323) (lf 3227941) (lf 138552693194836))) (node (node (lf 92919001325703) (lf 136902151184553) (lf 53332690051105) (lf 3539297)) (node (lf 5838675991) (lf 55531042054213) (lf 13429788191944845393964) (lf 105563317338136)) (node (lf 106113677861009) (lf 14832738445) (lf 210014909087838) (lf 12080472116)) (node (lf 4094009381) (lf 1761367) (lf 3375413) (lf 16644866148)))) (node (node (node (lf 1089541) (lf 11215841098488869093392) (lf 1810525) (lf 3547567)) (node (lf 7674566190327676371080) (lf 139101174472891) (lf 59930162274341) (lf 3309935)) (node (lf 88520954929289) (lf 98531217821735768159698950) (lf 1007667) (lf 1335363)) (node (lf 55528894275589) (lf 1712209) (lf 3252619) (lf 14362894422))) (node (node (lf 1543577607) (lf 12550840499) (lf 139103053766869) (lf 3293515)) (node (lf 29138736029701) (lf 12819316910) (lf 16711999717) (lf 3539325)) (node (lf 14832607387) (lf 745549) (lf 16712130775) (lf 1925283)) (node (lf 6912532487) (lf 15101206729) (lf 3375385) (lf 126457259802696))) (node (node (lf 40133852209159) (lf 20804157478) (lf 6510338135) (lf 3539287)) (node (lf 117108257235077) (lf 1597507) (lf 1925227) (lf 117657408552976)) (node (lf 4362346513) (lf 5436448781) (lf 68726792364093) (lf 15771959336)) (node (lf 483375) (lf 1744981) (lf 3408169) (lf 14362173526))) (node (node (lf 92919001325701) (lf 1116998273120764056) (lf 12986944728738600452128) (lf 3457381)) (node (lf 5838659603) (lf 55531042021381) (lf 9298226494919463764140) (lf 116558433779736)) (node (lf 1335331) (lf 6376005711) (lf 25636487262) (lf 12885450816)) (node (lf 15906250925) (lf 1540282755446259734) (lf 3506485) (lf 16644882534)))) (node (node (node (lf 4630683653) (lf 12953460909) (lf 53332555767885) (lf 3227975)) (node (lf 7674638256168252833928) (lf 12953559221) (lf 1603340847750348836) (lf 3391859)) (node (lf 101715094446217) (lf 127008023109831) (lf 1666398938913718322) (lf 14227767331)) (node (lf 125906229469349) (lf 53331750363153) (lf 3350935) (lf 15302418532))) (node (node (lf 2617368583) (lf 1387141674136125476) (lf 139103322218709) (lf 3342673)) (node (lf 10182836929063844724740) (lf 175926223011872) (lf 16711999689) (lf 3441023)) (node (lf 14832607393) (lf 1679555) (lf 140754200477880) (lf 16912769148)) (node (lf 1384489) (lf 1728595) (lf 3490073) (lf 138551887888456))) (node (node (lf 40134925950981) (lf 170427658059798) (lf 778331) (lf 3342685)) (node (lf 14295670933) (lf 811075) (lf 1941739) (lf 9664552976)) (node (lf 53330676293657) (lf 14027432133) (lf 1711436585126035516) (lf 12080144436)) (node (lf 1925293) (lf 1531270608053633044) (lf 3162411) (lf 125359358771296))) (node (node (lf 110512261243017) (lf 8254890043) (lf 123709890896033) (lf 3408231)) (node (lf 118207768879251) (lf 117111478853765) (lf 7449731119) (lf 126454038577176)) (node (lf 811043) (lf 7449731143) (lf 141304224751809) (lf 117660629778496)) (node (lf 1433647) (lf 999917328870719638) (lf 3424567) (lf 16912449643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15aa402c30f07e1 0x1a9433348078896 0x202e2a185729013 0xf6a406c3c107e5) (w 0x15ca407c5590a2a 0x1abc33948118a2a 0x16b432683f69027 0x115c40ac1130b6e)) (q (w 0x8b405d8240902f 0xa7c131824c9033 0x207635d864c9037 0xcbc1fb881f8c46) (w 0x146c12d4821861e 0x16a434186030962 0xfdc32986550b4e 0x208e18785a7835e))) (q (q (w 0x16dc412c6bb0bf5 0x8b40878259104f 0x202a415c0bb1053 0x1abc356482d88ba) (w 0x1564418c665105f 0x3cc087483388ea 0x13c40178306906b 0x153c2b283e507ce)) (q (w 0xa040994837879e 0x16da41cc141028e 0x20f61f9883b903a 0x20fe2b9851704b1) (w 0x168c2d486bf0c06 0xfca420c6510caa 0x14a41f348438a3a 0x962423c565108b)))) (q (q (q (w 0x212e07d8849845a 0xfca426c6bb0d71 0xf0407d84611082 0xffc2918404909f) (w 0x1016233831907ff 0x214607082ff07d1 0x214e3c582730e85 0x21562d686b90aed)) (q (w 0x215e3e784f10f89 0x21662bf857d0f01 0x21643f3858b0f19 0x216e06c83e690b3) (w 0x214a42ec6af0c1d 0x1aa4318485f84e2 0x217c136875890c3 0x1aec331485390a6))) (q (q (w 0x11e4431c6b910bf 0x16b434e851e90cb 0x99c13587588d3b 0x16b435c857290cf) (w 0x1a942f948698c1a 0x1a0c34d865290d7 0x21be41285ee90db 0x190a438c5190939)) (q (w 0x21d633288738d5e 0xfc4326c85f0c99 0x215642a866290bf 0x184c43bc66d0cd5) (w 0xb0443dc47910f3 0x21f642e85f08583 0x1c1243fc31b0805 0x214c37586ef04de))))) (q (q (q (q (w 0x16a42fb824290a7 0x199423d48818c92 0x15ca441c6430b42 0xbec1f2488590ca) (w 0x1d04139877285f7 0x1aec306486790ce 0x16b430682c2910f 0x222e2b888898d72)) (q (w 0x95c446c8250c19 0x1494126488f8586 0x224e2fd82569123 0x90a44ac3b70915) (w 0x139c2b54897845a 0x13c42b64899882e 0x227629585669137 0xcec2f286610c6d))) (q (q (w 0x14dc29f489f83b2 0x1ef4451c7b11143 0x229e11c824c914b 0xa842b448a9819a) (w 0x7642cf85e69157 0x22b61e683e68bcf 0x1272457c81107e1 0xab42b448b18a36)) (q (w 0x22d62a881e69167 0x202a43dc87b0585 0x11de23b88b790c6 0x22e606880d30ec9) (w 0xb0a45dc44b07cd 0x19ae33585a90c26 0x17c20fac1f503cd 0x1ea400a48bd8d5e)))) (q (q (q (w 0x13cc2b647a98e76 0x22041ef48bf889a 0x19dc34d86469103 0x932460c49d07be) (w 0x1ae2461c0df055a 0x22242bb4887910e 0x220e44183e0918b 0x1c1a463c66d0c91)) (q (w 0x5cc3ae48c98842 0x5cc3be48cb8ed2 0x5cc3bf48cd8f86 0x139c2b648cf8fa2) (w 0x234e35d867c91a3 0x15242b948d58ce2 0x236628b857291af 0xf7a46dc8d50961))) (q (q (w 0x17940ec48dd8a3a 0x237e22388b28bcb 0x4aa470c81107e5 0xb52471c16501a2) (w 0xafa472c165054e 0x21ac35848e7911a 0xafa474c55d10d7 0x23ae2f885a10c1e)) (q (w 0x23be11688ed8482 0x157203ec07d0245 0x17cc2d185430d62 0x23ce2a1855c91e3) (w 0x1aaa475c8eb047d 0x1ae441646ab904a 0x23de30688f58b5a 0x150c2ae86ab04ad)))))) (q (q (q (q (q (w 0x16b435c880a8d57 0x224e2d6889291f3 0x1ab2473c8e704ad 0x1abc2eb485d90ba) (w 0x33c09548fb8be2 0x1764352861091fb 0x24060ad847491ff 0x140419d88610d21)) (q (w 0x1afc32a88ae8d23 0x17fc30185a30b52 0x1942430c45504ae 0x22be35f86518d4a) (w 0x145c28e857307e2 0xb0a430c45510c2 0x1a94313490382b6 0xcc4482c6670c4f))) (q (q (w 0x1a942ff490788f2 0x95c484c6bf0bff 0x3ec12d490b8ae6 0x243e03286c6921b) (w 0x178c488c6a30b29 0x6fc0dd49138002 0x1a942ec41bb8306 0x44888632922b)) (q (w 0x20c42ae49118676 0x245e116823e9063 0x95a48cc5130935 0x8b412b491b8a36) (w 0x247e22e8478923b 0xa6e14d82af03cd 0x15ca157c1910939 0x1174442492190c6)))) (q (q (q (w 0x167c2ce488582b6 0xf6c28c84988b3b 0x167e2d086430ce6 0x1174361887708e1) (w 0x199423a4673905a 0x195633686549247 0x32445349258c06 0x229e0c881c88193)) (q (w 0x16b435c844f1015 0x24a622e890a924f 0x24a2495c45d0ae5 0x64424f49298a86) (w 0x24be43c82be925b 0x217c23a493188ea 0x1e0c177877a90bf 0x57c14688ec9267))) (q (q (w 0x247249ac0bb045a 0x11d249bc5ad0bf6 0x193423a48319062 0x24ee42e855a9273) (w 0x205a49ec92504b5 0x18aa40bc15501de 0x16ac2e0493f8cda 0x250611689288b83)) (q (w 0xf6a4a1c0670661 0x14541ee494585de 0x16a435886490aba 0x16a62f985f70b46) (w 0x16562cb85950001 0x14742d1864507b9 0x16a42ae82410d62 0x168e22e84748b2f))))) (q (q (q (q (w 0xcba2f9c0e304b9 0xbbc3b5464580ce 0xd6c2ac46498ec6 0x176640485d8928f) (w 0x18122eec5ab0bb9 0x202612b86058b56 0x17e244bc0bb112d 0x192c44b85ab8b56)) (q (w 0x244e48981d88bf3 0x16a628b85a90481 0x12622f1c5e303b1 0x18cc19d49498a26) (w 0xf6c28a855c8c67 0x190e2d086430d5a 0x252e459852b04a1 0x25362f886af0b71))) (q (q (w 0x175a4a7c8130c49 0x7e412649519026 0x254e449866283f3 0x18a2415c0ed1055) (w 0x236412b46298d36 0x1ae62d685fb0d72 0x25560af84790cc6 0x51a4abc1551055)) (q (w 0x184416149598102 0x247e0aa891e92b7 0x257603380630d95 0x17ec4afc0ed04b9) (w 0x209c08949618b5a 0x21cc2dc496384ba 0x259e20f83da92cb 0x163e2c8858f0001)))) (q (q (q (w 0x17ba2c8c9610c45 0x1a6c2ed4961903a 0xfd24b4c5bd0bb7 0xf0407988351076) (w 0x20ee49e83f4906b 0x183c2d086ad11e5 0x3c4089493d857e 0x16ee35285ba92d7)) (q (w 0x25be087896d8c22 0xf9a4b8c4551081 0x44a4b9c0af082e 0x19c089497592da) (w 0x25e6076811292ef 0x72a4bdc0b70229 0x17ec12d497d8322 0x145c2ae45ad8b5a))) (q (q (w 0x16842f886ad0482 0xfdc32684788b43 0x17ee033897c8be3 0x11ea326c4550e99) (w 0x1cc04b46ad90f2 0x21e635d85d4812f 0x1e324bfc1630dad 0x38c12d49818b12)) (q (w 0x261602983309307 0xac204bc081012d 0x1fc09542818502 0x261e10a82c48563) (w 0xa5614a82a303cd 0xa8e161888d04b9 0x7224c4c2e907d9 0x25bc162498b8bba))))))) (q (q (q (q (q (q (w 0x26361e683e892df 0x15ca4c7c14f057d 0x146c24d499188c2 0x3b44b149938486) (w 0x265e4b48114932b 0x2666187846107ed 0x10fc29f852307c9 0x26762c588a09337)) (q (w 0xff24cfc46707f9 0x1b4a4d0c3d308ca 0xf7a4d1c06700c2 0x21b41fa49a59266) (w 0x8dc0d2824a934f 0x5b416a49a983ba 0x26b64a7832e9357 0x26be27d84fd113d))) (q (q (w 0xcba4d8c5190961 0x1afc2b8481f903e 0x93a4d9c6810d4a 0x26d606a812b004a) (w 0xfe24dbc4611015 0x1804329825f0a3a 0x12c4341869b04bf 0x97a1fcc30f091e)) (q (w 0x122a12fc0fb08c2 0x19d2329c443075a 0x13343dd46758d4a 0x26e633686788f77) (w 0x1a0a4ddc4e70acd 0x119c24446838d36 0x111424549bd8752 0x12124e0c3b1137f)))) (q (q (q (w 0x19f24e1c465086a 0x1a6c33b467d90f2 0x21e606882528cef 0x20324e2c4470ad1) (w 0x9412948af915e 0x13c42b349c78046 0x272e2c288de9393 0x26da0fac20903e9)) (q (w 0x22be07d8461115e 0x934129823703e9 0x18ac19849cd85aa 0x3641f4462b8cda) (w 0x122a4e8c3cd139f 0x167400049d386c6 0x27560d787f68b3b 0xcca4ebc46507fd))) (q (q (w 0x68c12749d980ca 0x277624784ae93b7 0x4120fcc1f9049d 0x1852082c0050006) (w 0xeec04f46158c2e 0xc3c24784b093bf 0xfa417e81a493c3 0x26e42df49e3849e)) (q (w 0x1a0635286809373 0x1212352c43f07cd 0xa5c0f349e5889e 0x9c1f44297854a) (w 0x148c06b812b054b 0x172e30b85ca93cf 0xb5230bc889136d 0x129a14ec29d043e))))) (q (q (q (q (w 0x137c2b345278a4e 0xb4412689cd0a56 0xbbc3f848898542 0x7ec0d249cd8f7e) (w 0x6f20fdc1810052 0x13942a941838306 0xc961718324837b 0xc12173c2e70921)) (q (w 0xb84183430585c2 0xc261708308860f 0x692248c4df09ed 0x6040fa41a58302) (w 0x13de068881a83eb 0x13b2277c4d909dd 0x5ec0dc44ed89b2 0xc5616d83148373))) (q (q (w 0x66218bc2db062d 0xb6417c419982f2 0x140626d850085f3 0x238a0cdc1790335) (w 0x58c04b455384c6 0x206e0778998812f 0x266a471c0fb04b9 0x7944d449998afa)) (q (w 0x26a60a989949337 0x26ba41bc34b106d 0x166c00049af89b6 0x164e2c980008b37) (w 0x82000c5990001 0x177c0ec40218b4a 0x7662f081d88b33 0xcea2d2c62f0675)))) (q (q (q (w 0x18d419d45df8c62 0x18be31b833a8bc3 0x147a19dc6390675 0x1a8428f46318d3e) (w 0x171e35d85c68a3f 0x82318c6af0c61 0x19b42df40218d36 0x172633685c88b7f)) (q (w 0x16922ccc6a70b31 0x1aa42c945a58d4e 0x76635481d88b27 0x173a2efc6a90bbd) (w 0x1a8c30d45cf8d46 0x187e351861e8c37 0x1782000c6950001 0x19842d845e18d2a))) (q (q (w 0x1876330861c8b63 0x166a31ac6610cb9 0x1984317459b8cc2 0x171630585c48c5f) (w 0x521a2c3450029 0xb8400a42e585ca 0x182e38a801485c3 0x5231bc7a50029)) (q (w 0xb8c00a42d785ae 0xcfe19f801485c7 0x521a5c34b0029 0x1e7c00a46398e8e) (w 0x19863c880148cbb 0x52336c7930029 0x1eb400a46958ef2 0x1a7e3cb80148d37)))))) (q (q (q (q (q (w 0x52350c7a30029 0x1e6c00a46a38de6 0x563b080148d4f 0xd3a009c013069d) (w 0x241a746a98e32 0x3e007834e8013 0xb9a1a7c7370d51 0x5dc30542e7830e)) (q (w 0x182e39a863682ef 0x18e216bc71705ad 0x1cb432e46378e16 0x197638e86608c73) (w 0x1a52330c7210cd9 0x1cfc34d466d8e26 0x1a6e392869e8d2b 0x1a8a34fc7310d41))) (q (q (w 0x1ca435346a18dd2 0x5638780148d47 0x264a353c341106d 0x22c411f46a98322) (w 0x8bc48946af8322 0x940d246bb8462 0x1aba379c24f03f2 0x1ea2357c8bd1026)) (q (w 0x1ff4004800f0026 0x1c5630282588e27 0x8e412747178d8a 0xd6c44f4719833e) (w 0x126c24e84d903da 0x1d8c187876c8e6b 0x1d1e0ce824e8e6f 0xb823b0c3a90901)))) (q (q (q (w 0x3b412c477987a2 0x1e4e20b84748f23 0x92a3cbc2e907d5 0x266c11b879b805a) (w 0x186630c82f88f3f 0x7ee12981fb028d 0x1e8e1e283c31221 0x1e9608a896507c1)) (q (w 0x146412981890939 0x204c1f083db015e 0x237412047ad90e6 0x22d241bc8bd10e6) (w 0x7de2b6856903ee 0x244a2cbc5a90b2d 0x6922d4c1ab0362 0x92c126802d03fa))) (q (q (w 0x22c62b685690a56 0x1e7e11b879f0499 0x235a45ac0e70b29 0x14a420148d788a2) (w 0x25960d789dc9223 0x244a229c45308e9 0x72c12b81930466 0x166430382929327)) (q (w 0x5ec0bc81c88c0f 0x2cc078859c9337 0x27a608a81130172 0x27ae07380b3021d) (w 0x27b602d80550b39 0x11d24f4c9eb13d2 0x114446b89ef90c6 0x39c12c49f18832))))) (q (q (q (q (w 0x6a42f3859d0466 0x7340c9818d035a 0x8d412c49f3839e 0x27b44f949f581ce) (w 0x39408749ed93ea 0x27de20c83da93e7 0x18c2229c41908a5 0x73c0e68255092a)) (q (w 0x20441ee42558226 0x19943318873109a 0x147412c449588ea 0x16dc439882507ba) (w 0x27e6076810f0b72 0x16d24fdc5510ad1 0x30407880018002 0x44c0e789f5003a))) (q (q (w 0x17742e08605022a 0x27f606f83e68b6b 0x28061e689ff8896 0x280e2d286590859) (w 0x15da502c1af0961 0x17744f64a0788ba 0x3841f34a098c0a 0x3c009866c9417)) (q (w 0x145c12b4a0d8012 0x19c1778332941f 0x20403a809e9423 0x24ae2a5892a80eb) (w 0x95a4b5c05512d5 0x3c445a4a1382fa 0x15cc42685b6916b 0x1b142e58148942b)))) (q (q (q (w 0x20fe426883e942f 0x286633786630c0a 0x136426e855b0ffd 0x287605783e69437) (w 0xfac1b5802b060d 0x156250fc0df028e 0xf344fe44dd89ba 0x288e2a3855c9443)) (q (w 0x1f32512c8770b45 0x289e20b84211442 0xf6a514c2050ae1 0x15da515c2dd05b2) (w 0x13e42884a2d840a 0x28c60578114945f 0x13ba2d1c1550b45 0xd54519c5a50d12))) (q (q (w 0x28ca51ac4d903da 0x16642f44a3389b2 0x7c24f45e98432 0x18ee2d2863a946f) (w 0xc6c1fe4a398742 0x7b42774a3b8a72 0x28fe1198256947b 0x137210cc1ff0431)) (q (w 0x5e40e544dd89b2 0x7ac2af4a4182f6 0x288e1438a229487 0x12c2000c0010181) (w 0x8044ee40c18086 0x2e408a4a45840a 0xbd43d14a4780b6 0xbd651583dd07c2)))))))) (q (q (q (q (q (q (q (w 0x28ae1be83810959 0x45408980a10b39 0x3020e3c1c70326 0xd5451e40c18082) (w 0x292e24784989493 0x28da526c12f0295 0xcdc1d04a378326 0x144c2b943a18672)) (q (w 0x179c3474a4f8936 0x15ca528c4d9147a 0xa7c1294a538a96 0x295e101814c94ab) (w 0xfaa52cc35d0931 0x9f40a54a5b879a 0x25ac2ca85e3057e 0x13ac0f5855a84fb))) (q (q (w 0x25264a4855a94bb 0xb8252fc37b08f1 0x19c08a4a618062 0x299614382be94c7) (w 0xcca526c2031499 0x246452e4a67873e 0x6bc0e5491989d6 0x29a627a81a494bb)) (q (w 0x18e2535c01d0395 0x29b60048013001e 0x2982521c1ed1485 0x1e245064a618302) (w 0xd441aa859e941b 0x29be22c85728b3f 0x96a538c54b0ae1 0x4c1714a7381da)))) (q (q (q (w 0xd441aa880e94eb 0x18bc34684ec901f 0x1a6634c850094ef 0x291c4b589eb1225) (w 0x84430a85c114ca 0xddc44f49138426 0x11d42298a23101e 0x192c33786b708f6)) (q (w 0x108410982111226 0x10843358474901f 0x84410985e48cd7 0x24007869a9227) (w 0xcca53cc7d90026 0x2992482c479120a 0x73253dca2310ba 0xafa53ec2c311fe))) (q (q (w 0x6a453e4a7f8c2a 0x18442dd89789503 0x2822541c287057e 0xccc3168a831226) (w 0x1164236862f0676 0x2a0e033841b0846 0x16d43178a651225 0x241436283990c2a)) (q (w 0x28dc0104a858ae6 0xd441ab819300b6 0x27d44b5847b0b2a 0x18142e0867510ee) (w 0x1adc35886b30d6a 0x178c44f84e90ab2 0xcea010c2110426 0x24542ac89ed09d2))))) (q (q (q (q (w 0x183c3088825105e 0x114401082c30c1a 0x8653d854308b2 0x841a8c9ef0ae5) (w 0x1fec39c8543144e 0x1e2c3ed87ef0f4e 0x3340fc89e286af 0xafa359c8510472)) (q (w 0x28c452d46b590d2 0x241433782e90b82 0x1b142b9485188f2 0x27b6529889e93c7) (w 0x27a24f7c3c307b5 0xcec50186c50b82 0x27b6109821113da 0x230c302822b0f21))) (q (q (w 0x106446b87cd0d8a 0x1e9c3fd873913da 0x152c30348c39006 0xafc10882130ae6) (w 0x28c64b6811493db 0xe0c303854b0ae9 0x18544f5827d057e 0x213433785cb0b82)) (q (w 0x8ec10982110cc6 0xe0e3d387fb0e72 0x15d6226843b0e25 0x19bc1c185c1148d) (w 0x291c4f5827c8707 0x1b1430a85c10b96 0x11e41bc837b0aee 0x1ce410882130706)))) (q (q (q (w 0x15aa13ec7a70ff6 0x9f4461437b8aa2 0x200c50087cd083e 0x11e41bc833a84fb) (w 0x184c2dd887713d2 0x9f416188c50c22 0x1e9c3fd8739083e 0x200c50087cd13e2)) (q (w 0x21344f682c284fb 0x11d433786630c2a 0x8ec13c845d04fa 0x1f6c1ab87fb0e72) (w 0x9f63c58107037e 0x27521abc825107d 0x19f40e643838966 0x16f43148332907f))) (q (q (w 0x2756179832e9187 0x6bc24e89510395 0xcbc18b89ed891e 0xe7c0b486e29403) (w 0xf34428829f143e 0x1ef420b84210f9a 0x287e45b847490a3 0x9f43ed845d10a2)) (q (w 0x44a428c7bd00ce 0x15a42a080ed142a 0x28de2c18067082e 0x11cc33785c112f1) (w 0x1a5c2804a4780ce 0x145c04485790b62 0x96401f81af0352 0x2094426814d12be)))))) (q (q (q (q (q (w 0x3b408985b70b8e 0x291c1cf8399007f 0x200c150845d146e 0x9f43de806710a2) (w 0x25942738a2e8113 0x2146412825c8b63 0x123c4b2837f0961 0x18144af4a2f835e)) (q (w 0x287a523c687146f 0x296e2c18803144e 0x156251dc3cd1475 0x198c41788d30b62) (w 0x150c51384750cca 0x289e4ff88028b63 0x16c62d884bb0fed 0x79c389808d0139))) (q (q (w 0x13cc2a8854f02d2 0x105c2b6856909ea 0x29ee11387fd0e76 0x28bc25886210629) (w 0x198c2e088d313d2 0x2a1e0d7848f0cde 0xc542cf867f0961 0xe84310848f1472)) (q (w 0x291c51743158c7e 0x21cc17a43a1835e 0x16744f480b30b72 0x2a1c23983a1062a) (w 0x12ec3fb81af14f6 0x296c2d888030542 0x6bc4ca42f58f9a 0xe8625d87f7062b)))) (q (q (q (w 0x1f6a239c33d08d1 0x16c4513459f94b6 0x89c3ed83cd0b3e 0x1fec39c82f50772) (w 0x117419387ef0f4e 0x15402d80530fb6 0x1b8c1dc827d044e 0x1c4a13ec08900c2)) (q (w 0xe8217ac3a7075e 0x20b2044c08904fa 0xe864af827d9212 0x19aa044c1550111) (w 0xd9c18343a7901e 0x3341d7c3e707d2 0x15442b343b9800a 0x1441dc81028b3f))) (q (q (w 0x14dc1e6840107fa 0xb0c0e2895e8b63 0x28e20e2c6150c0a 0x11e4503841f06f2) (w 0x71433786c508ea 0x1ee4030845d13e2 0x287a31fc0670f1e 0x209c4fa466b8042)) (q (w 0x16c431f87ae901f 0x16c60338089020e 0x18fe41681c50d89 0xf3431f89ff0f7d) (w 0x105c459463f80ce 0x1b1423a85730a82 0x1efc2bd81c50cde 0x1c6c31f87af074e))))) (q (q (q (q (w 0x113c033878f0f72 0x19c3bd80890b62 0xe9e51882c2838b 0x100a2d8c009060d) (w 0xd9c2d8463f8206 0x1a1a4f4c3e707d2 0x296e12b8a278c0a 0x18ba49dc93b057d)) (q (w 0x8253dc45908a2 0x71c0e540219506 0x17042ee8a0912d6 0x25ae1088a80838f) (w 0x282622c84510c65 0x17042ee891304a9 0x1b1435e851d0466 0x18cc2a488d71216))) (q (q (w 0x166c50489550732 0x39c17982ed116a 0x264a12ac96301e2 0x16d430285dd0426) (w 0x25ac1cd83330c5a 0x9544b180f101ce 0x64c3168a008b6b 0xcec30f88b5038e)) (q (w 0x116422885b51412 0x71e12a896301e2 0x204c24e818d1325 0x1af428d86050bba) (w 0x16d62b9890b0d8a 0x239c44781eb113d 0x16d428b854b0a92 0x71c4aa83990736)))) (q (q (q (w 0x258c07380f104aa 0x203c08941c792d6 0x1f1a2dac8b50b2a 0x8cc485480f8972) (w 0x297c0a6488f8a96 0x16dc2dd85c70cce 0x256a4aac0ed0226 0x44c01f85bb042a)) (q (w 0xfe22e80ed12aa 0x28424aac3c313ed 0x204c31484991492 0x8cc12b85fd0c02) (w 0x64c2da868b0bc6 0x3c4177848f13da 0x224c2ea499392c6 0x178c0e6823313ef))) (q (q (w 0x64c2da818d1326 0x258c07882ef13da 0x23fe47f82ba8b6b 0x5fc52089510939) (w 0x12e43c2495182f2 0x22401f8995035e 0x1b142bb403f838a 0x15ec15688be838b)) (q (w 0x6bc41f84b09327 0x25a4089483f891e 0x2282500c1cd12d3 0xfc1328a498b12) (w 0x86c0f3403f8112 0xe7c482421f843e 0x6140c0824a94bf 0x101e18584069503))))))) (q (q (q (q (q (q (w 0x2a02541c22705a9 0x55401f4a87853e 0xc6418e8a74807f 0x1834412825894eb) (w 0x217642e82c49513 0x11e24adc5bb12b5 0x100c22780e31432 0x21d41f04a8b87fa)) (q (w 0x2a360d783a090eb 0x29f2173c4e305cd 0x17640e644e3835e 0x2a3e22e88c48bb3) (w 0xfa2548c1af0545 0x1e6c1264a93819a 0x2a560d781c88f37 0xfc54bc4cd0111))) (q (q (w 0x26ee14189ba807f 0x15ba54cc3d505c9 0x14fa2b7c47510c6 0x20c0a348638b12) (w 0x19c0108a849537 0x106c21184210a86 0x71a010c15f0cd6 0x6bc12a80210b6a)) (q (w 0x8ec25c87d512d6 0x1f5c3ca87230112 0x1f4c3d8806702be 0x8654b803f0efe) (w 0xfc25c8a8d0fa9 0x29a412541c78112 0x148429285670f36 0x71c3ee82a10a7e)))) (q (q (q (w 0x99401f81bf0b12 0xc5a01fc0890042 0x18c53340898c42 0xcb41be8478838f) (w 0x13a424c42558732 0xda4183437d85da 0x19ae51584788b6b 0x95a4b5c0ed0299)) (q (w 0x6dc12d4a2b836a 0xde41ba84ac94cf 0x11e2335c66b095b 0x7c40cc4a6988b6) (w 0x2a5e146855a950b 0x14fa54ec3a50911 0x78415a4a9f8afa 0x35409541e18566))) (q (q (w 0x161444442b380f2 0x22262c08564856b 0x4aa550c43f07d9 0x12c19246f38de6) (w 0x2a9618789069547 0x2a9e331881d07e5 0x11d2554c51507e5 0x139c24c4aa7954e)) (q (w 0x2ab628a88309557 0x14fa557c0730255 0x15ec29f4ab18afe 0x17c618785f09567) (w 0x100c200838b0649 0x49a55ac53707aa 0x69255bc05301c6 0x4aa55cc0310946))))) (q (q (q (q (w 0x69255dc1250092 0x2afe1278abd83f2 0x12c24d8c9b11009 0xba41f2486d90da) (w 0x2b0e1e683e49583 0x2ae2562c7ad0c49 0x10fc2b641f983f2 0x36e06d89da9573)) (q (w 0xb124edc48f0935 0xfd2521c28f1486 0x8b41204ac781e6 0x2b2e314832e9593) (w 0xbe1f2802f07cd 0x2b3630086830961 0x2982567c5870909 0x2986129824d0472))) (q (q (w 0x1202568c15f021d 0xbfc1f64ad3876e 0xeec2434ad581ba 0x21441c4ad78b02) (w 0x2b6629c8402810b 0x4aa56dc2a70ad9 0x1fc0934add82ca 0x21fe29c887e95bf)) (q (w 0x2b8616f82db1409 0x67e0cf826104a5 0x19ea17ec2fd07d1 0x117443d498b9316) (w 0x2b8e2be88de90f7 0x19ea572c3ab0911 0xe2c2014ae78b56 0x14dc2004ae98802)))) (q (q (q (w 0x3b450c847495d7 0x9ac1264aed82be 0x1a742f7824095df 0x2bc611687908d3b) (w 0x17f2579c2711141 0x175c0e74af58c62 0xf9c1b383e895ef 0x2bee35b88f295f3)) (q (w 0xafa57ec28d1279 0x8541614a899512 0x2c060d7891c95ff 0x2c0e342893f0c89) (w 0xb0a582c4b90f41 0x18145784b0782a6 0x2c2e0b684869613 0x291e57081af148d))) (q (q (w 0x1461fe80510801 0x234c582cae11609 0x2c36033832f0c46 0x1212587c4cf0e89) (w 0xc841ff4b11888a 0x14dc1e680508643 0x17262e486029627 0x2c5607687910292)) (q (w 0x2c5e42384a11541 0x2c6627884f3060d 0x218258dc0630225 0x2bc1204b1d835e) (w 0x2c8606988ba963f 0x14a42b44b23879a 0x14842948050964b 0x5242e48258964f)))))) (q (q (q (q (q (w 0x274e4e9856c9653 0x122a595c153057d 0xf540564b2d82ce 0x2cbe07f80c50472) (w 0x167a43fc3cd10fd 0x404190459f89e2 0x48a598c4670643 0x14a42b24b3380a6)) (q (w 0x2cd61af836307ca 0x120259bc4cf04e9 0x3cc4244b39888a 0x1d1452386f09677) (w 0xaba523c26904d6 0x1e743a28ae111aa 0x291c3af84c3099e 0x12e43d082df05b2))) (q (q (w 0x97c3ca4a478f4e 0x2b840d786831142 0x1e8452384cf0e8a 0x161c3d382db0972) (w 0x189c308425f8f4e 0x2b8613988a0948f 0x71259ec28d047d 0x34409241c58c0a)) (q (w 0x21964328576967f 0xb6c45088610f29 0x1e840d7825f0f32 0xabc3af826b0972) (w 0xb7c582867f1026 0x130c3ce84cf0e8a 0x20b43d542df85b2 0x1a0c36082df0af6)))) (q (q (q (w 0x1e642678745160a 0x34c456425f84be 0xed4041809e85bf 0x1e76156889a8d83) (w 0x1bc416c82db1619 0x2c3c266878f04be 0x112c1f2425f8f4e 0x1e3e0df84d48de3)) (q (w 0x22b2430c32507f9 0xd042394b0581b2 0x2c361e9840088e7 0x11a2587c0710251) (w 0x10fc1f24b41881a 0x2d1606c824e9687 0x19825a3c28d057d 0x1f2c00780090026))) (q (q (w 0x10041918a989693 0x242a54cc53907fe 0x150c47386ab08de 0xc3c0e1832e8d57) (w 0x102419d41c393c2 0x160c2b64b4b86ba 0xa6c1bd4b4d854e 0x2f42ce437b83ce)) (q (w 0x10843214b4f816a 0x3c00986a096a3 0x9625a9c7030012 0x20940798b559086) (w 0x1aec1204b57903a 0x2d66148855c8d77 0x238217dc43d05f5 0x19545adc6c508aa))))) (q (q (q (q (w 0x2cf25aec6030c0a 0x203259ec17902fa 0x2d7e07d86030caa 0x205a4d3c9a70961) (w 0xe9a40bc067061e 0x2621d3c061042a 0x12c209cc09d0272 0x2d860bf817b061e)) (q (w 0xba417789cf0e3d 0x204c318849d077e 0x2d8e0bf817902fa 0x12723a3c0e10e8d) (w 0x5fc0bc8b6585de 0x2da6273849a96cf 0x2761dd81710139 0x1ce45b5c57d1141))) (q (q (w 0x2db4135873896db 0x2dbe266871a96db 0x1cbc52d8b6196c2 0x5f40bd8a9f0a6a) (w 0x93a52dcb6d0e46 0x296c39c4a9f8a62 0x5f40bd89f694b7 0x3c009817696db)) (q (w 0xe4c1b7840d0012 0x27404f84890916 0x85436481710776 0x29044cd8053041e) (w 0x1c442c0873316da 0x296c13382630e12 0x5de2be8738813b 0x284a1b7c4cd0e71)))) (q (q (q (w 0x19c0e585d5104a 0x5e40bd836f0e36 0x26621b7c09d0dce 0xf0424e871f05d2) (w 0x1a144098655158e 0x1c8c4f0830f0cfe 0x228438d872b0e5e 0x9a426984cb0982)) (q (w 0x5dc39c836f0e12 0x5e40bd809d0dce 0x2d84397409d82fe 0x243430086830972) (w 0x1c8a0bbc17d02f6 0x821b7c1771142 0x9ac13286e70986 0x133c384817706de))) (q (q (w 0xbf2010c09d0e4e 0x8439c409d879a 0x842bd87388043 0xbf613588a08043) (w 0xdbe0be817b1125 0x17540e5806716dd 0x1c240bc817b06de 0xdbe13586e704d2)) (q (w 0x1b9a364c9090ae1 0x1cac38d803f16c6 0x133c26184cd0e12 0x8439e854307de) (w 0x5ec0be82570bfa 0x1cce2c388a08043 0x861b780210e4e 0x1ce401081770e45))))))))) (q (q (q (q (q (q (q (q (w 0xdbe1cf847a8043 0x2342359c3d10d65 0x24dc2f747278506 0x243622585689127) (w 0x2bc4c449378506 0x10fc59286a49313 0x5de0bb87389333 0x18c24cdc3870915)) (q (w 0xd4c2164a138a92 0x296e302891c9483 0x1cac38d8b670cf6 0x1c340bd84c3099a) (w 0xa343554b618042 0x127419484b08d57 0x234c2ed86770396 0x5e40bd85ef0bea))) (q (q (w 0x2bc45d417b82fe 0x5ec59e82430e7a 0x12e4395871b0e5e 0x5e40be84c3099a) (w 0x1c7c1e680210e1a 0x5fe0bb872316c2 0x5fe0bf84cf0e11 0x90c17480af07d1)) (q (w 0x1cbc033817b12a2 0x12e4373872b0e36 0xf3457984c3099a 0x133c3848b610e3e) (w 0x5f40bf87110b12 0x1c8c010870d02f2 0x9c4558402182ee 0x86010873882ef)))) (q (q (q (w 0x12220bcc44313a5 0x1a920bdc1710776 0xa9c45f417d879a 0x1b9e14182d482ff) (w 0xf345754709841e 0x5fe2c1817e8e1b 0x2d2a388c3611669 0x10dc353471b89b2)) (q (w 0x1a9e00886b2886f 0x2ad2359c15312d5 0x56c547471f8016 0x1cae0a98b148e47) (w 0x24621d3c15d074d 0xf441dc472f83d2 0x106420f833a8773 0x1cf624782ae8e73))) (q (q (w 0x22ca3cec4470f39 0x246622580df108a 0x243e4d1890f0de9 0x7224a8c1af14b5) (w 0x25ae0d78a4513ee 0x7c06080a10b35 0x2094121849d04b6 0x175c2ea88bd1026)) (q (w 0x644247825f045a 0x147a050c021035e 0x166c17c8545078a 0x6c194835b147a) (w 0x19ec24e849b0e6a 0x72c0e4803b12a2 0x166430e86890142 0x12c4517825f0bca))))) (q (q (q (q (w 0x8b44b5848f035e 0x844b284db0322 0x15341e5851e8a8b 0xbe43d1851e8797) (w 0x18cc519861b0a8e 0x186217cc02106b6 0xf2c28f858f0786 0x7b42a282f90a9a)) (q (w 0x127424d832906b6 0x28bc12f89510cf6 0xec0e4896509b6 0x123c0d784b10396) (w 0x65c12142f98042 0x6c402a81ca8653 0x153c21d88b280ab 0xc441a987a28797))) (q (q (w 0x12c450889a507c2 0x234c49f88c7015e 0x64c33886791296 0x6bc4f684990312) (w 0x139c3bb8787091e 0x19c3c189330ada 0x13343c280210ef6 0x9ac3a186ef0972)) (q (w 0x15ec44d837304d2 0x147c26788b08a3f 0x15ec44d89190efa 0xfc377451f855a) (w 0x6bc4f0877f05fa 0x1eb433f87830e86 0x1e143c1877b1266 0x133c25c84c3099a)))) (q (q (q (w 0x1dea2a6c2ad0af6 0x13343c2803f102e 0x1d0c37784b90986 0x1df42a6826904d6) (w 0x105c223844b0f02 0x264c1e58a0d0a3e 0x70c24e451f8af6 0x191c46986290cee)) (q (w 0x123c1e089450c82 0x15361b4856c8387 0x14944e781f91689 0x9ac06c853f0a46) (w 0xf2407483f483f3 0x90c573849c81d3 0x186613d825687eb 0xc1a30dc91b095d))) (q (q (w 0x29b230ec0310946 0xaac2b647358fda 0x5b424542ab89ea 0x16341db84410eef) (w 0x2784513825a8f0f 0x3dc11a825a902f 0x10944a383da9237 0x2fa499c82f10e6)) (q (w 0x2fe010858f0b66 0x2aba0cdc1e90335 0x31409245b381aa 0x2af45a2494781fe) (w 0x67452a49a381b2 0x19ca0cec26301b2 0x118447049a5873e 0x154a4fbc0fb13a7)))))) (q (q (q (q (q (w 0x2be41f4830700fe 0x3640cf824d0a62 0x1fe0ce829f04c6 0x12120cec22d0d55) (w 0xa3c2ae46ab9336 0x33438c83b89337 0x12402583fe819b 0x14e418d89a08093)) (q (w 0xecc1d580088097 0xee60a981128637 0xd4c23a471981de 0x844d74a0d88f2) (w 0x16a601085a8935f 0x164a2c7c0210b1d 0x843d145938042 0x1676010859c8f47))) (q (q (w 0x166a2cac0210b29 0x842f2459b8042 0x179e01085e68bcb 0x16622f1c0210bc5) (w 0x840ec45998042 0x227e010889e83b3 0x17a2489c0211225 0x8430345e98042)) (q (w 0x601080008c0f 0x22d2517c02114a1 0x8435d48b58042 0x860108b4e8d77) (w 0x2aca522c0cb0c6d 0x15ec3e74a518a6e 0x30c06787a894ab 0x23640ad88ec94db)))) (q (q (q (w 0x174c0dc4a8f88ba 0x178432d45d38b36 0xf40a54aaf9482 0x2d4010812f0292) (w 0x16942e286591482 0x11e450683790676 0x18342e384db08ea 0x179201ec61310ee)) (q (w 0x97c01e41498b36 0x15cc2a58a8f057e 0x15dc0ad880b11ae 0x6443a6403d88ba) (w 0xe7c37243798fa6 0x29fc3624a0d8f7e 0x51201ec15b007a 0x1401680290266))) (q (q (w 0x1a42c785ae8053 0x17942e18a4c80d3 0xcea099c59b0b2a 0xa544d541458b3a) (w 0xb4e0b482d2852b 0x6d427e86c91239 0xd9e1b3854c8b5f 0x1cf22a6c1910485)) (q (w 0x5cc24545c38cee 0x26ae4d684988d93 0x26b608080490245 0x109e2d28659084d) (w 0x169654c832507fd 0x240232cc2eb0289 0x35c1f64a418842 0x146c1574a4d85fe))))) (q (q (q (q (w 0x2a3e223856c94ff 0x159a54cc2270dc1 0x73a272c4df09ca 0x13944004ab58322) (w 0x3dc07e8144957b 0x2bae0d7895e828b 0x15c4405845f135d 0x2cd60d781cc962b)) (q (w 0x44259ec4c30ff9 0x2cf43f64b458176 0x2c4c1e68860967b 0x209458048618a6e) (w 0x3441274b4b8baa 0x7cc14485e4969f 0x8fc24d80a112d6 0x175445e881311a6))) (q (q (w 0x20040c881c90bae 0x13943b881af045a 0x83c16682c904ca 0x1d5c59e848f09ae) (w 0xb262bf84e48143 0x64454a8b4b0ead 0xb363ab8b3d041e 0x29e226bc98b0935)) (q (w 0xd0c1a4834d1492 0x70a050c7fd0142 0x149427b41c385de 0x25ae2c484e58a7e) (w 0x1eec1878067107d 0xd241a1896b16a6 0x83c3ab80a1069a 0x21442ea496b967a)))) (q (q (q (w 0x6bc0798061039a 0x25ae4b587fc90a3 0x722164c2a70591 0x7260c881af1696) (w 0x83c4b5898b8ee2 0x2a624b5c757167a 0x1dc41318b5310a2 0x1d5c050896b059a)) (q (w 0xd341a48343041e 0x12e43fa40a18446 0x181459d40a18142 0x28605087fc859b) (w 0x1c52428c0f707e5 0x25c41fb471581c6 0xa3455e496b88aa 0x12e43fe4a958506))) (q (q (w 0x2af60ad87889533 0xba59ec3cd1685 0x126a5b0c43f079a 0x179a0f7c1ef03e6) (w 0x20125b1c2850516 0x204640e884d1022 0x1c6a43ec87d0579 0x8c42d4471b8042)) (q (w 0x19c53e4b67845e 0x11545524b6d82be 0x2dbe177873c954b 0x95a4d8c30f1361) (w 0x9ac3814b71835e 0x72441f877100ce 0x1d5c54c87f5041e 0x1eec18784c30fda))))))) (q (q (q (q (q (q (w 0x4a25b9ca990fea 0x1c0c30281710be6 0x278402980670d0e 0x83c5b981af107e) (w 0x130c3f682290eae 0x2840ef87bb061e 0x28654c87f503c6 0xc3c0508b1d0fc5)) (q (w 0x1eec3ab8a990fea 0x83c17e898a8143 0x1fb43ab8a990fea 0x2843ec850f0986) (w 0x17544128aea8143 0x1c0c03381af039a 0x83c3ab87bb0142 0x1ff42678a990fea))) (q (q (w 0x100c55181228143 0x207446989b083bf 0x8a62918b2083c7 0x25c442187170aed) (w 0xf24c5c45501e6 0x12ac48549b1851a 0x11544b8896b1086 0x188a4b5c0f31316)) (q (w 0x1d5c1cb894311f2 0x1eec2678511061e 0x115405084df09c2 0x1cf44a8867a91f3) (w 0x188c4c281289317 0x1c0c0f180e302de 0xef447c81af1046 0x13341878757072e)))) (q (q (q (w 0x13843dd84cf0a22 0x28426f83490686 0x1fd429d82c91002 0x1f6422a846b0a6a) (w 0x1a12164c8630a6e 0x1b8425880650c56 0x1d5c1cb83bb035e 0x1eec2678511061e)) (q (w 0x123c05084df09c2 0x1fd43ec82c90fc6 0x218c29a853b0a6e 0xd2423488608593) (w 0x130c3f64343869a 0x2ec41b42c98592 0x12644a7832c8693 0xef62678756869b))) (q (q (w 0x1f6429dc30f163a 0x18ae25c87f50f76 0x1b840328215107d 0xc3c31587e30776) (w 0xef416487890fb2 0x1fb425c87f50f76 0x137c27085110986 0x4921dec8a10142)) (q (w 0x14ec3dd462b81a6 0x161c3f184b90fea 0x13341a1453b877a 0x1f641de84b90b0e) (w 0x1eb43b843438a76 0x11d4141828d0cca 0x2af229dc4211062 0xef42c387e30592))))) (q (q (q (q (w 0x1f2c177853a8fb3 0x1fb43dd87890686 0x15ec40085430986 0xef42c387e308ba) (w 0x692164c7d90592 0x210c38b40298052 0x3cc40588410687 0x14ee437823e877b)) (q (w 0x25f238bc191047d 0x9943b881af1696 0x2a5401e47cb8592 0x57c552803f0ee2) (w 0x14f42708511072e 0x1e2405084df0592 0x1fb438180670f96 0x1d5c25c87f50986))) (q (q (w 0x138a3ecc7bb099e 0xeec370821502ba 0x1f2c3c487d90fc6 0x1d5c3fa87ed00ce) (w 0x133c25c84c30a22 0x28426f84e10f76 0x28638182c90a7a 0x14ea027c04f0649)) (q (w 0x1fd43f68b010322 0x9cc3ab84b90986 0x9c43c4853d152a 0x2841358771045a) (w 0xbbc1ef40a18592 0x137e22083ec8593 0x1262270c8b50bc5 0x8fa29dc49d150a)))) (q (q (q (w 0xbbc41b453d845e 0x10744f746e18176 0x1664344470385de 0x1dc62cd89128eaf) (w 0x1e260c68213039d 0x127231dc63b0745 0x11ea3ddc19305ee 0x1f2e1cd82ed14b2)) (q (w 0x17402b85930bd5 0x19c1994217842e 0x178c0d685948b27 0x151c144855a8bd7) (w 0x1f8e0af8b468fb3 0x10ae2f0865b0855 0x15922f0c41f08f5 0x7642e8465b8896))) (q (q (w 0x2843fe41b98372 0x7661dd85108143 0x2d522e8c513095d 0xafa3f6c45701f6) (w 0x8fa3fac61502b6 0x16ac15e891d0382 0x18aa3fec6150c0a 0xbbc438462b82ca)) (q (w 0x2bfa411c9451003 0x2f42ca483782c2 0x218e07e859c9087 0x156a438c58111bd) (w 0x16043ce48df89d6 0x2cd40cd81ca8f3b 0x65412248f9835e 0xa3c46f494f8516)))))) (q (q (q (q (q (w 0x261611985e491bf 0x7ea4f7c0710d29 0x59413180d1053e 0xb3e0b282ce94b3) (w 0x18ca535c01914d5 0x59c44a4a858a92 0x109420e8632952b 0x14f6144853c9533)) (q (w 0x2a52551c26304a5 0xa2c15e4a95888e 0x79e05081e6954b 0x7d214dc0a10535) (w 0x28414b41f58142 0x260508008852f 0x3a0fbc0a103ed 0x284009400f8142))) (q (q (w 0x27a605089e88027 0x87a2d8c0a10b61 0x28453a421f8142 0xdee050837a94eb) (w 0xa5218dc0a10635 0x97c05f40a18142 0xa560048014817f 0x1a7a55ec0130d29)) (q (w 0x2cd60048013001e 0x4c14ac00f0529 0x24009863696ab 0x157e146855e96e7) (w 0x2af6004800f1579 0x2dd6142828b0bc9 0x15b25bbc48f0939 0x3c5b94b798536)))) (q (q (q (w 0x1966178865896e7 0x2dee05980b90b39 0xfc2514ca290579 0x1b3a40fc30f103e) (w 0x15f44e24b7d82b2 0x2dfe21a8712938b 0x2b1a1b7c16106dd 0x56c553486d90da)) (q (w 0x122a553c0fb08ae 0x2e0e2c08b818776 0x2e1622a89711019 0x207a43cc2ad10f1) (w 0x1bc34a481f889e 0xab44484b8780ee 0x2dec19d489181a2 0x2e2e2fe82589713))) (q (q (w 0x4a5c6ca2713b9 0x1d725c7c435088a 0x81c2b84b91854e 0x256e4ad81129727) (w 0x44a5cac44f0779 0x231c4a248c39186 0x2dfe2228b7e972f 0xa5621a8b8f0529)) (q (w 0x2e66219844316a9 0x2cea5cdc0570221 0x1c4a5cec81910de 0x125c2af4b9f875a) (w 0x22f44178b51047e 0x125e1168421051a 0x227a2afc9b313b9 0x13b24eec425083a))))) (q (q (q (q (w 0xec424547578eae 0x28c651882be9743 0x43a5d1c44516a5 0x53c16a4ba582a6) (w 0x2ea603a86e2974f 0x1c4a509ca130d79 0x121a5d5c4330886 0x3bc5d24bad888e)) (q (w 0x2ebe46982f8974b 0x90c1fa85ef05ee 0x8b40c8848f1696 0x2ec65a581cc85ef) (w 0x2c020fbc20903ed 0xe7c4ec42098bfa 0x12e426187e89767 0x19c42ee8bae976b))) (q (q (w 0x123c0c8849b0cf6 0x209451f4baf845a 0x2ede28d88c0947f 0x1aa216cc2d90cb1) (w 0xa232cc2450e4e 0x252c2b6855103fa 0x7f62a785688053 0x1d8a354c94d0221)) (q (w 0x147c3ae494b899a 0x2eee03887a89773 0xbe25dec66508e1 0x204c2ed86830f76) (w 0x64424785fd0c02 0x15044854bbf845a 0x24007865c9783 0x167c10f4bc38026)))) (q (q (q (w 0x2f1627a81e68b3f 0x1ef25e3c10704e9 0x2eea5e4c4b90976 0x2efc5804bbb80f2) (w 0x21be4378b009797 0xafc5e6c88711b1 0x3ec5c24bcf91ce 0x11845af88e2970b)) (q (w 0x153c21d856a96bf 0x2f461878b1c8877 0xfca5e9c59b16e9 0x2d5c2db43f3924a) (w 0x62e0c5823e924b 0x23b24acc0cf12b1 0x23641204b57979a 0x1834307884d117a))) (q (q (w 0x1640e64bcd857a 0x2f5e03587a897ab 0x1e8a54ac5811529 0x7b451747a385ba) (w 0xbe60c882f8945f 0xc1a064c2ad0191 0xda4250802f099a 0x10fc2b2852307ca)) (q (w 0xda62be853f0a42 0x2f124f2c14f13c9 0xa6c2b4856d0aa2 0x57403181148537) (w 0x234c2ed82f88aa3 0x212e484884a978b 0x16da5ecc1530e09 0x63c12145ad8b5a)))))))) (q (q (q (q (q (q (q (w 0x2f6e5368124831f 0x20ea5abcb57057d 0x21b6079886d0a36 0x256e030815d12b5) (w 0x181a5eecbcb0fbd 0x1cc0914bdf94a6 0xa61e5802897c3 0x118407d83f311c5)) (q (w 0x111c01488b287e7 0x28aa014c581055a 0x2f4a0e2c4fd038a 0x27ec0f348b3817a) (w 0x3bc41e49fb855a 0xa1451740ef974a 0x22f44098658907b 0x65c35d46598322))) (q (q (w 0x227a35dc94f048a 0x112c56d494f8422 0xb601683ec945f 0x1c006844b0cc1) (w 0x7dc16a4adb8022 0x2dd435d41f785a2 0x2f8e1af830697a7 0x52120c22f0481)) (q (w 0x18144f14be58196 0x2f9e3298b5293c7 0x73a56bc16b15ad 0x4c1704be9842a) (w 0xc0c180834f001e 0x4c17283ea8603 0xd3c00780090b62 0xb6c16e83f08b63)))) (q (q (q (w 0x7de0b681f685bb 0x1b14301865513a5 0x1dcc07988490c0a 0x21043028b5a87e3) (w 0x274e22a80f31676 0x7de153858503ed 0xa9c22588450ad1 0x7de22381f69677)) (q (w 0x27de32a86c513ed 0x2c6a5adcb5d1091 0x12e41f84b1b82ba 0xf2442843f18e0a) (w 0x2d7628e823e90a3 0x24721f8c4b907e1 0xb845a14beb8352 0x24009834f05ca))) (q (q (w 0x1aac21b83b1001e 0x160421f88950916 0x1e5a5f7c16717db 0x1e5e32c86af015e) (w 0x262635789890489 0x2d0a34cc5e70d31 0x23ec1224bf1860e 0x111c3558b4891f7)) (q (w 0x1c5a5f9c28302f2 0x59c5f9487d90fa 0x2fd6116871697e7 0x1d722a2c8d30a89) (w 0x14425fbc27104d6 0x20743f64387870e 0x18c3de47ed904a 0xf1c19d4bf98dc6))))) (q (q (q (q (w 0x76c0ee82b697f7 0x8d4051872a83bb 0x2ff62f7854c8147 0x159401785b507c9) (w 0x8a6114817697ff 0x17742d58a6b0a99 0x6445d789db0cf6 0x2432535c1af045a)) (q (w 0x2ebe290890d854e 0x1c5a600c2010bd1 0x26ee1168a6b1376 0x19f64f0867d12f9) (w 0x3cc1fb82cd0cad 0x148c5ff42cd861e 0x146456646578a42 0x147441dc83b04b6))) (q (q (w 0x5cc5f6486d90da 0xfac174892c959b 0x2dca1f5c52909ce 0x122c35584370762) (w 0x222244ac43f112a 0x1c5c294851b16d2 0x644409843f0f2e 0x2ae41f585688f2f)) (q (w 0x196405787970506 0xf921f5c813087e 0x2b9c12247978a52 0xfae45e83ea95cf) (w 0x5c40a789870dc5 0x6bc4f04b6997da 0x9740d3838297ff 0x2094240838b01f6)))) (q (q (q (w 0x1c4c30683a90a0e 0xf3c14184f316d2 0x266442385230a5a 0x27ec3ac80d910b6) (w 0xaae21f82ab0e76 0xe0e0c982f30939 0x10dc42384f30b61 0x10fc0178bf08717)) (q (w 0x266611981488a0f 0x6bc18780f310d9 0xe961d2848090db 0x2c7a4fdc86d0f79) (w 0x8b440b4b1f8506 0x5dc37a86ed01f6 0xfac33f8bfe96d3 0x6bc5b4875d0ef6))) (q (q (w 0x1e125b4c36910a6 0x147a5f8c6ff159a 0x12e45f88b6904ca 0x147e21f865706d2) (w 0x15a427985290a0d 0x10fc15386579572 0x2fc62948b4296d3 0xae41b48bef04e9)) (q (w 0x16ac49b82449807 0x276c283867b0a52 0x30160c884e709e6 0xf942fa82e90b85) (w 0xa0c29486bb0b87 0x1b2a35dcab91112 0xac1c980630132 0x16d424089ab004e)))))) (q (q (q (q (q (w 0xea4273850d05d2 0x10fc1c588471542 0x113c07749ab8e92 0x142c2838481077e) (w 0x2ae2077c43f09e6 0x26ac05780ef0276 0x123c44a8749061e 0x1b4436f85a881df)) (q (w 0x72c1178231042a 0x243c11f8789039e 0xe4c33d80990b56 0x5c013802b0506) (w 0x16d42b4848113b6 0x14a41d484e70a1a 0x1a941c588471542 0xfac2eb8191087e))) (q (q (w 0x14a42e182448133 0x301455c88890506 0x3bc0c88099015e 0x1c62077c107087e) (w 0x1d4c03383eb0b72 0x3be25c80ef0f6e 0xea4174881f0901 0x1a941c58aa1077e)) (q (w 0xefc4024231887e 0xba42408b43089e 0x18a44a1832f072e 0x4542db85bd103a) (w 0x54c0338231015e 0x2da43c18bef0dfa 0x1ed421f8bb5061e 0x10fc58b42458ea2)))) (q (q (q (w 0x15a42508bf08717 0xb92283c43f1572 0x24945d2450d869e 0x1b4605781108b87) (w 0x1c5a36fc86f1375 0xb0a38cc753126e 0x1945f4481d8422 0x222615088b0903f)) (q (w 0x3ec420834311c1 0x210610e81e68687 0x2e421f8c91907e1 0x11541a14895855a) (w 0x1e5e3cb85689163 0xd0a470ca810e1d 0x2144431434388c2 0x16c4bd42dd85ba))) (q (q (w 0xefc560832e90a3 0xafa431c805061e 0x5c4241492596ea 0xcb41aa8a32926f) (w 0x1744ea43559496 0x129625282509287 0x26ae2bd85830f15 0x1ef43ac8bd10fed)) (q (w 0x1b7c3b149bb8fca 0x27563db87b50e92 0x235a4ddc57b1375 0x5121e3c3c71426) (w 0x2dcc0cb82ed06e6 0x139c279849b1496 0x211a0a2c48f0eaa 0x514225856d163e))))) (q (q (q (q (w 0x20442f78671078e 0x19343a8848f16b6 0x8b41f7874f0ea6 0x213433b8a4e828b) (w 0x28720cbc5ef0bea 0x1c642a685290ac6 0x64411684e7032e 0xbb62948b20832f)) (q (w 0x1fa422a81970cb6 0x289c48e419797a2 0x1f7c1e3c1af17fe 0x97c0a281970fc2) (w 0x1d0439b8b1c828b 0x10dc0a2876d0ed2 0x2f020a2c4d50af6 0x27540d7822d08aa))) (q (q (w 0x1edc3d987490ec6 0x51626a857b028a 0x1bb43b1886d0e81 0x193416641978eda) (w 0xb361f787530dd6 0xb345e889d30dfd 0x1d3c43686fa859b 0x25aa166c2cd0fc2)) (q (w 0x1ecc37a89d50a82 0x26ec0a282cd0f6e 0x2bda0a2c145032e 0x6441f5821500ca) (w 0x65e2c087ef0dc6 0x30140d881ab0d75 0x26433f80af13c2 0x1bf4380851f07d6)))) (q (q (q (w 0x16045f787050dd6 0x2660a2825f087e 0x1d440778b690e85 0x218a0d5c5810eb2) (w 0x1894327811513ca 0x8c41f580af0b72 0x19c2c0843f048a 0x2640a281ab09aa)) (q (w 0x2da460187848133 0x51404c87f70afa 0x2fbc07786f48133 0x1ed42be8b690ef6) (w 0x2660a280990f7a 0x15f45b48c030eb9 0x24640a280990ee6 0x1f9458e87588133))) (q (q (w 0x3be04c830f0af6 0x1fdc0a2c57b0131 0x25c455440ef81de 0x6ae22a80f312d6) (w 0x3be07781450f79 0x26607785810131 0x262077c8b10fc9 0x3be07781458972)) (q (w 0x5c415581970ee5 0x1d645668bed0f16 0x51404c87bd07e2 0x266077858101de) (w 0x2302077c16b090d 0x64417783f50a3a 0x65e1e683fc828b 0x2caa0d8c58d1615))))))) (q (q (q (q (q (q (w 0xa34118c6b70c2a 0x6a42f54245952e 0xb362c387e68557 0x157a1adc35b09d9) (w 0x142c24043eb836a 0xfc6219854f0aca 0x10ce0c281870a65 0x121e0a981510d9d)) (q (w 0x13563b2884f0ecd 0x15b2285c31907f9 0x119c1d242cb8596 0x147e1778a4a874b) (w 0x147a1c6c38d0a21 0x119c285455f9026 0x158e2338a9c8a17 0x194a2f5c4bb1669))) (q (q (w 0x194e2c2864d82da 0x2d2232dc4470749 0x12ca35dca79109e 0x14b629c83fd0a5a) (w 0x1c661c2800f0649 0x2bcc38982a702f1 0x5cc24284650d56 0x2cf2408c4470b0a)) (q (w 0x3c009834f05c2 0xc6e1d9831b1692 0xfc2423c46715c9 0x14dc31f486388ca) (w 0x29d440883450e26 0x3a458c58510c6 0x218c458865b8cb6 0x40c20248b18b0a)))) (q (q (q (w 0xb92460c00d069e 0x204446088b10cb6 0x244232dc58510c6 0x193432d48b18a42) (w 0x218c00980090b0a 0xc081464d8b0a 0x44c00c810e8cb7 0x1acc2e488e29183)) (q (w 0x290400080350072 0x198c05188c10226 0x115c3f685c30b6e 0x288c2f1400181e6) (w 0x2fdc3b940399486 0x62e148818a8b87 0xff22e4c41b0675 0x73a488c2e305ca))) (q (q (w 0x23fe10a806511fe 0x19243b185930e81 0x146416445938eca 0x6145a7496b828a) (w 0x21bc48b41858302 0x18e431b89178322 0x1c00884c3099e 0x1cc24b8c28d001a)) (q (w 0x25c64b889bb8972 0x1c3c0c2c26b0309 0x1c008866d12e2 0x9ac43c4971801a) (w 0xbb433049d38302 0x1a7c31c8bcb0dbe 0x18dc2bd84b90986 0x274c00a8a5104e6))))) (q (q (q (q (w 0x1c00889710e7e 0x289c5ff4273801a 0xf1c267870a85db 0x1b7c266871c8dbf) (w 0x61400a82730e4a 0x26ec0088007001a 0x130c39641858e76 0x616374873b030a)) (q (w 0xcb2139c44107c9 0xc1a256c4ad061a 0x13c425346df95f2 0x210a0c0c1870302) (w 0x24a43944187816a 0x2ac439f8af30b16 0x1ba40c282710a6e 0x18144fb87248e3b))) (q (q (w 0x6bc580871d0c06 0x3400380110c6e 0x1c3d484cf045a 0xc9231bc00d0022) (w 0xa84470471d870a 0x98c54347298e1e 0x61437486370e1e 0x1cb643a84708c6f)) (q (w 0x218421983470379 0x210e1e681e50a6e 0x1ca243ac0bb12d5 0x1a7a470c70f04c6) (w 0x2f142fa496b8356 0x2b1a4b8c22d0bde 0x17e443a496192c2 0x11940de45f98322)))) (q (q (q (w 0xf3421981e51086 0x4ec24541bd8a6e 0x10c424241e586ce 0x1104510443388ca) (w 0x21d646884989087 0x2a22468c53707f9 0x26624ddc22d051a 0x23044fa825900ae)) (q (w 0x17fe2dd85ff0226 0x266605980b90b35 0x1424e9c0671689 0x119402849d588ce) (w 0x185e0ab861693b7 0x9fe13f85430c0d 0x20661e089611031 0x187657c861d07d1))) (q (q (w 0x5844c3496184a6 0x8540ab82c4930f 0x19ae247866a858b 0x158629585610499) (w 0x21cc409880107b5 0x1b7e36f89ce9003 0x135e0d7848f09ad 0xb24f2c4b70e3d)) (q (w 0xe2404a402d8062 0x1ab44c34031813e 0xc3c41d4095873e 0x16b40894389835e) (w 0xff22d6c057036e 0x19c52e46ad8722 0x19c4b4897c9077 0x112421c800892d3)))))) (q (q (q (q (q (w 0x14e418f899e930f 0x27de24783f4933f 0x2a4a509c43d1741 0xa241554a1d87a2) (w 0x50414081469483 0x27de0c889f68503 0x2da213bcb3704ed 0x9de13b8a438b0a)) (q (w 0xf7c141851910e9 0x21d643988130692 0x1202525c4651619 0x236a527c3a90b0e) (w 0x236e247873d035e 0x1c5c46d82f312e1 0x34c26f42f3845a 0x11842d3875a89bf))) (q (q (w 0x1de22d3c30f01f6 0x2aec09583e7004e 0x34c0b3844109be 0x2bfa26fc3690e7e) (w 0xc64004471782ae 0x22e41f3431994ea 0xa523bcc3d7082e 0x2d5246dc3b10752)) (q (w 0x238a52ec3b30756 0x135253ac9b71212 0x170c5798a8189be 0x22845404a878eba) (w 0x4641c283fe9503 0x2a4e23386ab0902 0x2161a084450109 0x147a1a0c9b312c9)))) (q (q (q (w 0x2cb233ac6b10cea 0x20fa358cb550762 0x1db439b876300ca 0x130c3b584b9099a) (w 0x252a39bc4cf0e82 0xbb60d788e305da 0x3ec328880d0ec9 0x113c40586bf0882)) (q (w 0x1dd421f84d48ca3 0x2d52328c3ef0ca2 0x1d9c233880d888a 0x2e02328c40d0ca2) (w 0xbb43b6417182e2 0x2d5423287670972 0x1dac24586ab0762 0x161c26787410986))) (q (q (w 0x221c38b48e38ca2 0x11ac47188cb1016 0x1b342678741089e 0x232e328858702e2) (w 0x135443184670d61 0x194446587750afa 0x22b439b87668d63 0x8543588bed023a)) (q (w 0x2a1c32881710d9a 0x1dd42be8a8110ce 0x3fc00a41719196 0x228417687668ca3) (w 0x130c3b584b90eda 0x262176c4cf0e82 0x1dd426a843f15a6 0x85426183ef0c2e))))) (q (q (q (q (w 0x5ec36682ed17ee 0x185e267874102e2 0x17541ff88250be5 0x19441f81cd0616) (w 0x13343b68763035e 0x12e43b645f38972 0x185c2f987668d63 0x1b341768bf7042a)) (q (w 0x1dac267817b0e82 0x19420b8c1710986 0x161c0b8417b8202 0x246c1e48af482e3) (w 0x283c1a042ed846a 0x25943438605035e 0xf261a187668683 0x2645e884b70ed9))) (q (q (w 0x252c19384cf0e82 0x17ce3ba83ef09aa 0x28ba30bc4c30131 0x112c1f2802f0b6a) (w 0x96a2dac57f079a 0x1a0430d46518212 0x5a4541461b8c0a 0x19ac3e58a3282d3)) (q (w 0x19a43c489550a3e 0x1774439881311a6 0x18b431286230c52 0x133c5e34623891e) (w 0x17cc3b385371566 0x19c2335c2b90eea 0x28d444f8499147e 0x27b40f483330736)))) (q (q (q (w 0x6bc2478a7d0c46 0x18c40f7827e8c47 0x95c47385fd1026 0x220a13fc48f046a) (w 0x9fc2ce80bf0e72 0xc2c1958a8b077e 0xd5205fc76f0ebe 0x204c49f82bf03de)) (q (w 0x1a1c33f86850c2a 0x17c02c80bf0962 0x1dbc3af89f10c46 0x13ec27e81af091e) (w 0x1d94324815b0682 0xc9c33586ed1646 0x1dac4a584cf0e82 0x14dc25c876d0986))) (q (q (w 0x2fe3ba85f30ece 0x9fe2478b030961 0x19ea1aac1af0b21 0x12c62738499146e) (w 0x144429486ad16a9 0x89c25885670876 0x164c5d983970d9a 0x192413f830b06aa)) (q (w 0x5fc3768765035e 0x1d7444a85c30b6a 0x123c2bd8ab3017e 0x12e43b684c30ed6) (w 0x1d9c29b84cf0e82 0x252c19387750be6 0x2e645d08b54817f 0x1bb213fc863137a)))))))))) (q (q (q (q (q (w 0x2d521aac14f132a 0x9fa258c3a90762 0x252c033857d06aa 0xf5c26a81710dda) (w 0x6bc05f87690eea 0x1d9413b836884ff 0x5c44a5832704fe 0x124c3ba80bf0ed2)) (q (w 0x9de2678740817f 0x130c3b540bf817e 0x297205fc6b1017e 0x9fe242848b08ca) (w 0x9fc21a88471019 0xd56366827f82d6 0x26f458882950909 0x120438e88d0852b))) (q (q (w 0x14dc21a83d313b6 0x2e4075814889ab 0x44c4f5899b1446 0x105c22087650aa2) (w 0x13f426a84b10902 0x16ec4058571089e 0x183c308884d105e 0x1d7c2a182c30c1a)) (q (w 0x57419380bf0ede 0x1bb413f86cd00c6 0x52625c876d02e2 0x1b340a4821504ed) (w 0x12c20a4c75d04fe 0x12c6242848b08ca 0xa5425884651019 0x52414ac16d137a)))) (q (q (q (w 0xa562c582948963 0xaaa1f9c1af07e5 0x2a343b644d58466 0x9bc3a080bf0972) (w 0x14463b982710dda 0x15c4362861b0d7d 0x6bc05f85430b23 0xb745fd45938ee6)) (q (w 0x19541c1837d100a 0x78c1fc86850ce2 0x22843b3845517fe 0x1d8c261876b091e) (w 0x164c27d8589099a 0x2fc3b7875f035e 0x1dca0f1c5110ee6 0x9dc0f1876d0972))) (q (q (w 0x11541de41e38ee6 0x78c14a876884ef 0x167a0f1c3c90ee6 0x11da14ac21b052e) (w 0x236c3b4429788ba 0xb741cb888485bb 0x2fc2a181e30eba 0x14dc0cb42dd8ee6)) (q (w 0x3060608a66832f 0x1dca14ac5830529 0xb4a1c1c555017e 0xbac4b342d3844e) (w 0xccc01d8316872f 0xe6423843bd865a 0xb7424243f988b2 0xc8c56c44558912))))) (q (q (q (q (w 0x89c2c681d88647 0x11de29b877283b3 0xf3418e85118806 0x1794460859a8b27) (w 0x29944fa828f14ae 0x18142e582bf0586 0xd5c362860d0b6e 0x78c3ae81531016)) (q (w 0xe0c3ba876f0ebe 0x164c07186ed0066 0x1d8c23b8051089e 0x4042884383879a) (w 0x1d8c1e6831d0706 0xa9606b82a48707 0x1b3414bc39f052d 0xc941c78097812e))) (q (q (w 0xb7420b84b90202 0x56c05f83cd005e 0x5c43b481e30eba 0x1dcc4c682ff0ec6) (w 0x25a23bc17b01ae 0xff420684690726 0xb740ad876308ee 0x1d743b482ff082e)) (q (w 0x14dc0b8898d005e 0xf343b981e3017e 0xf9a04bc17b01ae 0x2ba41eb88b91682) (w 0x1dcc29b870d02e2 0x252a04bc3cd012e 0x16da0a4c1e30292 0x1d8c3a0897711ea)))) (q (q (q (w 0x1c3407184cd099e 0x5243b4815f017e 0x78c3ae80970dda 0xb762a18a1482f7) (w 0x2ba41f3840d13d1 0x25dc08a80e3015e 0x1d8c3a0806705ba 0xf3426684cf0986)) (q (w 0x1da40af8537017e 0x1d7404b86ed0292 0x5260bd844f03c6 0xf940bdc473060d) (w 0xf3423a8417005e 0x113c0f1875d02be 0x248404b86ed0ed2 0x5242c380bf0a86))) (q (q (w 0x3745f242dd889e 0xb7626682dc8727 0x173c24e86450331 0xa1c2f188130c4e) (w 0x7cc27e86650cce 0x20cc2b784751062 0x1174247815f0a86 0xc643b183af002e)) (q (w 0x1da405f870f0ede 0x25c37681490b0e 0xc2c3b581e30eba 0x105c1f482e915f2) (w 0xccc3cd07ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,309514329482501465620753940505),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,810728206269186100),(16,15089819494550180372486),(20,9335079445719279796372),(22,120960574595205),(23,120960574963845),(24,7637744768020833730696),(28,8032775134194596109512938606673952),(30,53330676514869),(31,8412530502476195242009),(36,122060220211335),(37,1040455223679312073),(39,1035941177416278159),(40,1108007568553951367),(42,10920936384940078211079),(52,178283314408939000453610389508),(58,7674750854956036792453),(62,7416311777694326096017),(63,959372835650085017),(66,8301958159063772708997),(68,15053002578593220976646),(74,240188175608732311526922518545),(75,968391029953863732),(76,9335079439123485098071),(78,1031442526463664276),(80,77379554359465331444269218),(81,423374100778622995),(95,136901278269492),(96,13209264929291949719559),(100,139100570427539),(102,7859213796492960931987),(109,1031425481885761669),(116,1540278906014343187),(119,9445746397716005126289),(130,14362534021),(153,3189150858733708117910822758813858586238697476),(156,7674638250120938897544),(162,30528992889953937791459348),(164,9445854480258301329460),(180,1153027620096901265),(184,1121520014354227252),(187,1139547611432755353),(188,9445872500153832145056),(189,8412724226537056411780),(190,1139534415213011092),(191,16980222145),(192,139103590449315),(193,126455112851590),(194,12886237208),(195,14647097636781151133702),(197,11363757328498919055401),(199,11363433067675876753413),(203,1121518367436087494),(204,41376846298001983875427031590772727860),(205,10773348927599706152964),(206,563003284097769510),(207,8449478083853298245780),(210,1026915284316102788),(213,56631359103001),(216,1013431976714698945),(220,262474118076930293647676858374),(221,95668719894569),(222,623997043918618371249631985827),(225,31133566511758590756855849),(226,56631157473327),(227,12101501001654058819601),(228,463926290513526825),(236,1071986468787331217),(238,1564845),(239,40878426356972696075192227474720342164),(240,1573055),(241,12953485364),(242,633901772974231065493939724437),(243,102266259734690),(247,1603336999258267693),(250,105015844151461),(251,1139534413736378530),(252,9445854479156642119833),(253,564567155771016743521914978452),(254,1153060607593504956),(260,228705331224617),(267,12130544221903226470881691335905116169),(268,11216408561937858002960),(271,106115355779234),(276,1139547609218162841),(280,209461327659033),(288,1387141674538803220),(290,4612235516959917514777),(298,106397573627092320303743008),(303,67),(313,123709354033348),(315,68725987008537),(318,20871880801),(319,9445746393865029558324),(320,623988277804270929959900577932),(330,1139536612759576738),(331,4612122918173676929041),(333,1153060607593136290),(334,9445602261634590810272),(337,292760366608547862),(338,959382179619610757),(341,262463237744544753136515039236),(343,13134536697924198768681),(344,7416419872882147139732),(345,7416419879479216906373),(346,626465669077027716290032435348),(352,29319919473864323226796064),(354,1441187618913329169),(356,12544240880419607224340),(357,77380587570808035506331809),(358,1157563659410440288),(359,7121298999747529801881),(361,1153027620231151761),(363,80273342496835),(364,262470492295739760873408970758),(366,75264044990729206380265524),(367,120960709206169),(368,887298196832829572),(369,896305396087570564),(370,950348591616016516),(371,15436906723),(374,549493036447744019),(377,31133566426180850310094889),(378,136354073288905),(379,3800484189479333339156),(380,886454532439467931273647169540),(381,1013427028241260745),(382,1153058408234393753),(384,1031444175731146949),(386,954875284611965060),(387,1026932878649892996),(388,1026937276696404100),(394,463893303755218952),(395,12027736550504854511622),(396,8043748802220925706402),(397,626465669999504546960073957460),(400,999917328669024391),(401,1040449725516660871),(402,1035941177416278150),(404,11363649242107861958661),(413,15053020595190753755202),(415,923326993851793540),(416,60480052568105),(417,87),(418,932334193106534532),(420,15384967400829514850329),(421,986377388634980484),(422,32644723813294625893433412),(423,119860593524899),(424,549492487162134560),(426,9445746393865028796432),(427,27716730902),(429,1639370194458026028),(435,1153060606586691772),(436,1139547610023633080),(439,12986944727637813633041),(444,8412679160296561352741),(445,9335115471767049961634),(446,13134644785966536564809),(449,7933059317380843896884),(451,9445804952207943655600),(452,3800421132487279058966),(453,9445872502354197782676),(454,9445795929614452318384),(457,959365686676734004),(459,12544222866021097775177),(464,68725986607129),(466,9445746396616157946057),(467,292756517445337105),(471,8412674679794329354372),(476,1261043631469543432),(478,812187196989031197201966637124),(483,3800484190580187242537),(484,14362771508),(485,140754468692149),(501,549499634591768623),(504,1153060607929073883),(505,56630687973417),(506,30528992813381748808515604),(508,1585320401323024457),(511,122060220711062),(514,1013428127551529110),(515,9076798001593969721415),(531,262472305979671137239970709570),(533,307041169819187842248950251586),(537,9445746396066402181280),(539,1153060607526346952),(541,139104060399804),(553,1585320401255964704),(554,9445746397713320378420),(569,15034212557),(579,105562780213273),(584,1135037413527748780),(586,3579091739247865233428),(587,126035128835760413234176053),(594,71637304308265030409142420),(598,108210962383546307593183300),(600,77380439947313100276441140),(618,262463237486290336104581316612),(619,3984960646211441074212),(622,208915598762076),(623,9187491975733852708988),(624,262463237744553761984097738756),(625,3800322039550977507336),(626,9445854468161727275161),(630,1639370194458083372),(631,1639378441399271468),(635,106115020243097),(640,1648378493358686254),(643,9445872502354197782716),(645,9076811512392852299977),(646,65894242622850078675615876),(655,13134568225872584286281),(659,1130533264211607716),(662,8781690632659889864870),(669,881501563282706316697627066372),(670,1387177408666705956),(674,124825391359385098214801449),(678,11363649242107862130708),(680,10330505479785952739345),(681,106115020038280),(687,15385071002865149583433),(688,9482766002593493065876),(689,9445746393866841956512),(698,139104865722574),(711,1751936540138848260),(712,67077592113190),(714,1787965337157812228),(715,4612100396326377136148),(716,1751958533056086060),(717,1823994134176776196),(718,1842008532686258180),(720,15385147558008749203476),(721,193520556802073),(722,549710364806472495737670254724),(723,9297915686063646105673),(724,2150190453584585897409895756611588),(725,3547445),(726,31132533304909038075691015),(727,67077121941551),(728,564567156877952006079993413780),(729,6789217058628868120709),(730,76473745596112929493156033),(733,3449113),(735,3514649),(736,3547417),(738,3350811),(739,3383583),(740,1010196854899879905402200621122),(741,3547423),(743,3252517),(744,1612356293946564646),(745,252559716987521837668862312452),(748,1589797059492626440),(749,3481897),(750,3547433),(751,14499618272979467206722),(752,12986944723789992796192),(753,1783483730447679532),(754,1819512527466643500),(755,1842030525603495980),(756,32038895664264827462058000),(757,981897982156284006),(760,255044968012293734397047472150),(764,3726625148993387438105),(765,89464237222577360865640473),(767,8539156908491013134474557767491606),(770,3547447),(771,37480611392548597437677612),(773,80273342496875),(778,3547457),(779,9335174014715659878487),(780,170428396429350),(782,959382182773956756),(783,3252551),(787,3449161),(788,3481929),(789,959372835851280534),(791,14942340130748496445506),(793,14610298737421724516418),(794,3318109),(795,10939588632),(796,1026900988382969956),(797,262472305868950137102397882384),(799,74356870952116172952322182),(801,15385147558010427047996),(802,12101392913613734617113),(806,76472860093845647872565441),(808,11437206526574226251797),(809,1139534414541824193),(810,3514711),(811,633901773084934054531940548796),(812,1032519373351505834276999733268),(813,83573018345605),(814,900800198816596040),(816,954843394345042004),(822,864771401797632064),(825,68725987049552),(826,14056905429558061867081),(827,3481957),(830,255046176679795866753950859272),(833,3481959),(840,274854729019115366590001463342),(842,1134987379439861884),(844,33551602663459632861003820),(845,963850593599782998),(846,36875853429412795251048468),(847,1035908187637710950),(848,684627416702812184),(849,1008886589873487968),(850,1139534415078768788),(851,7859218300092588294291),(852,1391626030229389320),(853,1153045214430617760),(855,15385039458423552778281),(857,1288081174836748302),(858,549490835948273696),(860,27716730918),(861,981902380739707084),(864,923334691372802184),(868,9445746396615688069273),(872,1261089810957910024),(879,564565040962561214757110710404),(880,126034243319974085320417305),(883,9445602261634255159357),(888,139102516822212),(889,564556275180358766082282168468),(897,12544348975607361216585),(900,9445602261633180606513),(902,1121518367436087446),(904,1153060607123661005),(905,136354073264332),(906,29059375154),(907,175926222856209),(908,8486484173537817460935),(909,2211017883516157902312198535028742),(911,9187514494832574906515),(913,60479649620016),(915,1153060607592603709),(916,1139516820946182196),(917,423374102456385561),(918,29319919527918515213860884),(919,14021128846212858257453),(921,136904298913976),(922,1026940575633997924),(924,123314344747336099095494722),(926,13134545706772720951337),(931,7859141737249454235781),(939,32947139744644019507281964),(944,1153045214564942031),(952,2150098845719447346883892655210500),(955,1153045214430625985),(956,959382179619250228),(963,123709353959617),(964,10920927390935567114248),(967,1117019166727536681),(968,20804157465),(969,1585388571379613728),(971,9445872497405590012092),(973,846777897163571333),(974,139103590686901),(975,8412562077158187901096),(977,32039670540121858879045636),(978,27808430103891370167140360),(980,136349240836228),(982,1032498819066746063026261762116),(989,13134536697925339521029),(1004,1711436585125765173),(1009,11806479210458210803737),(1014,27716755543),(1018,238050777505852),(1022,15975173134797156794409),(1024,126034243351505880654315556),(1027,1139548160517644476),(1028,29058547750),(1029,25636610142),(1031,136903425572948),(1032,1139534415212847257),(1033,3416421),(1034,28412966809682178847457288),(1035,31133566489232893689511958),(1036,3210116313280722411545),(1037,1540287703248609305),(1038,1441187618040913952),(1039,10920801290145732263953),(1040,31133308234815862963617800),(1041,107606942186586264648097828),(1042,3383607),(1043,2547993),(1044,238708374114582548),(1045,46732801212441),(1046,25636610145),(1047,3416445),(1050,3210116313278843133972),(1051,1441205211434917905),(1052,8117549265121833009292),(1053,10920936402532599889945),(1054,307042075775556673538286297134),(1056,837766849014022289),(1057,123709488275637),(1058,138003474981012),(1059,9445746393866841620625),(1060,20804182038),(1061,25703407669),(1062,3383679),(1063,712789),(1064,10330415394599735599109),(1065,101709120864280),(1066,23690330206),(1067,1067469668241670228),(1068,1157562001754161216),(1069,990909030104211609),(1070,1715907196182986784),(1071,29319919527919614859722784),(1072,75264118773201901591314632),(1073,1153060607929049303),(1074,495449291633590304),(1075,101715093651496),(1076,21542944862),(1077,3121461),(1078,463918595274252313),(1079,169881459138601),(1080,139104999973045),(1081,3416405),(1082,69291202203611429227845843461616115732),(1083,3514721),(1084,1139511872942538905),(1085,436893148682518560),(1086,30527775292244086959243305),(1087,1040449725718405270),(1088,25692699239112873404039188),(1089,29319845709414273399390228),(1090,67076719509569),(1091,3137857),(1092,633901773084911521688450408616),(1093,549499632041197600),(1094,2629943),(1095,6308716582),(1096,1139546507760279705),(1097,20737073190),(1099,1387155418031357977),(1100,1139548157295566941),(1101,1153060608197492924),(1102,1153060608666992819),(1103,262470492037476332793191841836),(1104,140754200223928),(1105,9445854472010017194056),(1106,1153031468118360136),(1107,10920927384338698674214),(1108,959370087072440467),(1109,9445872513898734166197),(1110,120960709206164),(1111,8389320789),(1112,138003139313814),(1113,17613995112394178188941906138840055814),(1114,1787965337627713540),(1115,23690453086),(1116,84122639433780),(1117,139102516822164),(1118,3416373),(1119,140754468577468),(1120,1261025489527685125),(1121,24181209923189713613799432),(1122,495447640419729440),(1123,3514709),(1124,9297843613625530097688),(1126,7822144650911939199040),(1127,7895931627206777421888),(1128,1121518367436062918),(1129,3383655),(1130,2941285),(1131,25636380763),(1132,25636356147),(1134,1531270607113969684),(1135,14020088513049668362285),(1136,1139516819536814132),(1138,9445872482560236716185),(1139,292766964483670048),(1140,1391681012522254396),(1141,2398346974700297814048),(1142,2398346974700297781268),(1143,292766964684947476),(1144,169882935853116),(1145,208915598639164),(1147,21542969441),(1148,732948758642256658406993625092),(1149,1337602078234935316),(1150,828750302635163781),(1151,22065294554935084726878225),(1152,1585320401457348673),(1153,175928370536496),(1154,29319919473868721810046984),(1155,29319919473868721944264712),(1156,3137847),(1157,67076517937190),(1158,1153060609606721729),(1159,900803498021822473),(1160,74357129229031411410845828),(1161,14905446628855839596585),(1162,3449129),(1163,463926290983329833),(1164,140754468642997),(1166,20804182054),(1167,193520556703769),(1169,1873550777609060384),(1170,122113314174702018944679968),(1171,27717787773),(1172,68725986705446),(1173,25636380731),(1174,13134568224770857803817),(1175,194068164870176),(1176,3579091739246523285536),(1177,15385147574503101579341),(1178,4612122914324849532953),(1179,8302034753246813429905),(1180,1544788004811014176),(1181,4612235516959917572128),(1182,563000535318757408),(1184,68725986730022),(1185,12101519016052702519301),(1186,12544240884268099321929),(1187,7932928713543084351635),(1188,114861087508179586625601596),(1190,2531609),(1191,17614096554156082120668583234478899241),(1192,238051180060713),(1193,23689838630),(1194,1531277205727518788),(1195,53332018634777),(1196,8117414157133347430533),(1197,2398292924906021765137),(1198,756683907134595081),(1199,20804059161),(1200,64383048427813253481406612),(1201,171154379704025096),(1204,250085952787394322802864758806),(1205,69518621680665625080029209),(1206,2629913),(1207,19647258394216945212899348),(1208,11400551763843016368132),(1209,117112081981461),(1210,1445673074249875464),(1211,10330505466592283009046),(1212,153933775577096),(1213,10330415389651463372805),(1214,10920927384338228887560),(1215,963858841211682832),(1216,1157563659410440256),(1217,170434436153382),(1218,1819512526996881452),(1219,121510330744965),(1220,8458527442285725207711897794977828),(1221,463926291520200745),(1222,118211795779732),(1223,175932665503804),(1224,25636585559),(1225,139104932700341),(1226,20892868616200),(1227,1337586683192967176),(1228,14942245541958624911366),(1230,1121520016703365304),(1231,1040455223410835663),(1232,1108009218089869510),(1233,564565040003244952883033219204),(1234,563003285909872657),(1235,31133455808773400576704534),(1236,35736678244360),(1237,17249050688),(1238,8191322730618124664967),(1239,33551491928950896100589612),(1240,68725986828341),(1242,6789217068524942598277),(1243,25636610135),(1244,2924825),(1245,562985691106246678),(1246,1153045214095073440),(1247,1153045213625295008),(1248,140752589529248),(1249,1153045214363574432),(1250,1139548161390158012),(1251,846777897163235461),(1252,1153060609606852796),(1253,1139548159779283125),(1254,9298185943824139460677),(1255,959382182505652377),(1256,968391031027835033),(1257,84627943648308485461057558),(1258,9076811512392852299911),(1259,1013430327111630998),(1260,12101424440460393652241),(1261,9076811514592211124359),(1262,2535563671855448907461402672087084),(1263,8301827554674377588872),(1264,13208332683068834390054),(1265,20871856222),(1266,9187509991232947536019),(1267,9113650940298956841093),(1268,68916815457832183499653268),(1269,1261054627055607827),(1270,3800484180132679155720),(1271,76169742915970285777748092),(1272,53332421550112),(1273,1261025489527668755),(1274,20803952659),(1275,31133566403653505653219348),(1276,414377897109954580),(1277,9150485837116099338265),(1278,120960574963893),(1279,139102516822197),(1280,14508622639543973983731720),(1281,307041169708493863709275947074),(1282,1612345298024710185),(1283,25636487265),(1284,14610298741271156064322),(1285,990909030104211589),(1286,9298059812248247607377),(1288,99135643833552435346219033),(1289,1153045213960839328),(1291,1724930336477102102),(1292,23690199062),(1293,208924121587772),(1294,117111143178387),(1295,563003286044246048),(1296,120960709206197),(1298,235851754471456),(1299,2941239),(1300,14094753691269427855407),(1301,170431214927919),(1302,210013029539887),(1304,2398346963153747869704),(1305,37480722203628425615786028),(1306,37480722203630075017445425),(1308,262470492148165809933201719312),(1309,1040453574143418569),(1310,1639378441399271473),(1312,20771337532983820851159295846537904132),(1313,9335079445721427542209),(1314,7859069662060277170216),(1315,2695489),(1316,136903627645112),(1317,1108009218089869462),(1318,990909029500002437),(1319,1121520017173348559),(1320,139104932782264),(1321,25636356155),(1322,1157562007659970644),(1324,8412706195644597207193),(1325,29058572326),(1327,29319919442340773223342088),(1328,7268863942938726662278),(1329,10330505466592283009044),(1330,1441220604597854240),(1332,1585320400517718048),(1333,486445391383273513),(1334,136349710721158),(1335,210014908981327),(1336,25636487227),(1337,170427658059801),(1338,8389320742),(1339,269902968788186869195566759980),(1340,981902380337037398),(1341,14942340134597927993410),(1342,2398292924906894262280),(1343,13134536681430517702697),(1346,14610375307411482837058),(1348,292766964483620886),(1351,1153060608667295932),(1352,3800322039550977507350),(1353,77379554481079565893968025),(1354,139103322054809),(1356,119688268305299409180672066),(1357,8117490733720645304465),(1359,950360688592978068),(1361,7121289988698641997972),(1362,1441187618443624493),(1363,436899747228958785),(1365,1603411766250586180),(1366,37782510954696409440813088),(1367,2515281262251981731508037960171586),(1370,10920927384338698674184),(1371,828746454007996425),(1372,9445872506202488479932),(1373,828750302635262087),(1374,1135026966690889852),(1375,68915560935102388437680260),(1377,120960709206212),(1378,814621372152519134644015898692),(1380,169328817643540),(1381,1914069978505052168),(1382,1139534415078629529),(1383,1121520017173348512),(1384,10330613566177009647636),(1385,1153045214564942025),(1386,120960574890117),(1387,1139534415682830481),(1389,139103053307988),(1390,869295893421129864),(1391,7416419872881677353108),(1392,1153058408234295449),(1393,1139548161390158005),(1395,1607818055877165076),(1396,1108003719927685270),(1397,170431214854169),(1398,436900847075991577),(1399,9187325324955051303060),(1400,20804182041),(1401,1153058408234492057),(1405,237502900961340),(1406,563000535318700064),(1408,170431214952489),(1410,990910129817165977),(1411,175926222913561),(1412,29058572313),(1415,7416419867933875028103),(1417,1121518367436087431),(1418,945823973447362953717261746220),(1420,1139541011276013700),(1421,10330505479785952755729),(1425,139102651064473),(1426,1153060607593439420),(1427,138003609215111),(1428,423365854911217686),(1429,175926223011865),(1430,1153045214430625945),(1431,968373436022988947),(1432,1013428127551135879),(1433,720660063086346249),(1434,1035947774888738918),(1436,1153045214564843725),(1437,1153060607123529876),(1438,1139534415213011140),(1439,828761847977156758),(1443,1441220604597805088),(1444,981901280825409620),(1445,163284389371945),(1446,139104060408001),(1448,15385147560759206117436),(1449,981897982155882520),(1450,981897982156111924),(1451,3468280652822080651284),(1452,14020088513049064284205),(1454,1387154318989631524),(1455,5839167526),(1456,1139534415213011077),(1457,15089914069593136472110),(1458,13134536697925339783204),(1459,2150190453584401461496005454520324),(1461,1139547610023649464),(1462,29319144643049885891084313),(1463,107598198429891477224464425),(1464,170431214927913),(1465,981897982156013608),(1466,14905446628856040955950),(1467,1603338098971279396),(1468,9445872506202152616098),(1469,15089819494548301324294),(1470,864770299802419233),(1471,136354543149262),(1472,1153045214430232721),(1473,1139534415548121233),(1474,6510272597),(1475,9297920205609078169724),(1476,2150158272886700134584116373004294),(1477,27917697046),(1478,1400679964164792358),(1479,123709890871443),(1481,210014908571687),(1482,122603935817753),(1483,15827761329388399509577),(1485,10330505457795518857223),(1486,391859900852379673),(1487,9150598490336890831049),(1488,1153045214430601376),(1489,8302030248547540205592),(1491,9445602263833815416865),(1492,74961075566961964868476944),(1493,1139547060267884750),(1494,9445872500154973159584),(1495,1153060609405395137),(1496,3800267996355449110536),(1497,12101501001654058950673),(1498,16710942820),(1499,30528513261094473547677716),(1500,1139547607807819828),(1501,1117003218775326857),(1502,1873550777609060432),(1503,11474338740140002156585),(1505,981897982156275784),(1508,1892424),(1509,463926292661051433),(1510,3468280652822080782356),(1511,423374103127572512),(1513,67132261031769992436841700808414363654),(1514,10920801280799883444231),(1515,9150274191577006022788),(1516,136349642924065),(1517,9150413810862572880006),(1518,68917036323302428719357993),(1519,945823670625571699057339252780),(1520,5903647236803349586053),(1521,1026935627428962436),(1523,5192923324204827092540658623381528),(1525,170427859460137),(1529,633901772974222060490217652285),(1530,1387164214594281513),(1532,1117002668414541833),(1534,15200572009439448866836),(1535,13208332683068834390057),(1536,32038895664264827327799312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2670142,get4 s2670142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2670142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc17f80ab0029 0x6641a3840f10c2 0x14dc1e683e907ce 0x2c4c0cb82e70eda) (w 0x2c4c1c982dd0e1a 0xe0c1c9401585ba 0xb8a04ec327013a 0x65c589870d014e)) (q (w 0x57c50f80be814f 0x2402055c1e30eba 0x1c34071845d1432 0xd420cbc1e30eba) (w 0x150c20b8197089e 0x78c3ae815f017e 0x1bb40a485870ed2 0x1740994197812e))) (q (q (w 0x43c08a81eb01ca 0x172c5328b071656 0x1b1401986150b82 0x2ac20d85730726) (w 0x22b405380af089e 0x2743b18197005e 0x1c3c3b7875f002a 0x57c05f8543079a)) (q (w 0x1bb40a485870ed2 0x12e40f1875d012e 0xce2c68a12802b 0x25e232846716a9) (w 0x22b200ac0150ee5 0x2761e6802f014e 0x2522053c39914d1 0x212055c813105e)))) (q (q (q (w 0x2160b38005019e 0x526015836b0609 0xf7c28e851907e9 0x10bc19b8428832f) (w 0xb760a981148333 0xb9e583815312e9 0xbfe37b884f0df1 0xcde3a5884f0e99)) (q (w 0xdae3e6884f0fb5 0xe0e218843d16e5 0x156a077c3bb01dd 0xaf614782bd03da) (w 0x1c4a1c9c4650911 0x2bca1efc431087a 0x9944ce43e98afe 0x10a60b18958881f))) (q (q (w 0xe2a217c44715ad 0x15f4283438b8afa 0xf4e1e989da8863 0x1a6218dc3ab0635) (w 0x8b417c443d89b6 0x11de06c86de85f3 0x256a283c2ef1001 0xd4c5574511842a)) (q (w 0x77e57481de8a67 0x2522b7c0f10b59 0x137401c409582c2 0x137605d88748073) (w 0x1cd21cac3a90729 0x1f122c9c3b10752 0x2e022cfc7d3109e 0x3c45bd45ad8b0e))))) (q (q (q (q (w 0x17822e1c1150226 0x2dec4f945e18736 0x170c02e80570b3a 0x3fc08086a280af) (w 0x132626489e48b87 0x2a8a13dc27b04b1 0x149c4e445f381aa 0x1eba293c58309e2)) (q (w 0x1d1c23b461b909e 0x229442784cb0f5e 0x9ac29f85250a46 0x7e430d46238ec6) (w 0x9ac2c388a50c46 0x160455c461b8ec6 0xa7c2c582d08c47 0x2e4088463184ca))) (q (q (w 0x270c18d464980b6 0xc6e0b584470916 0x199e0b584471705 0x2d5a335c16b1705) (w 0x1e141418157015e 0x104448685690d4a 0x121459a844f0a9e 0x199c36e84470d56)) (q (w 0x1fdc2be89190eda 0x10463ea884f0f8e 0x11f41f883a91669 0x1fdc2be87110822) (w 0xfc63ea884f0f8e 0x134c35e86590ea5 0x15043f483071322 0x27143cb843106ce)))) (q (q (q (w 0x1db405780dd0276 0x15f41f8848b1232 0x213c3e387f7088e 0x133c04c43678faa) (w 0x1fdc1b3838b099a 0xd9e3ea884f0f8e 0x119c59a871103c9 0x1cc459e809d115a)) (q (w 0xd9c2be8863088e 0x120438c88d083cb 0x13cc59a8467074a 0xe2e4e2856d0a52) (w 0xd9c43184470276 0xec459a43a58afa 0x111c1d2848b0d56 0xe961b3857d10c6))) (q (q (w 0x20e40a080a90e3d 0xc9446840a988fa 0x159429480a9164e 0x111c1b18365075a) (w 0x2a619e857d10c6 0x53c22780bb16ad 0x2cb424584810dfe 0x1e14141857d088e)) (q (w 0x1f1c156876d054e 0x119c527414183ca 0x5040548b3503cb 0xd9c2be8863088e) (w 0x15f4431838b074a 0xc92054c367088e 0x120459383fd075a 0x5062948521067a)))))) (q (q (q (q (q (w 0x1d82054c0a90fed 0x13742dc433d88ce 0xa0c45f436385de 0xd9e135853e86cb) (w 0x1fc21c5c4451579 0x1f721d2c1910986 0x1d6a1d6c7cf109e 0x1c5436243f1899e)) (q (w 0x14541df85710806 0x110404e44118a3a 0x169c25c87f88863 0x2d9223ec3f1037e) (w 0x1e240c685d71026 0x97428d82330556 0x137c1d644dd84b2 0x13343df43ad9142))) (q (q (w 0x11f63ee847d09bf 0x12241c984670715 0xe2e596847d02ce 0x121423283b11579) (w 0x11f41d68a9302ce 0xea455e43938716 0xe4c1b0847f1386 0x11ac166847d0716)) (q (w 0x1fe40d789a8859b 0x1c1c1f880670972 0xd8626687bf059a 0x20ea1c5c5f90fe1) (w 0x96c30085db074a 0x103c3ba822d01da 0xb34383886d0fba 0xfc40d783610f1a)))) (q (q (q (w 0x16c34182f88727 0x2d2c12d81cb0c02 0x2dc17c43a58322 0x176c2fe88bd0a9a) (w 0x14fa1d6c6010d06 0x137a23ec0bf04ca 0x12fc3fc43938726 0xf3c2d8447f8726)) (q (w 0x1aac1f383ed06be 0x2bc0b684410916 0x17bc4128af086bf 0x17e43e7835f0a9a) (w 0x12dc23e87f1045a 0x11ac1b088590f1a 0x1efc1c987f90a6a 0xb3438383f108fe))) (q (q (w 0x1e7c0fa8252859b 0x2202129c63105aa 0x27d42c7435f976e 0x2ddc00e853b0b9a) (w 0x1a5200ec813091e 0x135a1b0c0d5018a 0x1e44f7418d831a 0xc4c07e89a680f3)) (q (w 0xc4e10a8a7c81fb 0xe4e15285311369 0x1a9c1598abb0d29 0x1cc035869487e3) (w 0x40407f869488fb 0x11dc29889a288ff 0x1f7223bc4bf096e 0x1f9c2208b050686))))) (q (q (q (q (w 0x4ac0668b86897f 0xac606c82670562 0x20843fc84771005 0x1f7450e845705d2) (w 0xe4c3df847f0d2a 0x4ac1f880e300a6 0x12fc06c81251576 0x9ac40142b18562)) (q (w 0x1e2158c2b10727 0x3640938adf0d4e 0x22a423e40798726 0x20dc15f86e50506) (w 0x4fc4b043f1897e 0x1fb43ee8b05079a 0x53c25f83f10c1a 0x49c3ad80790562))) (q (q (w 0xac21c9c0d90726 0xe4c3c643f182ca 0x2e1c093439387e2 0xe4c06c8267019a) (w 0x4fc530407980f2 0x36458289d10202 0x33615880790232 0x6bc37282150545)) (q (w 0x41423b87f902c6 0x53c3c68803019a 0xac403c811901c6 0x1e408b85530eb6) (w 0x28342f841058562 0x115c0b184d30f7e 0x130406687f90fba 0x1e407181051006)))) (q (q (q (w 0x1e6158814f097e 0x2f7a066c51d16e1 0x133c4014105909a 0xf0c1e282d884cf) (w 0x2c3a158c3e107ba 0x23e418b42d98202 0x276419882ef05e2 0xbc631985cf0c3e)) (q (w 0x2cfa012c0250d29 0x200a198c80304d6 0x116c17843939302 0x107c0d68627122a) (w 0x29f430882c10832 0xe4c10a82c5012a 0x14c4e381590506 0x4ac3df86e5141a))) (q (q (w 0x11fc1b082b30b66 0xbf43f383310202 0x1ffc40182cd04d6 0x213c3ee823b0f56) (w 0x99c3ad80790f9e 0xf540128a9e812b 0x2732012c4010092 0x53c50689050986)) (q (w 0x14c3df82cd0fce 0x45c08d8025089e 0x1f741358537012a 0x9603c87cf109e) (w 0x1cc11c84c9157d 0x45c08d802508fa 0x1e43e7884f0fba 0x200c135809504ce))))))) (q (q (q (q (q (q (w 0x9ac0688126804b 0x12dc4e68bb28093 0x6bc30887f90c4e 0xe4c10a82a30586) (w 0x200c16687e70dca 0x12407181630f7e 0x53c133875b004a 0x1f7440182fd012a)) (q (w 0x133403c87cf109e 0x87c16a40259006 0x5b414f879f0093 0x1e8a029c4930e4a) (w 0x109431d40798f76 0x162c1294095883a 0x1f6c0b6829f04ca 0x124c0df803f0fa2))) (q (q (w 0x1dfc05d8767015e 0x19c08484dc822f 0x18144bc80b90166 0x1e543eb80670b82) (w 0x46e2e0806705ba 0x49e355817914f1 0x1d9c01f80290fa1 0x124c0df80af0176)) (q (w 0xdd41ce842a8053 0xb2450886450786 0x16e42de88730c52 0x19c17781150f4a) (w 0x153c093417988d6 0x5743bf89cb0b0a 0x1f5c3ca8179029e 0x1d9c15684470052)))) (q (q (q (w 0x1b5a014c7dd0bf2 0x1f7422380290cd6 0x1d9c249803f0fa2 0x10c4b740298bf2) (w 0x16740ae82150aae 0xcec04a87bb0932 0xdd41a98519078a 0x191416483e10e06)) (q (w 0x18b4325867b1422 0xbbc3eb87950236 0x1d9c249803f0052 0x99402940958bf2) (w 0x1f440df858d0fb6 0x17e43b38493007e 0x1e2029c0950efe 0x251203cc51906fa))) (q (q (w 0x10c03c85951532 0x19ec508864506ea 0x45c08d862d0c96 0x1f5c3ca80b30172) (w 0x2e2203cc02905de 0x256247831106fa 0x2512044cb7b0111 0x2e61be84250a32)) (q (w 0xe8c0ae82151401 0x11405c85df0c7a 0x1c0c1ba80950112 0x192c33d8a110c8a) (w 0x1e408d803f0c5a 0x1d9c0148053022e 0x1f5c3ca80670bf2 0x1d92014c2ef0926))))) (q (q (q (q (w 0x12c200ac421002a 0x8cc54440538b0e 0x8844204079850e 0x1a344a2835a812b) (w 0x26641ed85590ec6 0xa3c439882f080a 0x24f430780e301d6 0x1d7c38b8511074e)) (q (w 0xd0c3b381710dda 0x78c3ae80bf0a86 0x38c1df84008173 0x5c437685110172) (w 0x1d9c22a814f0a6e 0x78c3ae85870686 0x1d945aa84cf0e82 0x9fc22084350d9a))) (q (q (w 0x161c04b8481082e 0x1d8a04bc3430ece 0x14e1a1876700a6 0xd0c3b3871706a9) (w 0x113c43481e30eba 0x1d0459c80bf0a86 0x25e2c38097099e 0x14e04b83b700a5)) (q (w 0xd4204bc9990bc9 0x2fa05cc15b08ba 0x560298769002a 0x1da408bc5430171) (w 0x540f1875d00a6 0x237a00ac3c9017e 0x14e147821310ba 0x29c05fc0570675)))) (q (q (q (w 0x2f82053c4530bc2 0x55405340cf819e 0x5600a8772814f 0x13a08dc0f11735) (w 0xd3c18c404f871e 0xa543cf821e824f 0x20220b8c2230542 0xa43e041798352)) (q (w 0xf4c4ea800e8053 0x94e080832283c7 0x245a11ac23509a9 0x99e0e4820f0dce) (w 0x245c141816505a9 0x9fe3a481c9041e 0x1edc13f84e50029 0x130c3da84cf0972))) (q (q (w 0x9fe26682710b12 0xb5214fc29f0029 0x17a2150c2a102e2 0x6bc1d2406180c2) (w 0xb061a187c08567 0x2472162c0b10b51 0xb7611681af075a 0x7b45f5861900c1)) (q (w 0xeb448b81cb09b2 0x64453581c91696 0xbda030c1af045a 0x1843da41ed8176) (w 0x1d2425c84c30f6e 0x1f12178c2b9099e 0x21ac5ac43118986 0x133437a43198316)))))) (q (q (q (q (q (w 0x9f613e8af08647 0x2502198c4b90fa9 0x13341784351835e 0x228a178c27f0646) (w 0xd0c26682650b12 0xaca178c2f1002a 0x242440542b3845a 0x6cc48e432395e2)) (q (w 0xd56530898c86a7 0x122a1adc36d0921 0x2b4a1b0c489081a 0x94383436d88ca) (w 0x9162a18244871f 0x218a1c9c81d1249 0xb343f3439d8afa 0xe9642787d08747))) (q (q (w 0xfda1d6c85508e9 0xecc24543c59272 0xf2614785e68767 0xfc60b380d10de5) (w 0xbfc3e085f90f61 0x26221fbc3370fa6 0x17da206c191117a 0x1084411442b972e)) (q (w 0x17dc46385f50cee 0x115622588ac886b 0x5223bc15b10f5 0x14641af403f807e) (w 0x141c5de4145828a 0x11f60a986fa86bf 0xd861b08ba30915 0x51617781910289)))) (q (q (q (w 0x202a244c987005d 0x26c43834491910e 0x8b40c883f48933 0x33c03582e487eb) (w 0x2a7c1f344b18246 0x12241d744b784d6 0x12fe21081168913 0x8fc12180f91165)) (q (w 0x97c30285ab1092 0x1fd433744c1845a 0xd7c238872d047a 0x1432d435f85de) (w 0xe961d287c2800b 0x97c12c823504b9 0xd9e1b38014846b 0x13b2238c22d0ff9))) (q (q (w 0x1a340e9821110fa 0xd741c0862f0d22 0x156c40585710812 0x1adc36288f31436) (w 0x8b412f854308e2 0xd5400a4211851a 0x97c1488a4086ab 0x2ecc28386248703)) (q (w 0x4ac152847e8813 0xf340b2862b01a6 0x15fc1328888854b 0x2ecc2f488a688ff) (w 0x175c312838117d6 0x141c5fa853d0bfa 0x150c21084350632 0x2d41778191045a))))) (q (q (q (q (w 0xe0218cc145017a 0x52264c0b5017a 0x34c3a544d395de 0x135e068801489ab) (w 0x2d42108c5550421 0x137621087ad0506 0x1d2a22dc45b0e71 0x143226fc74905de)) (q (w 0xf8c25244e58012 0xb454f43e38a62 0x1f4a016ca0b01c2 0x5ac1d940298052) (w 0xece07683b881c3 0xca21dcc00f09c9 0x129602e897b129a 0x139630185bf0221))) (q (q (w 0x1532252c0b70949 0x175445e88250ca2 0x19c116897d0bae 0x1436354854c89db) (w 0x174a288c28511d9 0x23ac07380b70322 0x8b412f8a8911da 0x117450c891e8a37)) (q (w 0x2c24362453581da 0x153e227870c8a77 0x274a0dcc1b91239 0x22d412d8553904e) (w 0x8b412f85e30556 0x3b42a98af08b1f 0x169e22783228aa7 0x16e05b805b0a19)))) (q (q (q (w 0x14322d8c2f10ef5 0x2c41c0450d80ce 0x3b40aa850d12d2 0x22f45fa4381845a) (w 0x2e9a1c0c5b90702 0xe044bb450d8506 0x8b4076815500b6 0xe060a8882a80b7)) (q (w 0x15422e6c5fd15e1 0x1f8a2e9c0bb0b72 0x15c62a18571110e 0x2a2410380f10a35) (w 0x57c1468571033a 0x9a400a419d845a 0x146e5c6891c84d3 0x16b22b8c5371341))) (q (q (w 0x185c19b45ad82d6 0x195436189b7059a 0x12e43a983ef1036 0x111407045df8e92) (w 0x211c4e18b7301c3 0x9ee13d86068bcf 0x139c2ab856d0eb5 0xf8428f8283082e)) (q (w 0x2ec43988130dc2 0x17c613280148bdf 0xc9c04c85b50e99 0x17de17884930eb6) (w 0x1d2c13289570029 0x162419b8af30dd6 0x71c20b8ac48c2f 0x5a400a86cb08fe)))))))) (q (q (q (q (q (q (q (w 0x1bac153861712ae 0x1d2c19b84df15e6 0xc9c2c484930bee 0x71e3ad874f05e2) (w 0x71e0e384c30ea1 0x214c132827d0029 0x71e0e3874f0572 0x228419bc3430e99)) (q (w 0x290a0e3c589038e 0x11fe17883270986 0x1d4417785ef0b99 0x162425c87530986) (w 0x5415c885305e2 0xcc5b945cd84ca 0x1d340b689c3137a 0x2bc430186551036))) (q (q (w 0x99400a85cd0e96 0x12e43a982b910a6 0x9960e382f10b12 0x71c2c484410d55) (w 0xbc5f183e48b9b 0xc9c2e683830916 0x162429f852305e2 0x17360e382650986)) (q (w 0x5d4375895d1029 0x3ec2e6814f02e6 0x22843a6830f08c2 0xbc42c484b90ea6) (w 0x2dca0bac265038e 0x22843a641c79382 0x1d2c1328589109e 0xc041f2417582ea)))) (q (q (q (w 0xf3428542658706 0x7e400a43018a6e 0xe0e29d8a0683f3 0x52230c2a70f2d) (w 0x6dc04b453b8f36 0x3745224097836a 0x1736510801481bb 0x5206fc0df0029)) (q (w 0xa3406f45f79086 0x5ac2f346178e86 0x2dcc2218ba08bcf 0x111c0d84619937a) (w 0x1d0a30fc4670752 0x1d6c2108175022e 0x1d0a316c74b0c4f 0x1d0a31dc17502b6))) (q (q (w 0x165a31ec175154e 0x10840688015051a 0x2bc0ba87430eb6 0x23dc59540d189aa) (w 0x1d2c0ba86170e86 0x344375875b0c4e 0x1d0c08b875a81a3 0x18b4456841702ea)) (q (w 0x8e400a44d581a2 0x189e556885e8473 0x1bac141886712c1 0xf141df80f30c4e) (w 0x1d4c3a4830f10be 0x2afa079c0150972 0xfb429883c58946 0x219c25b802d10b6))))) (q (q (q (q (w 0xf1454f44a3802a 0xf9c29883ed005a 0xf04210863c805b 0x105c26680f2878b) (w 0x5d43a1815b0946 0x3ce1e2874b08ae 0x1d1407980010dd5 0x26c40ba874302b6)) (q (w 0x13543a681750e86 0xe5a000c75b01a2 0x98c00a40d190e6 0x98e154801481e7) (w 0x52135c26b0029 0x92c00a42a989ee 0x93e12780148497 0x52126c24d0029))) (q (q (w 0x94400a40d981b2 0x316062801484a3 0x5206ac0d50029 0x98400a42498492) (w 0x8de11b801484c3 0x5214cc2990029 0x68c00a41a18342 0x9d611d82748347)) (q (w 0x52123c2470029 0xa7400a42ad855a 0xf164e38014853b 0x5222bc9d10029) (w 0x1eb400a44a393fe 0x13de4c98014896f 0x520fdc1fb0029 0x2b8c00a419f833e)))) (q (q (q (w 0x189e53080148a63 0x52316c8ab0029 0x36c00a463d965e 0xbf617e801481b7) (w 0x52322cb050029 0xf2c00a46518f3a 0x1fe03f80148797 0x5232ac9470029)) (q (w 0x246400a45b38b66 0x199e43880148cb7 0x52335ca590029 0x21e400a42b5856a) (w 0x1a0644880148cff 0x52064c0c90029 0x8ec14046859546 0xa064b080148477))) (q (q (w 0x52348c9cf0029 0x158400a440f881e 0x18c631880148ac3 0x52012c0250029) (w 0xe3c00a45f38be6 0xa861508014871f 0x520b8c1710029 0x137400a43f187e2)) (q (w 0xf8e1f1801489bb 0x5234cc9fd0029 0xed404f4015805a 0xed640787cc805b) (w 0x8b412d8beb09c1 0xf7428c84ae89c3 0x6242938378895f 0x17c422587c1112e)))))) (q (q (q (q (q (w 0x1f4a28cc2a704de 0x139c53585278986 0x9bc3a685f10ada 0xa9c25c87d50afe) (w 0x1a9e1168a728d4b 0x1f0228cc5190d49 0x17c405780bb1676 0x12842b646a58afe)) (q (w 0x112c1f087c08943 0x15fc15384a1082e 0x17f443986a505d2 0x8b435289f70fa6) (w 0xba4137874d0be2 0x17c435384b90faa 0x1f54137874d035e 0x22f428c44a18972))) (q (q (w 0x17c448e84a10bfa 0x1f54137874d035e 0x224c2f844a18972 0x1f54137874d035e) (w 0x15142ea45198972 0x1f4c1bc85fb0a7a 0x1d34116818b035e 0x12843ee85190986)) (q (w 0xbc42f884b90faa 0x139412d44a184de 0x2de05b818e84b7 0xde20c7c1af0b21) (w 0x2eba272c1bf0986 0x139444b87c10afe 0x1466250857f0a7e 0x178c2ed80550b29)))) (q (q (q (w 0x150c27085af0c02 0x1f540d787950fae 0x2dc12180b10972 0x14643ee818b0a7a) (w 0x6bc449822d09ca 0x90e25c87d500ab 0x90e12184cf0e99 0x138639284a103ed)) (q (w 0x13961da884f0fa9 0x146611b829904a1 0x2dfc4e18b9f0915 0x298c3de45458ac6) (w 0xf2614383c88aff 0xaae1558bd50b35 0x1194398809d0fed 0x267c3fb404b8096))) (q (q (w 0xbea180c3cd0602 0x12c2f542fb879a 0x100a025c2fb0602 0x78c0818a4b024e) (w 0x275c00741278a16 0x404180c31d080a 0x31c31b83e505c2 0x12c1e68107149a)) (q (w 0xe54007404b85f6 0x120c09a8509082a 0xfec02683b715a6 0xbec1e6831d0602) (w 0x2b5429b87a90a42 0x12c06581270196 0x12e45682fb079a 0x12a026c5431629))))) (q (q (q (q (w 0x2a543d7404b8882 0x1f34267874b078e 0x218c5f98916818f 0x130c3e280c70f82) (w 0x1f34267874b0b02 0xd9c1358680818f 0x31e2c087cd018e 0xacc01f840f0f85)) (q (w 0xfbc25c87c701da 0x233438440cb8926 0x1f3c49489170392 0x9c417e8177045a) (w 0xae40d780cb0dee 0x12e43e385370b12 0x32e267874b0622 0x188c5b08b191679))) (q (q (w 0x161c17e41278096 0x5de20b866a826b 0x122a17dc1910a0d 0x253a180c9bd1756) (w 0x1994161825508a6 0x9560ad860f0c4a 0x1c603881010245 0x181415f884904f5)) (q (w 0x9c437c427b8c2a 0x2a3c3ee431d8942 0x1cf21fdc283051a 0x176c33b81cb0036) (w 0xfec5fa85f512e2 0x161c0d78a6b09ce 0x12e43ea874d06f2 0x6e3ed84cf0fa6)))) (q (q (q (w 0xfc4292858706cd 0x1f6c00d826b099e 0xd9c29282a88037 0x99c3a643678b16) (w 0x12e43ea8367099e 0x162c18e88cf0fa6 0x1f6c235801b0efe 0x174200dc7db0986)) (q (w 0x18042c882678d06 0xfc626787da86cf 0x1dfc41b86b90c19 0x6bc00d87d102ca) (w 0x12e43ea83f10e9a 0x1f4422e897f0fb6 0x7c17c43fb8036 0x7e116854d0e7a))) (q (q (w 0x204c2ed86830a4e 0x24742fe8601117a 0x1f6c25c87d5035e 0x95a20ac3f10e9a) (w 0x105c283822b0bfa 0x7ec0c484d3035e 0xfec156867f09ae 0xfc43a6841504d6)) (q (w 0x1f4c3ed84b90faa 0xfc40fc87c10986 0x1f742bd84cd0f62 0x1f020fdc7db082a) (w 0x105c21088b9002a 0x9ac1f8801b0fa2 0x1f4420a81170fb6 0x93200ac1fb0036))))))) (q (q (q (q (q (q (w 0x18020fdc2ad09ae 0xd9c580426784ce 0x8dc0244367835e 0x1262c482a9053e) (w 0x89c36b80651761 0x1f72113c1af041e 0x12411388e51282 0x1c941788589035e)) (q (w 0x6c3e884b90faa 0xc741fd83f10e9a 0x563ed80150efe 0x4aa024c2390499) (w 0xc7429f422789ae 0xf3c1dc431d8fb6 0xd0c3ed43b987a2 0x26f45098b72879f))) (q (q (w 0x117c231842687a3 0x81e103843c87f7 0x94201dc03b0b39 0x37422a44158342) (w 0x109e266875881bb 0x105c3758a190b45 0x2ba41f280e30202 0x11ac2398469060e)) (q (w 0x374028844f0006 0x10dc26183cd0a6e 0x14621387590af6 0x1d3c093813b0c31) (w 0x130c21b83af00a2 0xc3ac83cd0af6 0x10c2028c42701ba 0x1d6426a874f0e16)))) (q (q (q (w 0x263c1e840dd80a2 0x185c36285870c2a 0x119413289e91016 0x1d0c06e844f08ce) (w 0x12c3ad83cd02ea 0x1d6402884d50e9e 0x161c56985de80a3 0x3763ac80510e9a)) (q (w 0x2b3c06e81670dd5 0x26206ec4410eb2 0x4132c4c3099a 0x1443a680dd0e9e) (w 0x9943a640dd8eb2 0x202a132c75900a2 0x113c028874d1096 0x7e4132875b01ba))) (q (q (w 0x2e5406e41f98eb2 0x7e437580510e9a 0x1d3c2c382650eb6 0x1463ac82650002) (w 0x154206ec4c30eb1 0x12e43ac41f98176 0x40409042658ea6 0xf4c192412180d6)) (q (w 0xcb21e8c5370ae2 0x1c621e9c2eb0736 0x14a41fe84810282 0x12e41a383d08283) (w 0x60008758868f 0x15042898aab0ad5 0x8b451584c087a3 0x1d0c3aa8197016a))))) (q (q (q (q (w 0x231c33d860502ea 0x1d4c247849d0cf2 0x1d2c06e87510972 0x178405f419780a2) (w 0xbf4375815f0863 0x21dc2568955032e 0x19e42e088d3118e 0x1d5424e867b0ce2)) (q (w 0x1443a584df0e8a 0x5d43a180010af6 0x1d2406e8751091e 0x1d6425c8753084e) (w 0x170443b8430832f 0x220a218c67b0cf2 0x14ac1cd8251015e 0x15b42b38a33082e))) (q (q (w 0x10c428f84e703e2 0x1bac1b9815f13e2 0xab417e83cb16e6 0x137c3a2875509ee) (w 0x15ec2aa80510e96 0x1d440ba87430002 0x1d4c213874901ba 0xf2e0c487590972)) (q (w 0x166452987f50d89 0x1a3453d81c516c6 0x8b427786890d1e 0xe6c22e835e8863) (w 0x1d143aa8431083e 0x1d0c2aa80510e96 0x1d4c06e875102ea 0x12ac208435f8972)))) (q (q (q (w 0xe5e1e983970616 0xcec317802117a5 0x28ac48e80c1072e 0x1d2c3a28755045a) (w 0x5d43a1853700a2 0x1d4425c8753091e 0x231c256895501ba 0x19e430285ab11a6)) (q (w 0xd7c28f867b0ce2 0x137c0cb83cb032a 0x123c00080510e96 0x109c3a480dd0ea2) (w 0x3063ac84b90ea6 0xf2c218863b0bc1 0x19a428f8b7703e2 0x30431286291026))) (q (q (w 0x12e40ba87530e86 0x1d5400085550eb2 0x137c3a4874b0e8a 0x3743a88051084e) (w 0x7446e82588003 0x16dc0db8873104a 0x57458d89630b72 0x3064de81c6803b)) (q (w 0x1d3c21383470b0e 0x17bc2e941758002 0x14426f87490e96 0x720cac0dd0ea2) (w 0x1bac4ae819501da 0x179c365817502ce 0x1d243a587450b0e 0x3743a8805109be)))))) (q (q (q (q (q (w 0x1d6421380010e9e 0x1604156856c803b 0x7600e826480a3 0x5b42c689c30181) (w 0x743a180010e9e 0x213c00d4001866e 0x2b34060c2c1003b 0x374178870481bb)) (q (w 0x158c5f340dd864e 0x374408816d10c6 0x5b42b140dd8b0a 0x5d62c286530c9a) (w 0xdac06e834309c1 0x5b435540dd82ea 0x3720bac43f0b0a 0x9b400040dd8f0e))) (q (q (w 0x5d440880c0832b 0x30430f82fe8183 0xd0c12140c182ea 0x65e0ba836b0182) (w 0x54437183ab1759 0x1f340e3c82b029e 0x130c0ba80c10b0a 0x20cbc19708ce)) (q (w 0x1ed45b5826f0aa6 0x65c2cf87c50fde 0x65e060817501ba 0xdac3e68467038d) (w 0x71e06081750b0a 0x41378b6b09c1 0x7da0f8c84f0bf2 0xed4159800104de)))) (q (q (q (w 0x65c0ba81f10e42 0x99606080ed038e 0x133c3a481ed0f6d 0x71c13284b90f5e) (w 0x3040ba80dd032e 0x1c4c25c8b348183 0x31c43682fe82eb 0x65e42787af076a)) (q (w 0x1f6c00d82430df1 0x119438941c78686 0x1b8c0bf842f03db 0x1f34060882b02a2) (w 0x90e0e388110e0a 0x71c12182a7024d 0x2d242fc8b528487 0x1cd2132c3b10b26))) (q (q (w 0x3045a48b5303e2 0x13cc165848a83e3 0x413281f10886 0x133c1ce84c308fe) (w 0x204412182f116d6 0x3060608585038e 0x3cc15a80d90581 0x20440b9801d11c2)) (q (w 0x103c3e6401d8182 0x196a0e3c0c10582 0x71e0e380c10b0a 0x1484233899f0281) (w 0x40c45841f18a52 0x24009834f05c6 0x14a40f884f303c6 0x374316856d0a42))))) (q (q (q (q (w 0x218c060801d054e 0x179200ec4470b0a 0x7da06ec25f0556 0x74392836b0be2) (w 0x3040e383d7109e 0x3061a183f0803b 0x196a081c43f0cad 0x1f6c2be836904ea)) (q (w 0x21b427241c78132 0xdac17f80290972 0x4193801d038e 0x2640cb41c78182) (w 0x419381c70036 0x3b4414401b8182 0x2e4c48e40c182aa 0xe4a0cbc825109a))) (q (q (w 0x26320e3c8510b36 0x25cc2ae40238046 0x7c6032831283c7 0xccc19680190075) (w 0x200c21083b48033 0x1ec201dc4a90972 0x6e26184cd0036 0x1be4261803d007d)) (q (w 0x7de00d87d1002a 0x45442882c512f9 0x126c33d85c10bba 0xa14145856d09ce) (w 0x19c22581f70506 0x1ec424783f706f2 0x130c26687d3007e 0x12e43ea87950fae)))) (q (q (q (w 0x6c3e8815f0af6 0x6e00a86f9037e 0x7de03389971075 0x6c121c4cf0001) (w 0x99626380008037 0x15ec2b485210639 0x1dfc153801b0efe 0x130c014426d8036)) (q (w 0x9b426780010896 0x1be400d877f05e2 0x114197401b802a 0x52a022c0590053) (w 0x1b12043c463010e 0x285c2b9426d8b96 0xad600d87da8557 0x3cc22b829f0c4d))) (q (q (w 0x40431542c181b2 0xb0616082c581e6 0x35606a80f315b9 0x3cc06a829f0789) (w 0xb2e44c849e81ab 0x5cc17fc6550f51 0x1a8a189c0f3081e 0x5406a83130caa)) (q (w 0xbf2189c16501e6 0x543f2831d8b12 0x163410d82d4866f 0x5cc26b8aba8437) (w 0xc4e0798313066e 0x1a1219bc6370e61 0x93a1afc4d7053e 0xa82127c0c50472))))))))) (q (q (q (q (q (q (q (q (w 0x68c2f942a18b06 0x364162835486d3 0x137435e42c581e6 0x941aac82d05de) (w 0x5940cf82a10fde 0x1cec07984d7053e 0x134426787bd0f9a 0x281203fc31300fe)) (q (w 0x5c4472419f944e 0x1cec07982b91356 0xb4411b81f482e3 0x5941af82a905aa) (w 0xb6417f41f581e6 0x12606280488553 0x3cc09089a50dc5 0xb1c15487bd09ae))) (q (q (w 0xb143e6842103ea 0xda407980490f52 0x8dc10f82ce8093 0x9402484d7049a) (w 0xc4c00a80f302e2 0x12614f87ef0e76 0x40607f81010f51 0xaa20b8c2ef0811)) (q (w 0x6240b887bd02ca 0x5dc00080f306be 0x5406a82c10f9a 0xc4c03f80490926) (w 0xa84012407f8dc6 0x5bc15487bd06aa 0x35416087cd00fe 0x54079873b0092)))) (q (q (q (w 0x12600a831d0626 0x93203fc4e706e1 0x132c00040d58a56 0x1261a1804881e7) (w 0x2037c06f0001 0xbe20b7c22d0712 0x2d2c33880bd11a6 0x1b220b8cb6f05ee)) (q (w 0x5d40bbc4450762 0x5c43f08347137a 0xc9c02484b902ca 0x5426780010b12) (w 0x26fa0fac27f115e 0xd1c4de87350b26 0xc9c0fa87df02e6 0x542c484c304fe))) (q (q (w 0xd445da41f5915e 0x5c43f98318843f 0x40fa821f0002 0x12425c82b9099e) (w 0x3fc38f41f584fe 0x262c3f8421f8972 0x133c26189cd0002 0xfa43fc827f064e)) (q (w 0x1240fa884f002a 0x9c415241f58972 0x9361f481f50f9e 0x1efc26780fb02dd) (w 0x12e402487f9099a 0x3ee114824d002a 0x1f1426783c70001 0x3ec1da827f0986))))) (q (q (q (q (w 0x7d4024824d002a 0x5e42f480dc81f7 0x17c03282890bba 0x19f4179868701ee) (w 0x8b41878bff102e 0x17e53584eb035e 0x32e0fa80cb0029 0xae4267805f0001)) (q (w 0xed43e480fb0092 0xc440fa80cb04fe 0x78c564405f83ea 0xeba065c8bd105e) (w 0x148c0b280d313ce 0x162426182710a7e 0x17e13f832700be 0x3760c888fb1569))) (q (q (w 0x3de40e8b63057d 0x11f207dc9e31091 0x57c36c416f82b6 0x58437d41798d8e) (w 0x13d402841e382ba 0x13343d441f5888e 0x1194233834e8453 0x27dc08589ec849b)) (q (w 0xfc0c8822d0566 0x6f4184410b8c72 0x1ea20dec4b90986 0x197443687310972) (w 0x1cea138c2e10002 0x1a6c138827f899a 0x9fc170427185c2 0xaa626187a8854b)))) (q (q (q (w 0xb842aa81bd0f51 0x4ec50941bd854a 0x1cfc2c0810302fa 0xaa41848307037a) (w 0x9c2081c2e1054a 0xb8425c8337099e 0x2081c7a90206 0x1a8c17484cf0216)) (q (w 0x1cec25c869f0206 0x17c3d4410b85c2 0x9c63748185037b 0xb82085c2e10216) (w 0x12e44b5427184e2 0x1a8c13882e10e76 0x1ea4261810b0206 0xf5c56d8ac28207))) (q (q (w 0x9fc04c410b8206 0x42c08181810d36 0x13dc12681408133 0x14dc1ce84470a62) (w 0x1a8c2c0873b0972 0x18e432e85f9007e 0x1a6c0c281030302 0x264330884f0452)) (q (w 0x1cea04cc6950002 0x118204cc099099e 0x1c842c1810315b6 0x1ca2085c0990d2a) (w 0x1cec17885f90be2 0x426787a88283 0x6f43508141030b 0x40c0c086390216)))))) (q (q (q (q (q (w 0x1bc204cc6950132 0x1a5404c82e50206 0x50626880008217 0xcfc1a582291785) (w 0x260a0c0c099068a 0x6bc31c822d177e 0x2b8400084c30806 0x5d433082e505c6)) (q (w 0x1aec38985370af6 0xcfc34a834b0216 0x2dd20bac099068a 0x17e412141bd838a) (w 0xd1419f834b0e26 0x42c33081810132 0x130c31c81750d42 0xd1419f834b0e26))) (q (q (w 0xbf431f41758132 0xb94171857b0a6e 0xcfc34a834b0d76 0x5d40858099068a) (w 0x42e0f181788133 0x33a0bac16d0c61 0x111c02840cf82c6 0x5e626c875680a3)) (q (w 0x2220c0c4fd07d5 0x6dc07e408985b6 0x6de26c8a7681fb 0x12c20e2c5431451) (w 0x88c00041e382c6 0x8a625e80008447 0x2126c26f0001 0x894000426184c2)))) (q (q (q (w 0x1ee03d8000844b 0x203bc0770001 0x9a400041d183a2 0x60e0df81828003) (w 0x9e20d2c1bf0349 0x6fc13a4269837e 0x26604c87a8837f 0x123c4f088d516c9)) (q (w 0x9c602c877084df 0x4d429b84691221 0x12e419b83450696 0x165213ac1070f52) (w 0xbb407e8a990326 0x1a6c1e081c304de 0x150c0c784fb04ea 0x133432e860b05ae))) (q (q (w 0x130c31c848f0132 0xb9408186910cc2 0x6140d78107066e 0x3f63d484b90d3e) (w 0x18e425c89170d3d 0x3f404c828d0986 0x1ea402f866d030a 0x64e266865c81fb)) (q (w 0x3f435085f90f52 0x70c15486388387 0x7da0e1c7a90486 0x133432e81af09da) (w 0x90c26186390322 0x12e44c6869f015e 0x198407e86a10206 0x1cbc60041c38386))))) (q (q (q (q (w 0x1ea20e7c1cf0396 0xee413941c38386 0x11040b680330d56 0x1a72019c58d0206) (w 0x250c5b385a90a8e 0x123c312864f01d2 0x374109830f0cfa 0x197431c8067081a)) (q (w 0xefc26684c30486 0xb5c25c82730d3e 0xa340e1869b0c16 0x1a84019866d0132) (w 0x11041f680af01fa 0x1a82019c7a90206 0xcc35180fd04ee 0xce0e1869b0132))) (q (q (w 0xc3c41a850d1031 0x88c12682f10b12 0x198405d81c30d36 0x1a7c07e86a10066) (w 0x2e7434d40dd8972 0xcc330828d0386 0x19b404c80fd0d42 0x17e40c9409981ba)) (q (w 0x1ea404c84c30c72 0x3f435080330cc2 0x197443682428067 0x1a7c07e86a1099a) (w 0x161c29f40998972 0x26604c87a881bb 0x1a8c20781530cd9 0x1a841548185007e)))) (q (q (q (w 0x1ea404c869b01fa 0x3b435040998066 0x19c04c896301fa 0x6140d784cd0cba) (w 0x1a843d484b90d3e 0x5ac4ef409981fa 0xb2074c081044a 0x13343bd402d844a)) (q (w 0x117457640fd85e2 0x11ec22d84788207 0x1bfc02f8784830b 0xe6444241938972) (w 0x107c14585131466 0x125c4aa82af125a 0x21cc40985070d5e 0x64417787e504be))) (q (q (w 0x1fec17782548387 0x25f413888a683ef 0xa1414581f6844b 0xcd41cd83bc83ef) (w 0xbbc010862103ee 0x175c11285a90c4a 0x1fec05a82850516 0x8940228145017a)) (q (w 0x2d417787fb050a 0x18942eb8145017a 0x16401481ca808b 0x8fa014c6250bae) (w 0x8bc3d187390856 0xcbc489839b06ea 0x6441778ab50666 0x2d405e859b0042))))))) (q (q (q (q (q (q (w 0xcd42774059828a 0x19dc5b7892d062e 0x8bc11f85f5086a 0x72e0c882ef03aa) (w 0x12cc284850516f1 0x24b42ba848d09ce 0x10d433b8803055e 0x644177873b0bea)) (q (w 0xc343fb853917ea 0x69c185801506e6 0x8431081cb044a 0x64401481870d16) (w 0x2f42eb804505de 0x97c3fd8145016a 0x17d45ae8944834f 0xef439e86770c8e))) (q (q (w 0x188419581a70e72 0xa402c81450042 0x189402282ef0322 0x16612f87fb0bae) (w 0x16ac33b8a7f047d 0x1ce41ed864b0c8e 0xcb41e983990f46 0x114014802100b2)) (q (w 0xbbc3fd825f0c4a 0x70c0a280bd0322 0x1664d5889a808b 0x7b20d3c28d1591) (w 0x11c04d41c388ce 0xc0c4c64047813e 0x7b61c883868397 0x115a0cfc19f1601)))) (q (q (q (w 0x6fc12141f78606 0x9c011422594a2 0x8fe14482408047 0x1dc0e8824f0131) (w 0xe141c641d180de 0x88c0ca88e48483 0x9362738b4c832b 0x93e3e7838b0e0d)) (q (w 0x4c00780090131 0x22007ca130013 0x10cc0074013937a 0x5dc004400f937a) (w 0x5ce0b989bd1386 0xce03780770065 0x62037cb630675 0x26200cc0b507b2))) (q (q (w 0x1e0088007001a 0x89a006c16511f9 0xec4004401182ce 0x5de11b824a80ef) (w 0x1052113c1631535 0x10940bc425584c6 0x8ea0bcc55d0ab6 0x8b40c54263815e)) (q (w 0x9be14684708317 0xb2031c063042d 0xdcc004402d8106 0x7540db87d8842f) (w 0xa3459187e683ab 0x52c052812e84e3 0x160c0ca40a5829a 0x11bc07b8738825f))))) (q (q (q (q (w 0x26bc2bb40f788b2 0x53611785108297 0xa2c45f8217113d 0xa0c14281fd0506) (w 0xf4003829b03fe 0x1b141008a5a832b 0x116427f8577118a 0x181401b81b883fb)) (q (w 0xdfc3378a19120e 0xe644328185135e 0x2d8c5ba889f14f6 0x6e6477828b029a) (w 0x28ac0da82670b5d 0x165210bc22d135e 0x2b2c30040f581ea 0xde1a980370086))) (q (q (w 0x85c021c2290fed 0x23bc0a6828b0372 0x107c12187a70ff6 0x19bc0c2414d8832) (w 0x2d8c44f84c10732 0x28b20c2c2850516 0x18a4362801908da 0xdc30086050546)) (q (w 0x1ce401083530366 0xf411e818503fa 0x1fec0a680b507b2 0x106420f82430f4e) (w 0x640a087bc8033 0x29200cc24302b6 0x231436282030b96 0xde0e984fd0296)))) (q (q (q (w 0x11641cc84fb10c9 0x52e295856a814b 0x8b4228840b0e55 0xa2c0518062829b) (w 0xf40608477120a 0x24ba051c15f08ba 0x7f432f847916c6 0x280c21684590732)) (q (w 0x11dc10280a2830b 0x6141ac839b0706 0x1e9c3fd8555029a 0x2c8c38287bd02be) (w 0x10f200cc0190f9a 0x50400c40a3840a 0x26c440140198486 0x1af200cc019029b))) (q (q (w 0x620c2c5730196 0x2b9c39e40198486 0x244c23b41b38322 0x280c21683990c6a) (w 0xd641cd89048373 0x1c8c1038b6c83a7 0x7f4051838283fb 0xa1414587bd0147)) (q (w 0x74c0dc8339007a 0x1e9c3fd803d050a 0x26c422783d702be 0x7f600c87bd00ce) (w 0x38c116835717f9 0x22b443f87ef015e 0x105c22781fd098a 0x28a0fec7f70032)))))) (q (q (q (q (q (w 0xa140e981b90672 0x26c422e803d0516 0xf5c0af87a70ff6 0x7f451d87bd00ce) (w 0x2412051c0190fee 0x6e60dc853306b2 0x39430a85c1038d 0x235c15586c501d6)) (q (w 0x2940dc85490816 0x19c0af803d050a 0x643de80e588ba 0xf5c4d887a70ff6) (w 0xba41fa40eb8146 0x1fbc05783e5091e 0x28c07584c5115a 0x28e1e68019082e))) (q (q (w 0x28e05189570f99 0x26c43e68b231005 0x112075c0a30e0a 0x1163de846b07de) (w 0x12ec02284b50fdd 0x3ac05187050032 0x28e26287ee808b 0x1f2022c0450fed)) (q (w 0x2544362407d82c6 0xa2c14289af140e 0x106400c87a7007a 0x11602280eb083e) (w 0x2b0c01784c302f5 0x1c26683cd013a 0x1e8420c819481d7 0x105c3f9857b083e)))) (q (q (q (w 0x1fe407583b50972 0x12e44d8846b082e 0x84c55240eb808a 0x3dc5298577135e) (w 0x2094302860d0d8a 0x20f207bc1af123a 0x29ac0e4891706ba 0x1f3c52a829b03fe)) (q (w 0x1c20b80af115a 0x105c05788ad0622 0x89416e87068373 0x644d880450572) (w 0x196410441c781d6 0x71c16f87cf14aa 0x11407581b9082e 0x1efa0dcc0191362))) (q (q (w 0x1fc438384c501ca 0x3ac11287ab0ffe 0xae400c89b1008a 0xb7c18840e58372) (w 0x11420b81b901ca 0x105c3f5819481cb 0x130c5e5841f0832 0x3da0cac25f0af6)) (q (w 0x1ffc12f841f0832 0x11407580e5032a 0x49a00cc0191362 0x1f140be800f0276) (w 0xd940d940458fbe 0xbc1748307015e 0x13341e68ac3115a 0x23fa072c57b0986))))) (q (q (q (q (w 0x2dd418d86d502ba 0x1f243e187af0dee 0x6440ff84cd01ca 0x15ec14d84c3008a) (w 0x2a43f04045800e 0xb7c06387c28153 0x90a063c4b90152 0x12e405480c7008a)) (q (w 0x31e0df88a0808b 0x15540cc86350089 0xd1a022c019082e 0x1dc072c58706da) (w 0x1de0f28587165a 0x612075c2df0f86 0xf3404e844f0a86 0x26ea07bc007051a))) (q (q (w 0x24070848701da 0x1bdc0f2858701ca 0xae407580f70f86 0x3de1468bcc81d7) (w 0x114075c0eb0745 0x1f7a022c019082e 0xd8c0fc415d8bf2 0x90c2618bdc830b)) (q (w 0x16e20cac4b90152 0x66605d810d0692 0x1bf4363819111fd 0x22c407181990dea) (w 0xba41848003064a 0x243c0a7813d06e2 0x15941418b2d0916 0x13cc45f83b101c2)))) (q (q (q (w 0x7941ce82430012 0x15ec26681950986 0x6420b84b907ae 0x7540bc4003808a) (w 0x202c0e2854308c6 0x20bc30686c50316 0x20943028bbf117a 0xa340d7891d0bfa)) (q (w 0x90c25c87e10f32 0xc1d18425083a 0x1ad2022c0450032 0x53c227828d0a86) (w 0x241d884810916 0x105c0f2858701ca 0x11400c80030746 0x160409d800e8007))) (q (q (w 0xfea022c17d024e 0x2f6412286b506ba 0xa3438287a70ff6 0x1143e641278a86) (w 0x4ee00180190fca 0x4ec4018019024d 0xd2430741278006 0x8541b882bb05d2)) (q (w 0xa0c18086e3027a 0x22fc27983b101c2 0x218c19e8bd90e26 0x1ef209dc5810e0a) (w 0x9940a087ef030a 0xcf438980e10dc6 0x1c1409d858110c6 0xb0c4b6857e8277)))))))) (q (q (q (q (q (q (w 0x49c5ec882a827b 0x1ad2093c0030e0a 0x70a0bec6e302ae 0x160418084850762) (w 0x23c0ed823a830b 0x1b04023809b023e 0x98c07b408f8106 0x26e15c820f0442)) (q (w 0x26c023808f17b5 0x5f440182b90106 0x2141d885430202 0xa3422784670386) (w 0x11e0b381851006 0x18344128b010421 0x120c1dd86e30e2e 0x59c0c28803008e))) (q (q (w 0x5f403d802c808f 0x59c22781c30a86 0x118c38d402d851a 0x26ec49d86b50082) (w 0x55c11688ef11ce 0x120c1dd86e30a86 0x200c1468047005a 0x1e9c16f87cd030a)) (q (w 0x643f2812702ce 0x215a001c003082e 0x16d427383b514d6 0x155420b8225169a) (w 0x662618243099a 0x1bfa016c5530df9 0xb425c85f902e2 0xc07e82430032)))) (q (q (q (w 0x9f437740198986 0x5ea016c7810f1a 0xb426182f1064e 0x105c1e68ac3005e) (w 0x1f0c13e86f6805b 0x64001802d0f9e 0x1e04210878c805b 0x10840ae86fa8083)) (q (w 0xbc4121824f011f 0xb41eb80410986 0x1df2016c0030032 0x1843e240418082) (w 0x90c26183b50dee 0x105c016809d0006 0x90c127808f000e 0x6402084c305e2))) (q (q (w 0x105c016809d0006 0x1c9c48b4019800e 0x232437b402d94d6 0x117407680fa811f) (w 0xc3c5890d0a82 0x1c1400187e51356 0x255c382409b8032 0x643f2809b0f9a)) (q (w 0x27613e88028137 0x27207bc27d0e09 0x643f287050136 0x1b8c1c087cc8033) (w 0x105c0b680ef001e 0x1e2c00c858d0e0a 0x200c38285a70006 0x64001878b003a))))) (q (q (q (q (w 0x241d887768137 0x161c20b81e501ca 0x90a00cc0190136 0x1bbc3c2878305ba) (w 0x26c25c84c30032 0xa9c02c40198006 0x101a04dc78b082e 0x104c389409d8826)) (q (w 0x1b8a072cae90802 0x404594842902b2 0x50c09680e501c6 0x14e4592825314da) (w 0x11741168a6b0fee 0x5fc5a6816509ce 0x4bc04d87ef054e 0x6420b88031356))) (q (q (w 0x26e3f280030f16 0x26c21082df0f99 0x26e00c84170fca 0x26c072c58d02e5) (w 0x26e00c80030f16 0xb43c140ef8486 0xb7c02089ab0986 0x64c02f841701de)) (q (w 0xc00c81070136 0x105c00c809b00ee 0x2ec22a87cc8007 0x1c143f280c1015e) (w 0xb64748ac88033 0x26e22484390011 0x30614482910bc5 0x6440180f70fc9)))) (q (q (q (w 0x8041cd806e8033 0xafc161847b07f2 0x184c337891d11ae 0x16fc2e08825109a) (w 0x11ea037c15f0b6e 0x184c50488770736 0x2a2415f8931116a 0x184c5a340ef82be)) (q (w 0x22dc2d140f78b7e 0xbac0db40fb88ba 0xf741f085590786 0xff207ec873105e) (w 0x1484294824103da 0xa5444d89c90aea 0x47e00382a709e2 0xdea093c00703cd))) (q (q (w 0x1c050412f800e 0x56600385a48143 0xa8204ac0070129 0x1c0f1415d800e) (w 0xca42ca80c0800f 0x16ac0cb89f50236 0x192c32086050b82 0x165c11682ef07c2)) (q (w 0x3f2060c5430176 0x2bc419185fd08c6 0x1e9c3fd85430182 0x2ec3de85970522) (w 0xc0b6800f0f9a 0x642c6801d1006 0x3a060c7050f16 0x5b42a240fd82da)))))) (q (q (q (q (q (w 0x1e2c2c680c10237 0x8c447940c18032 0xa34382800302e7 0x1f320bdc8030182) (w 0x6422380450276 0x5ca00cc17b0182 0x35c0e540c1851a 0x2c04512860281af)) (q (w 0x49406180328277 0xcc00640c38252 0x59406180ff0202 0x6408388530032) (w 0x24a4401400d8f16 0xce3fb81af1646 0x200c061c583023d 0x1f340b887ef1252))) (q (q (w 0x640d7822d0066 0x343c587bd0fee 0x77c1ea80068067 0x13f4068889e800f) (w 0xa1405285150cca 0x27c423a83ad0516 0x56c22e803d0172 0x53208fc7cd01a3)) (q (w 0x47c092c0191646 0x1ef43fd87a70006 0xce3f280330fee 0x28a07ac0f901e9) (w 0x204c2ed8683003e 0x95c2fe8601117a 0xcc0a0822d035e 0x23c40d340338fee)))) (q (q (q (w 0x2dfc0c28803051a 0x48c0578a6d1662 0x28e00c81670006 0x28a08fc4470309) (w 0x1b8c03d80e90202 0x340018afd02ae 0x640b3811f1006 0xca051c03300f7)) (q (w 0x1ada074c01901ca 0x200c14688f312a2 0x28c074878b023e 0xcc0b387f70006) (w 0x4cc48140338032 0x2d407c86150b96 0xa2c142866f017a 0x27c423a84951432))) (q (q (w 0x1fec3d3845d007a 0x49401ec7cd02b6 0x363f2800d0006 0x14041cd8a850af1) (w 0x272051c693077a 0x1c4c1968143164a 0x28c1b983990aea 0x2fac12c862101c6)) (q (w 0x1af405781870042 0x51401485fd0c4a 0x11740c882ef05f6 0x1f3425a87ef045a) (w 0x2c8c2c182a702fe 0x1fec3d3800307de 0x59401985390952 0x2ccc0e740218032))))) (q (q (q (q (w 0x20bc12c853d01c6 0x18142ee85ab1026 0x20b41cf86c50d7a 0x1fbc11681910ce6) (w 0x1fec00180d3096a 0x200c00c81650066 0x1f94006878b0042 0x13242ae40298f7a)) (q (w 0x1af4439882f0562 0x20b42a181ad0732 0xc11689290ce6 0x1f3401088030ff6) (w 0x1f94006878b0052 0x4943f2400d8f7a 0x1f94001803d001a 0x8603d800d801a))) (q (q (w 0xe54296820b0375 0xc7c23383210053 0x840238b7f0a06 0x6400680e50f16) (w 0x3601984bb0066 0x1994071854f08e9 0xac200cc5a1021e 0x12e4054402181e2)) (q (w 0x32c0848b8a8067 0x8b42a18afd005a 0x1a1c257402d851a 0xf64a881af0c96) (w 0x8fc05b80e70b1d 0x21bc12d84fd0316 0x19c11681af007a 0x9bc57d40478176)))) (q (q (w 0x97c068407b851a 0x1fe40ce87e8813b 0xf43e240a38dfe 0x2a6121800c807b) (w 0x1fa42da805b0ff1 0xbc425c87f30326 0x16d43f8405b8986 0x16d438340b5801a)) (w 0x2a400680b500c2 0x34261805b06a2 0x17e43e3405b8152 0x2d625c81930fd2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136901613223976),(1,14429167669),(2,10201784453),(3,4990042279903524421793342460952721),(4,14631420108),(6,16644759605),(7,1153045214095122592),(8,1013411081496887348),(9,9445746395516646293664),(10,14362550358),(12,3122443284759063344004131636311766323207282708),(13,139104932773974),(14,16980385985),(15,886472673890805450350734516265),(16,6896281736338326593710250480820244),(17,118211795296389),(18,138548733771828),(20,4827785481977516082665799946387497),(22,64383048089990496883482649),(23,120960574963845),(24,7637744768020833730696),(25,139104931856480),(27,46857376172367391662708058796509749280),(28,980563370873363775201135149088),(29,1135034113918247005),(30,4624914309458498376988560822968340),(31,8412152194057900466201),(32,9298167936027263213632),(33,16643833896),(34,139103322169557),(35,2535563674878021742444052889280537),(36,12953264180),(37,123709488275657),(38,115457027923128061063020588),(39,126457260597391),(40,139104060448820),(41,37783433323410446352719904),(42,616558824216375890056673828889),(43,123622995615123215392964633),(44,1139536614571606080),(45,532378599572174904991473467445),(47,16711688345),(48,3800484177934461247513),(49,1480779323962796200058800211902473),(52,178283314408939000453610389508),(55,5699619571234293545110837314101273),(56,7933005263191407755399),(58,7674750854956036792453),(59,1121520017039089817),(60,562985691508899862),(61,563000535318700073),(62,905307647808536721),(63,8117504253867792105581),(66,123708816695429),(67,1288072926284955665),(68,252565763055637102942576877574),(71,9298113859840010592280),(74,12483698833),(75,2150190459327278751536607739977749),(76,9798992004),(77,14832804046),(78,262474421747438423179377778741),(80,9445746381770670342318),(81,623991301446859400563223175221),(82,463924093235306528),(83,871594416375427377095636434969),(84,14428839976),(85,15385147566807593812028),(90,616563056157716305314033606697),(92,67076719607873),(95,46525130010744942251767835077227315225),(96,563000535318700057),(97,1139547060536271041),(98,84122639949876),(99,77380439902264457739804713),(100,139100570148916),(102,170431215198249),(103,84122707042437),(104,2150190462955015562685462830653493),(106,1130506872912248884),(107,1031442526463271045),(108,117108257234996),(109,1031425481684066356),(110,136905708282040),(111,14295408692),(112,140752589529233),(117,623997043549638388349567246389),(119,17614238565684722087987488690110930948),(121,16711983144),(122,218257487486980),(123,1265580219130355744),(125,68725987049497),(126,1153045214095122625),(128,1117010915356762244),(129,53332488495129),(130,1022575953061265276101084954668),(133,1008889889078911009),(139,68725987049537),(141,9445849982156366487745),(144,64986551926765506207555719),(147,12483674284),(151,1139540462862188716),(154,1121520016703037492),(156,7674638250120938897544),(157,3800466178929114554400),(158,614078708174822272715192475668),(160,1646632),(164,116561655931021),(165,1139540462862303411),(172,67103316016415098771914884),(174,1139516820946157620),(180,1153027620096901265),(183,123155503390753),(184,3800484189480675614761),(186,1121520015226945588),(187,846779546632224820),(188,7707625171273383336068569576620076),(192,67077122334767),(193,126455045472297),(198,3984960646211441106985),(199,67077592113193),(205,10773348927599706152964),(207,463924642386976809),(208,125905692565556),(209,125905155432500),(210,1026915284114505769),(213,56631359103001),(216,1013431976714698945),(219,32946918338680239438708780),(222,1000287592077259703078984523826),(225,1117016417613045964),(232,828746453270036520),(236,1071986468787331217),(238,1564845),(240,1573055),(242,1121520017039089871),(247,1603336999258267693),(248,2693517391279912386577),(250,139103321825332),(251,8449577176787116400692),(253,1139511872741122100),(264,563006032876838953),(268,11216408561937858002960),(269,8301904131263823208608),(271,1121514518138265747),(273,12953460776),(274,9335174015814634504245),(275,8117490733720175542417),(276,1892392),(282,11437458731452430729220),(283,12550823988),(284,12013690932),(289,2039848),(291,103916265316404),(292,101715899752500),(293,846777896962129972),(294,139102986444909),(296,846774597487591476),(298,1031422182813761588),(301,1844845557902167146504),(303,67),(304,106115287646248),(306,1876008),(308,1116998273120534569),(309,136901614051380),(310,3137823),(312,554662125221656728397125492789),(317,1072093554632549874460981985302),(320,64383048427813253481136180),(331,4612122918173676929041),(332,12685107252),(334,9445602261634053832756),(335,12953559092),(342,16980090932),(346,16980295766),(350,14020966716627682336813),(356,12544240880419607224340),(357,881489781753500150139776958500),(358,138555177050236),(361,1153027620231151761),(366,463926290513469465),(367,120960709206169),(371,292760365736050696),(376,16711688264),(378,136354073288905),(381,126034243351505880654192681),(382,1153058408234164276),(386,954875284611965060),(388,1026937276696404100),(394,463893303755218952),(408,136903559790678),(413,15053020595190753755202),(416,60480052568105),(417,87),(419,1121520016971981000),(422,32644723813294625893433412),(427,27716730902),(429,1135037413527888044),(432,77379554427031419408810008),(435,60480052174889),(437,16644751572),(439,12986944727637813633041),(446,13134644785966536564809),(455,138546787024920),(464,68725986607129),(465,138555176222816),(466,123159665344608),(467,292756517445337105),(471,8412674679794329354372),(473,153935990169608),(474,14227914836),(484,15089999660526313381934),(487,2031830),(488,107603732989098573951705156),(495,1117016417478811854),(497,71637304380335269904613428),(505,56630687973417),(511,122060220711062),(514,1013428127551529110),(519,1121520016703365172),(535,139103322226833),(541,139104060399804),(542,4095636594410358423596),(553,1585320401255964704),(571,53331683188784),(579,105562780213273),(580,8412674679794732433556),(584,21542969438),(588,9297843613623650787352),(593,139102516822068),(594,30528070408622418444886021),(603,1032498819066385770107799896116),(607,68725986992193),(619,10268876852),(625,3800322039550977507336),(635,139104932700212),(640,1648378493358686254),(652,102815344263220),(653,495452590638014502),(655,13134568225872584286281),(666,6510215193),(669,846777896961876020),(674,9445849982156366487712),(687,15385071002865149583433),(688,9482766002593492795444),(695,3800358069446904061959),(698,139104865722574),(703,84633957858827069777190932),(717,1823994134176776196),(721,193520556802073),(726,136904298954897),(728,136902620020800),(729,6789122479187865673780),(733,3449113),(735,3514649),(737,8265109703064537825376),(738,3350811),(739,3383583),(740,1010196854899879905402200621122),(742,120960709206068),(743,3252517),(748,1589797059492626440),(749,3481897),(750,3547433),(752,12986944723789791436832),(760,136902151184436),(763,123709488275508),(767,8539156908491013134474557767491606),(770,3547447),(771,37480611392548597437677612),(778,3547457),(781,9187491968584946090036),(782,959382182773956756),(788,3481929),(791,14942340130748496445506),(793,14610298737421724516418),(798,968358592548855860),(801,15385147558010427047996),(802,990910129816936500),(804,10330559509787341668357),(808,139103590686772),(819,139104999972916),(826,14056905429558061867081),(831,1139511871801598004),(833,3481959),(844,120960574963764),(857,1288081174836748302),(858,549490835948273696),(872,1261089810957910024),(902,1121518367436087446),(907,175926222856209),(921,136904298913976),(924,123314344747336099095494722),(956,959382179619250228),(967,1117019166727536681),(968,20804157465),(969,1585388571379613728),(1027,1139548160517644476),(1029,25636610142),(1033,3416421),(1038,1441187618040913952),(1039,10920801290145732263953),(1042,3383607),(1044,238708374114582548),(1046,25636610145),(1047,3416445),(1051,1441205211434917905),(1053,10920936402532599889945),(1058,138003474981012),(1062,3383679),(1063,712789),(1073,1153060607929049303),(1075,101715093651496),(1081,3416405),(1083,3514721),(1090,67076719509569),(1093,549499632041197600),(1094,2629943),(1095,6308716582),(1102,1153060608666992819),(1104,140754200223928),(1110,120960709206164),(1117,139102516822164),(1118,3416373),(1119,140754468577468),(1120,1261025489527685125),(1121,24181209923189713613799432),(1131,25636380763),(1132,25636356147),(1153,175928370536496),(1157,67076517937190),(1163,463926290983329833),(1169,1873550777609060384),(1171,27717787773),(1173,25636380731),(1177,15385147574503101579341),(1178,4612122914324849532953),(1179,8302034753246813429905),(1181,4612235516959917572128),(1182,563000535318757408),(1192,238051180060713),(1193,23689838630),(1199,20804059161),(1218,1819512526996881452),(1222,118211795779732),(1226,20892868616200),(1231,1040455223410835663),(1236,35736678244360),(1238,8191322730618124664967),(1244,2924825),(1246,1153045214095073440),(1262,2535563671855448907461402672087084),(1268,68916815457832183499653268),(1269,1261054627055607827),(1272,53332421550112),(1276,414377897109954580),(1277,9150485837116099338265),(1283,25636487265),(1292,23690199062),(1295,563003286044246048),(1301,170431214927919),(1304,2398346963153747869704),(1306,37480722203630075017445425),(1308,262470492148165809933201719312),(1310,1639378441399271473),(1315,2695489),(1316,136903627645112),(1327,29319919442340773223342088),(1330,1441220604597854240),(1335,210014908981327),(1336,25636487227),(1338,8389320742),(1341,14942340134597927993410),(1352,3800322039550977507350),(1371,828746454007996425),(1373,828750302635262087),(1377,120960709206212),(1384,10330613566177009647636),(1396,1108003719927685270),(1397,170431214854169),(1406,563000535318700064),(1408,170431214952489),(1411,175926222913561),(1421,10330505479785952755729),(1425,139102651064473),(1427,138003609215111),(1429,175926223011865),(1432,1013428127551135879),(1455,5839167526),(1461,1139547610023649464),(1463,107598198429891477224464425),(1466,14905446628856040955950),(1470,864770299802419233),(1471,136354543149262),(1474,6510272597),(1479,123709890871443),(1492,74961075566961964868476944),(1497,12101501001654058950673),(1500,1139547607807819828),(1501,1117003218775326857),(1508,1892424),(1511,423374103127572512),(1515,9150274191577006022788),(1516,136349642924065),(1521,1026935627428962436),(1530,1387164214594281513),(1532,1117002668414541833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2670142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x96c32584fb0041 0x19c05d8951007a 0x8b437e87eb0f8a 0x5c437b4021835e) (w 0x2d401082dd007b 0xbc4054800300b6 0x1f7a010c00d0986 0x162407e405b80c2)) (q (w 0x1f8402d86fa80c3 0x1f12030c4b900c2 0x7416687eb008e 0xbc405a805b05ba) (w 0x1bf2023c4c300c2 0x18405a8047007a 0xc01082f10986 0x1e32010c0a9001a))) (q (q (w 0x1bbc001822501f6 0x31a01ec00d0042 0x8401e87810b0e 0x1fe2010c0a9001a) (w 0x113c0de402d805a 0x17438680ef0b36 0x20a408a80e301ce 0x57c2b787ff00de)) (q (w 0x3dc00c403d845a 0x660af803d051a 0x97c3e787ff01a1 0x11e06083a2807b) (w 0x2dd427e81b50a35 0x129405880ef0b36 0x1ffc116856f0032 0xb412f815f0fe2)))) (q (q (q (w 0x57c57e84b9079a 0x2bf401e80a28033 0x24d43df402d82be 0xae4112403d8f5e) (w 0x176010805b801a 0x6600680030031 0x17400c8afd0f7d 0x57c001800d0986)) (q (w 0xb401e40198042 0x8426184b900ba 0x6600c8003001a 0x34001805b008d) (w 0x3aa00cc0190042 0xb61eb800d0882 0x126201ecae913d1 0x11e010801900ba))) (q (q (w 0x11c37d80450059 0x272016c0210032 0x1bd437b86ff0e02 0x3840b58012808b) (w 0x11437d83470b0e 0x19ec2ee881f0d8e 0x64401686f716de 0x6437f86f50dfa)) (q (w 0x12e400184c30486 0x342668021001a 0x130c00f87828033 0x22f440985db0d06) (w 0x6bc12b85fd0c02 0x90c25c8785045a 0x144c485402180be 0x100c227830b033e))))) (q (q (q (q (w 0xb60d7822d0802 0x4ea022c2110ff1 0x12e4591804502b6 0x248a022c2430042) (w 0x1fa422e815b05f6 0x1f12023c7b70f8e 0x1a0c00f87b501a2 0x136c45e88130bb6)) (q (w 0x2c041b385fd0c02 0x97c25c84c3008e 0x8602282430042 0x37408c811d0079) (w 0xd1c2618587001e 0xb201ec3cd0a6e 0x2fd43ef80d70b86 0x9c458085fd117a))) (q (q (w 0xf3401e87e10f02 0xb602f85370972 0x1df426181710f05 0x17c25c877b0f0a) (w 0x1f7c2238076807b 0x204c2ed8683003e 0x2c042fe8601117a 0xe8a00fc0330986)) (q (w 0xb401e801f00f6 0x6426682430042 0xf3c001c003001a 0x660398bd6801b) (w 0x7e1cf821508ed 0x1f72010c0150df1 0x1543bf401b8036 0x3425c80030faa)))) (q (q (q (w 0xce121800c805b 0x245c3e9402d805a 0x3425c87d50986 0xb400d828d0006) (w 0xd0c001800d0066 0x341a18020801b 0x105c45640038006 0x360878475015e)) (q (w 0xc2016c4230b91 0x1ac04c402b8056 0x9422586448067 0x15ec17e40258006) (w 0xab4403403d8006 0xd0c00a40458006 0x19c4d44025804a 0x3cc0d787bf008f))) (q (q (w 0x9438384b90ff2 0x1563c684c51006 0x17c414f80df0501 0xc40184c5079a) (w 0x17dc3f2405580aa 0x1541e684a280b7 0x1761e780558006 0x22ec02283e307d9)) (q (w 0xc22580df055a 0xc22580df108a 0x12e40d587f8808b 0x1c1c02a801b0746) (w 0x6e022805d004a 0x2b40b080190dc5 0x4fc09b893d0246 0x2ba429282510506)))))) (q (q (q (q (q (w 0x1de432280d90136 0x40430e8003079a 0xf340fb84c501b2 0x1e2c00a80030036) (w 0x54001805a804b 0x963828343004a 0xc01280490e09 0x9640d48984804b)) (q (w 0x12d43fb404584ba 0x17dc1d087e480ab 0x6c02a8003035e 0xd0c3ed802504ca) (w 0x9622e86b48037 0xa1c2e280370791 0x94211841b005a 0x962a1845d0172))) (q (q (w 0x1f3200dc4c30035 0xc00d838f097e 0x1b8c0b18030805b 0xc143148bb3004e) (w 0x15d430082e90292 0x95c253850f089a 0x8ac297889d0296 0x13c426b82ad04a2)) (q (w 0x9e001801b0f7a 0x9a018c51712a5 0x14840034027835e 0x11d2003c1630ad6) (w 0x1c20b80b90062 0x56c22e801f0dc6 0x1e3fb81af0f7a 0x1a00fc16103e1)))) (q (q (q (w 0x404123824909e2 0x12d43fb80270346 0x99401684c50006 0x8542ec836e800f) (w 0xc33f402780ca 0x1b8c0b181208063 0x12d43fb81af004e 0x68c0a58099082e)) (q (w 0x19fc15681fb0192 0xc27887bd09ae 0x99400384c5005a 0x1dfa003c7050fb6) (w 0x9e00186f90092 0x1c38280490f15 0x2e143e640078006 0x4e2003c0070036))) (q (q (w 0x114c05f402d80da 0xb617a802c806f 0x84c518844f0209 0x4f40338b270b6e) (w 0x22c01687bd0afe 0x4bc37181ff043a 0x2bc0d08099074e 0x52c2b0824b01b6)) (q (w 0x32421d856d0ad6 0x200c3ed84f1055a 0x1f3420b8421109e 0xc0af87fb0036) (w 0x99415c82690206 0x200a016c007020e 0x1f3420b842100b2 0xa7c2d180598036))))) (q (q (q (q (w 0x1fda02dc0030f16 0x6dc25a8933019a 0x15740f988d714de 0x16424985430ab2) (w 0x1f34401878b053e 0x20bc33786050036 0x16c331884d0cca 0x97c0038265005a)) (q (w 0x30c1b540078006 0xb43c580070036 0x16cc04c40078986 0xc26b81631576) (w 0xd5c2db80a6805b 0x5da02cc0ed1432 0xda02dc0030532 0x184c2dd88770bc2))) (q (q (w 0x2df201bc15f0c22 0x9ac024821f005a 0xc14f405d8006 0x6c26187cc80bf) (w 0x1ae001824a80c3 0x37a036c0030be1 0xc062406f8006 0x1de001823880e7)) (q (w 0x8da03dc0030525 0xc0d1408b8006 0x27600182ac8137 0x128a051c0030539) (w 0xc25b40a78006 0x2b600184f68153 0xfa058c0030c0d 0xc29d403f8006)))) (q (q (q (w 0x2de00185cc816b 0xbf205cc0030c79 0xc32840bb8006 0x2fe001819a817b) (w 0x199a060c0031771 0xc2fb40c38006 0x31e0018280818b 0x5d2064c003081d)) (q (w 0xc30d40cb8006 0x346001838e819b 0x1a62069c00302b9 0xc13540d78006) (w 0x36e00184d681b3 0x7ea06ec0030a31 0xc09a40df8006 0x6001800081cb))) (q (q (w 0x219a024c0030091 0xc13040e78006 0x146001805081d3 0x352075c00303e9) (w 0xc0e840d58006 0x46001801081df 0x1f92001c00304a9 0x2f41d286fb007a)) (q (w 0xf606880070036 0x1e00384c30fc9 0x120c38b844f0921 0x59c03e8b8f0dc6) (w 0x1e2c07f840500e6 0x33c01940738092 0x7c2019c0db0246 0x25404f40bd82ae))))))) (q (q (q (q (q (q (w 0x40404d808101ba 0x6606d80190066 0x185441782bd02f1 0xa0c36286bd0466) (w 0x113c0a3880b1216 0x24c04683ff171e 0x49c04a820d009e 0x60c00181310246)) (q (w 0x2c03b80b901fe 0x2f437183bb0032 0x150c3de849303c2 0x59c02480e50f16) (w 0x63c27c84fd01b6 0x13140d784a90a86 0x840d78a748007 0xf413280070006))) (q (q (w 0x130c382400380c2 0x130c02a40038006 0x8d2001c0030017 0x2234575401981ea) (w 0x13ec19d83c91656 0xce212841d09fa 0xf6083816f1329 0x54c4af81b50bfd)) (q (w 0x25c4d4404f81da 0x299414780b300c6 0x54c49e89f9160e 0x131402387bc80c3) (w 0xc2618265035e 0x2774231835680c7 0x1e40d482130b6e 0x3b44d482e70766)))) (q (q (q (w 0x130c031805480ef 0x1634261811a80ab 0xadc2f6821880c7 0x7a416980dd0b9e) (w 0x17c3688189017e 0x1b8c41d81cd0c92 0x180c0a885db0b7e 0x3b44af89950c02)) (q (w 0x6c3e6858d0926 0x18c3de81af00ce 0x130c00180550f16 0x1e0058265000e) (w 0x1dfc1e083f304c9 0x1f32031c01b0efa 0xc9c17887db16be 0x27ec3ed401b8036))) (q (q (w 0x9940d7801b0986 0xc02a800700c6 0x6bc02340038016 0x2e0008b6a800f) (w 0x6e37a80cd0f79 0x1f32023c3a31005 0x1bba02ac77d0192 0x1f6a031c7050192)) (q (w 0x45c3c540818662 0xb7c20b844b01a2 0x1f343f280210e0a 0xd5c2db800c811b) (w 0x57c076845d1432 0x2343c587db0f9a 0x8c015400d8fca 0xf341d78489131a))))) (q (q (q (q (w 0x692015c00300de 0xfc377408d816a 0x3540c482ca8127 0x36c04e80310152) (w 0x23402d40319026 0x7ba02dc0030116 0x95c05885fd1026 0x22e0d784fd179e)) (q (w 0x22c046cbc90fed 0x24ac2b988d90a26 0xc9c3f787fb140e 0x22e00187e508ba) (w 0x1b8c13d80e300f9 0x240c41b881d0426 0x1fec04586c50c2a 0x22e38280db0fca))) (q (q (w 0x6403e80170201 0x20dc40e80390dc6 0x1af430a8605105e 0x108441680530d8a) (w 0x97c06d808b0a86 0x5043f787e50ff6 0x1f940ad80030e0a 0x24ac0f580b08073)) (q (w 0x1af45158903057e 0xc4115860f0bfa 0x29401280d101be 0x287a018c15b05de) (w 0x10a01dc0d10076 0x1fbc3fd825f0062 0x22e001870501ce 0x63204ac2830151)))) (q (q (q (w 0x223c058821303e6 0x29427e8bcf004a 0x9622e8341035e 0xe6451a8813093d) (w 0x223c44286bd0382 0x84c058854b1256 0x117448182bf103a 0x15cc3c983d0812f)) (q (w 0x184c426881310ee 0x27404b860d0c1e 0x943fb803b0aaa 0x11743f787fb04be) (w 0x1fbc17783d70006 0x2eca01dc00313e2 0x22a04bc837148e 0xe43de815b0076))) (q (q (w 0x1aca01cc7e5001a 0xd41e88a6f04da 0x24403483d91472 0xecc4f58ad11182) (w 0x18342db86711206 0x27c4076853506ae 0x97c20f841702be 0x200c04e87ef0ff6)) (q (w 0x40c22e80030842 0x1fec02c40358fca 0x29c428f85008077 0x1ec409884d03ae) (w 0x28f40f585b90b6e 0x1a5c16182bf00ae 0xdc39c86090d1a 0x107c01d845914f6)))))) (q (q (q (q (q (w 0x57c3f787fb0842 0xd412f81030006 0x1f9401c803f0fca 0x1f6c3c58003001a) (w 0xd61e680a6801b 0xb2201bc5030f1d 0x2dc3e640398112 0x117450f84170842)) (q (w 0x1f94024870502aa 0xee00687db1006 0x2fe422e82ef14bd 0x5a43de814f0dc6) (w 0x1fbc2c1814101a6 0xa9c02487050fca 0xc01a87cd01d2 0xfc006803b0fb6))) (q (q (w 0x3402487e50e0a 0xd6121800d8006 0x1ad435e85570abd 0xd3201dc5431016) (w 0x155c4ee830d06ee 0xbbc2478287051e 0x13ac412804e80af 0xafc49d860d0c22)) (q (w 0x150c0c0803b00ae 0x254321403b82a6 0xf3403783ae809f 0x133400640578006) (w 0x4ac09f80c680b3 0xfc01186f501b2 0x1bc06b805900ae 0xc00683cd006a)))) (q (q (q (w 0x3406c800480d3 0x344085893c800b 0xac095803f0dde 0x31c2878283027e) (w 0x8c57480051142 0x35c02b8489082e 0x14dc01a806f014e 0x1a4193800d079a)) (q (w 0x1b452440058006 0x138a002c00d000a 0x8540b08a91156e 0x87c06d802d0da6) (w 0x1edc01f86f501b2 0xd425c80590ef6 0x92011c003001a 0xc38086fd02de))) (q (q (w 0xd401f84b90dfe 0x1bbc012c003001a 0x3406c803f04be 0xae0018023006a) (w 0x136c36d80310da9 0x97c0d7818f003e 0x3442a1821f005a 0x41c19380bb0af6)) (q (w 0xbbc04b401f8006 0x7c3f487c70dba 0xc9c10f802d0972 0xa5c367401f8006) (w 0x34400f805d0082 0x2ec10f857b005a 0xc9c0068035020e 0x7c12f8024803f))))) (q (q (q (q (w 0x24c00280230056 0x8c0028035003e 0x23a00fc0030056 0x2a428f8417049a) (w 0x1b1c5d986251026 0x1bfc2c4816905de 0x1b425c86f70dfa 0xc02f804905e2)) (q (w 0x1400f8003007e 0x1b62002c00d006a 0x87c0d7802d017a 0x1f8406c84cd0f66) (w 0xd400684b9000a 0x1ecc033803c803f 0x12e43f081af099a 0x1e0400f86fb001a))) (q (q (w 0xc5200fc035000a 0x17c0b486d902a2 0xbc403384b90fc2 0x1b402486fb006a) (w 0x14006801f0b12 0x5401f86f8800b 0xc00287d1006a 0x3943f740058686)) (q (w 0xc3e980050dfa 0x560628004801b 0x1ed400080070f05 0x133439980c90fd2) (w 0x1400687ef0972 0x61a180030fa6 0x22fc2c088630025 0x142c0809d02ce)))) (q (q (q (w 0x3bc008400781a2 0x2ea2006c00501ce 0x38c548820f042a 0x1fdc5dd80990246) (w 0xedc25d807100e6 0x140b380db01ca 0x89c0e189368023 0x4e06d80e50776)) (q (w 0x6a421e85c7010d 0x2f4445860d09c6 0x1b8c10a871700ca 0x3940a1812d0026) (w 0x7e002816701b6 0x1e3a011c6750ab1 0xa2012c0030952 0x1fdc014c503063e))) (q (q (w 0x2dfc0e18b31004a 0xa0c143801f088a 0x1ef4000854300a6 0x7e00280e50022) (w 0xea4071801702b1 0x26b424180450032 0x118c3178633104a 0x1074212860d089e)) (q (w 0x24f415f86b5082e 0x150c0298011003e 0x59c06d87fb0002 0x1407280150f9a) (w 0x40428780748023 0x36c072854500fa 0x2aa00bc3bb02ce 0x20c35e830900fe)))))))) (q (q (q (q (q (w 0x113c0e1880b010a 0xeec00989370506 0x1f3400b87bd05de 0x4e001800501ca) (w 0x70c59880290f1d 0x5c009844516fe 0x400881570dc6 0xc00280e5002a)) (q (w 0x1e006800704be 0x111c05681e50011 0xd82006c4cd068e 0x1b1c1dd816b137a) (w 0x90c37f81af017a 0x13342c384b90036 0x1401080070e0a 0x124072878a800f))) (q (q (w 0x14003802700c6 0x17c10d80a0800f 0x88c074858d02da 0x2c6a009c0050023) (w 0x1fdc371851f1372 0x139c0e18229085e 0x160404e8051117e 0x11c00581410f7a)) (q (w 0x3b406287cd08d6 0x2e23580470016 0x9a405a81a500d5 0x3ac061800d0a56) (w 0x2c001801d013a 0x11c00381070002 0x1e2a005c00508d6 0x11c00e800b0182)))) (q (q (q (w 0x11c15a800508d6 0x132005c00508d6 0x20bc362855909d2 0x63c2fe86050066) (w 0x3612f854315d6 0x3b40298079011a 0xc9c3fd854317b2 0x41c002804b0f9a)) (q (w 0x163408d40158282 0x5600280150f16 0x18427585ff0c21 0x401d81810046) (w 0x1c076825f0a86 0x1406287cd0086 0x400a87bd0ff6 0x2c003810717b2))) (q (q (w 0xecc02785b8802f 0x97c3e682ef00ee 0xae413480670ff6 0x14062810717b2) (w 0x1ef400b80070002 0x4003800b002a 0x120449385b6802f 0xbc0578be3021a)) (q (w 0xf340768ac307ce 0x1e3a00cc003000a 0x19c00c83df133e 0x3c0a783cd0f7a) (w 0x142c68003000a 0xdd401c400f8026 0x18a43c8832f0a3a 0x16dc2de8873104a))))) (q (q (q (q (w 0xc5446181ad0b72 0x3b403389950226 0x14743c8401985de 0x16dc43988250592) (w 0x6e07681110b72 0x6c40a380830385 0x7602f816d0776 0x2dfc1ad803703b1)) (q (w 0x17c16981dd003a 0x2bc00180050b1a 0x640a886e30036 0x19c2aa800f0f9a) (w 0x1ef400b878b0026 0x4003800b002a 0x3b403c800c8007 0x1ebc3dc87b700a6))) (q (q (w 0x150c00380010b62 0xdf4026400f8972 0x17f430288130d8a 0x123c57580ed00f2) (w 0x1402a83b500a6 0x3c00c825f0a86 0x22007c0070002 0x53c24389bd01c2)) (q (w 0x2c00380c5001e 0xd1c2c382430192 0xe0028003099a 0x2600182430fb5) (w 0x1f0436b84410b59 0x14c548800d042a 0x140a980790012 0x2c2a180070002)))) (q (w 0xc04087db0fae 0x28c02d82b68003 0x17c00880cb0436 0x43bf806d02da) (w 0x1f6c2c3800701da 0x1a18003000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h58 h59 h60 h63 h64 h78 h91 h108 h116 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2670142 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4159,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),(R Z2219 u108 108),Z3577⟩,⟨(R u78 Z284 78),(R u85 Z1481 85),(R Z2482 u108 108),Z3787⟩,⟨Z547,Z1755,(R Z2829 u56 56),Z3934⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),(R u120 Z3304 120),Z4070⟩⟩,⟨⟨Z61,(R u120 Z1224 120),Z2341,Z3651⟩,⟨(R u1 Z408 1),Z1539,(R u116 Z2579 116),Z3841⟩,⟨Z612,Z1809,(R u121 Z2935 121),Z3996⟩,⟨Z927,(R Z2034 u56 56),Z3331,Z4089⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1311 u28 28) u58 58),(R u78 Z2368 78),Z3707⟩,⟨(R Z484 u14 14),(R (R Z1630 u31 31) u64 64),(R u116 Z2682 116),Z3884⟩,⟨(R u78 Z719 78),(R u101 Z1891 101),Z3105,Z4017⟩,⟨Z990,(R u57 Z2067 57),Z3439,Z4114⟩⟩,⟨⟨Z158,Z1431,(R u63 (R u15 Z2401 15) 63),Z3756⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3913⟩,⟨Z797,(R u101 Z1933 101),Z3188,Z4037⟩,⟨(R u85 Z1066 85),(R (R Z2143 u44 44) u58 58),Z3519,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1157 85),(R u37 Z2278 37),Z3603⟩,⟨(R Z323 u5 5),Z1507,(R Z2486 u108 108),Z3810⟩,⟨Z566,Z1762,(R u120 (R u116 Z2890 116) 120),Z3981⟩,⟨Z883,(R u101 Z1988 101),(R u120 Z3308 120),Z4074⟩⟩,⟨⟨(R u65 Z67 65),Z1229,(R Z2352 u14 14),Z3656⟩,⟨(R u65 Z443 65),(R u78 Z1543 78),Z2594,Z3868⟩,⟨(R Z616 u108 108),Z1822,(R u121 Z2940 121),Z4000⟩,⟨(R u27 Z941 27),(R u120 Z2045 120),Z3337,(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z116 65),Z1328,(R u78 Z2373 78),Z3713⟩,⟨(R u78 Z491 78),Z1643,(R u116 Z2687 116),Z3898⟩,⟨(R (R u15 Z747 15) u31 31),(R u101 Z1896 101),(R u63 (R u57 Z3117 57) 63),Z4022⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2080 57),Z3465,Z4118⟩⟩,⟨⟨Z164,Z1435,(R (R Z2432 u79 79) u127 127),Z3761⟩,⟨Z516,Z1712,Z2770,Z3921⟩,⟨(R u78 Z817 78),(R u101 Z1937 101),(R Z3207 u122 122),Z4041⟩,⟨(R u21 Z1077 21),(R (R Z2167 u108 108) u122 122),Z3545,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1187,(R u101 Z2313 101),Z3616⟩,⟨Z372,Z1518,Z2537,Z3820⟩,⟨(R (R Z589 u28 28) u44 44),Z1775,(R u120 Z2909 120),Z3987⟩,⟨Z898,(R u101 Z1998 101),Z3318,Z4080⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2356,Z3663⟩,⟨Z462,Z1548,(R (R Z2618 u52 52) u59 59),Z3876⟩,⟨(R u78 Z650 78),(R (R Z1843 u44 44) u52 52),(R u121 Z2944 121),Z4004⟩,⟨Z946,(R u120 Z2051 120),Z3388,Z4104⟩⟩,⟨⟨(R u65 Z129 65),(R Z1339 u122 122),(R u63 Z2385 63),Z3719⟩,⟨(R u78 Z497 78),Z1655,(R u120 (R u116 Z2692 116) 120),Z3904⟩,⟨(R u15 Z782 15),(R u37 Z1906 37),(R u121 Z3138 121),Z4026⟩,⟨(R u116 Z1031 116),(R u121 Z2100 121),Z3500,Z4124⟩⟩,⟨⟨Z176,Z1439,(R (R Z2456 u44 44) u64 64),Z3775⟩,⟨(R u27 Z520 27),Z1727,(R u120 Z2790 120),Z3926⟩,⟨Z821,Z1957,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4045⟩,⟨(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3564,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1206 u56 56),Z2330,Z3632⟩,⟨Z402,(R u78 Z1532 78),(R (R Z2562 u52 52) u58 58),Z3825⟩,⟨Z597,Z1796,(R u57 Z2926 57),Z3992⟩,⟨Z904,Z2016,Z3323,Z4085⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R u78 Z2362 78),Z3670⟩,⟨Z474,Z1606,(R u120 (R u116 Z2678 116) 120),Z3880⟩,⟨(R u78 Z708 78),(R u37 Z1879 37),(R u121 Z3039 121),(R Z4011 u60 60)⟩,⟨Z959,(R u120 Z2056 120),Z3433,Z4108⟩⟩,⟨⟨Z151,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u63 Z2390 63),Z3742⟩,⟨Z501,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3909⟩,⟨(R u15 Z786 15),(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64),(R Z4031 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2135,Z3510,Z4128⟩⟩,⟨⟨Z182,(R Z1445 u91 91),(R (R Z2460 u44 44) u64 64),Z3782⟩,⟨(R u27 (R u15 Z529 15) 27),Z1734,Z2806,Z3930⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4066⟩,⟨(R u85 Z1107 85),(R Z2196 u59 59),Z3570,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4165 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1132 21),(R Z2220 u108 108),Z3578⟩,⟨(R u78 Z288 78),Z1500,(R Z2483 u108 108),Z3789⟩,⟨(R (R Z559 u79 79) u91 91),Z1758,(R u120 Z2838 120),Z3935⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1974 37),(R u120 Z3305 120),Z4071⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1226 120),Z2343,Z3652⟩,⟨(R u1 Z411 1),(R u78 Z1540 78),(R u116 Z2583 116),Z3854⟩,⟨(R Z613 u108 108),Z1811,(R u121 Z2937 121),Z3997⟩,⟨Z929,(R Z2035 u56 56),Z3333,Z4090⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1312 u28 28) u58 58),Z2369,Z3708⟩,⟨(R u78 Z486 78),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u120 (R u116 Z2684 116) 120),Z3885⟩,⟨(R u78 Z720 78),(R u101 Z1892 101),(R u63 (R u57 Z3106 57) 63),Z4019⟩,⟨Z992,(R u57 Z2070 57),Z3445,Z4115⟩⟩,⟨⟨Z159,Z1432,(R u63 (R u15 Z2402 15) 63),Z3758⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),(R Z3915 u60 60)⟩,⟨(R u78 Z814 78),(R u101 Z1934 101),Z3192,Z4038⟩,⟨(R u85 Z1068 85),Z2152,Z3521,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),(R u37 Z2285 37),Z3613⟩,⟨Z332,Z1511,(R Z2487 u108 108),Z3813⟩,⟨Z567,Z1765,(R u120 (R u116 Z2897 116) 120),Z3982⟩,⟨Z894,(R u101 Z1995 101),Z3309,(R Z4076 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),Z1235,(R Z2353 u14 14),Z3658⟩,⟨(R u65 Z446 65),Z1544,Z2613,Z3873⟩,⟨(R Z617 u108 108),Z1825,(R u121 Z2941 121),Z4001⟩,⟨Z943,Z2046,Z3339,Z4099⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),(R u78 Z2374 78),Z3715⟩,⟨(R u78 Z492 78),Z1644,(R u116 Z2688 116),Z3900⟩,⟨(R (R u15 Z748 15) u31 31),(R u101 Z1898 101),(R u63 (R u57 Z3118 57) 63),Z4023⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2083 57),Z3467,Z4119⟩⟩,⟨⟨Z172,Z1436,Z2435,Z3762⟩,⟨(R u15 Z517 15),Z1723,Z2771,Z3922⟩,⟨(R u78 Z818 78),(R u101 Z1938 101),(R Z3209 u122 122),Z4042⟩,⟨(R u21 Z1078 21),(R Z2168 u122 122),Z3546,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1193,(R u101 Z2317 101),Z3618⟩,⟨Z380,(R Z1525 u14 14),Z2541,Z3821⟩,⟨(R (R Z590 u28 28) u44 44),Z1785,(R u57 Z2923 57),Z3988⟩,⟨Z899,(R u101 Z1999 101),Z3319,Z4082⟩⟩,⟨⟨Z88,(R u57 (R u27 Z1248 27) 57),Z2358,Z3665⟩,⟨Z463,(R (R (R Z1602 u79 79) u91 91) u127 127),Z2646,Z3877⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1844 u44 44) u52 52),(R (R u121 Z2945 121) u122 122),Z4006⟩,⟨(R u27 Z953 27),Z2052,Z3412,Z4105⟩⟩,⟨⟨Z141,(R Z1340 u122 122),(R u15 Z2386 15),Z3721⟩,⟨(R u78 Z498 78),Z1656,(R u116 Z2693 116),Z3906⟩,⟨(R u15 Z783 15),(R u37 Z1907 37),(R Z3155 u127 127),Z4027⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),Z3505,Z4125⟩⟩,⟨⟨Z178,Z1440,(R Z2457 u44 44),Z3776⟩,⟨(R u27 Z522 27),Z1728,(R u120 Z2793 120),Z3927⟩,⟨Z822,Z1958,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R Z4047 u60 60)⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3566,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1217 120),Z2332,Z3635⟩,⟨Z403,(R u78 Z1536 78),(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨Z602,Z1799,(R u57 Z2927 57),Z3993⟩,⟨Z908,Z2022,Z3325,Z4086⟩⟩,⟨⟨(R u1 Z92 1),Z1288,(R u78 Z2365 78),Z3689⟩,⟨Z475,(R (R Z1627 u28 28) u31 31),(R u120 (R u116 Z2679 116) 120),Z3881⟩,⟨(R u78 Z709 78),(R u37 (R Z1888 u5 5) 37),(R u116 Z3083 116),(R Z4012 u60 60)⟩,⟨(R Z983 u91 91),(R u120 Z2057 120),Z3434,Z4109⟩⟩,⟨⟨Z155,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u15 Z2391 15),Z3746⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3910⟩,⟨(R u15 Z787 15),(R u37 Z1911 37),(R (R Z3180 u58 58) u64 64),Z4032⟩,⟨(R u85 Z1060 85),(R (R Z2138 u44 44) u58 58),Z3512,(R Z4130 u60 60)⟩⟩,⟨⟨Z184,(R u21 Z1452 21),(R (R Z2461 u44 44) u64 64),Z3783⟩,⟨(R u27 (R u15 Z531 15) 27),Z1749,(R u63 Z2823 63),Z3931⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1962 37),(R u120 Z3301 120),Z4067⟩,⟨(R u85 Z1108 85),Z2215,Z3572,(R Z4156 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),(R Z2221 u108 108),Z3579⟩,⟨(R u78 Z291 78),Z1501,(R Z2484 u108 108),Z3791⟩,⟨(R (R Z564 u79 79) u91 91),Z1760,(R u120 Z2839 120),(R Z3937 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1985 101),Z3306,Z4072⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1227 120),Z2346,Z3653⟩,⟨(R u1 Z417 1),Z1541,Z2586,Z3861⟩,⟨(R Z614 u108 108),Z1814,(R u121 Z2938 121),Z3998⟩,⟨Z932,Z2042,Z3334,Z4093⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1314 u28 28) u58 58),(R u78 Z2370 78),Z3710⟩,⟨Z488,(R (R Z1632 u28 28) u64 64),(R u120 (R u116 Z2685 116) 120),Z3886⟩,⟨(R u78 Z722 78),(R u101 Z1894 101),(R u57 Z3111 57),Z4020⟩,⟨Z995,(R u57 Z2074 57),Z3449,Z4116⟩⟩,⟨⟨Z160,Z1433,Z2409,Z3759⟩,⟨(R u15 Z513 15),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3916⟩,⟨(R u78 Z815 78),(R u101 Z1935 101),(R Z3205 u122 122),Z4039⟩,⟨(R u85 Z1069 85),(R (R Z2164 u108 108) u122 122),Z3524,(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1180,(R u101 Z2304 101),Z3614⟩,⟨Z336,Z1513,Z2488,Z3816⟩,⟨(R Z586 u28 28),Z1771,(R u120 (R u116 Z2898 116) 120),Z3983⟩,⟨Z896,(R u101 Z1996 101),(R u120 Z3310 120),Z4077⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1239 27) 57),(R Z2354 u14 14),Z3660⟩,⟨Z455,(R u78 Z1545 78),(R (R Z2615 u52 52) u59 59),Z3874⟩,⟨Z618,(R (R Z1839 u44 44) u52 52),(R u121 Z2942 121),Z4002⟩,⟨(R u27 Z944 27),Z2048,Z3341,Z4100⟩⟩,⟨⟨(R u65 Z125 65),(R Z1337 u122 122),(R u78 Z2375 78),Z3716⟩,⟨Z495,Z1650,(R u120 (R u116 Z2690 116) 120),Z3901⟩,⟨(R (R u15 Z749 15) u31 31),(R u101 Z1901 101),(R u57 Z3124 57),Z4024⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2093 121),Z3488,(R Z4121 u60 60)⟩⟩,⟨⟨Z174,Z1437,Z2437,Z3763⟩,⟨(R u27 (R u15 Z518 15) 27),Z1724,(R Z2776 u56 56),Z3923⟩,⟨(R u78 Z819 78),(R u101 Z1939 101),(R Z3210 u122 122),Z4043⟩,⟨(R u21 Z1080 21),(R (R Z2169 u108 108) u122 122),Z3547,Z4143⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1199,Z2325,Z3619⟩,⟨Z400,(R u78 Z1529 78),Z2551,Z3823⟩,⟨(R (R Z591 u28 28) u44 44),Z1787,(R u57 Z2924 57),Z3990⟩,⟨Z901,Z2009,Z3321,Z4083⟩⟩,⟨⟨(R u1 Z89 1),(R u57 (R u27 Z1251 27) 57),(R u78 Z2359 78),Z3666⟩,⟨Z469,(R (R (R Z1604 u79 79) u91 91) u127 127),(R u120 (R u116 Z2674 116) 120),Z3878⟩,⟨(R u78 Z698 78),(R u37 Z1873 37),(R u121 Z3027 121),Z4007⟩,⟨(R u27 Z954 27),(R u120 Z2053 120),Z3417,Z4106⟩⟩,⟨⟨Z149,(R u27 Z1355 27),(R u63 Z2388 63),Z3722⟩,⟨Z499,Z1658,(R u116 Z2697 116),Z3907⟩,⟨(R u15 Z784 15),(R u37 Z1908 37),Z3158,Z4028⟩,⟨(R u21 Z1046 21),(R u121 Z2106 121),Z3508,Z4126⟩⟩,⟨⟨Z180,(R Z1441 u91 91),(R (R Z2458 u44 44) u64 64),Z3778⟩,⟨(R u27 (R u15 Z524 15) 27),Z1729,(R u120 Z2794 120),Z3928⟩,⟨Z823,(R u37 Z1959 37),(R (R u63 (R Z3235 u31 31) 63) u64 64),Z4048⟩,⟨(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3568,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1218 120),Z2335,Z3639⟩,⟨Z404,Z1537,(R (R Z2565 u52 52) u58 58),Z3833⟩,⟨Z603,Z1800,(R u57 Z2928 57),Z3994⟩,⟨Z923,Z2024,Z3327,Z4087⟩⟩,⟨⟨(R u1 Z99 1),Z1305,Z2366,Z3690⟩,⟨Z479,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u120 (R u116 Z2680 116) 120),Z3882⟩,⟨(R u78 Z711 78),(R u101 Z1889 101),(R u116 Z3096 116),Z4013⟩,⟨(R Z986 u91 91),Z2059,Z3436,(R Z4111 u60 60)⟩⟩,⟨⟨Z156,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u63 (R u15 Z2392 15) 63),Z3747⟩,⟨(R u78 Z503 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3911⟩,⟨Z794,(R u37 Z1913 37),(R (R Z3181 u58 58) u64 64),Z4035⟩,⟨(R u85 Z1062 85),(R (R Z2140 u44 44) u58 58),Z3515,Z4131⟩⟩,⟨⟨Z185,(R u21 Z1455 21),Z2470,Z3784⟩,⟨(R u27 Z532 27),Z1752,(R u63 Z2824 63),Z3932⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1969 37),Z3302,Z4068⟩,⟨(R u85 Z1109 85),(R Z2217 u108 108),Z3574,(R Z4157 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1142 21),Z2222,Z3598⟩,⟨(R u15 Z309 15),Z1504,Z2485,Z3792⟩,⟨Z565,Z1761,(R u120 Z2842 120),Z3938⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1986 101),(R u120 Z3307 120),Z4073⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1228 120),(R Z2351 u14 14),Z3654⟩,⟨(R u65 Z434 65),(R u78 Z1542 78),(R Z2592 u122 122),Z3866⟩,⟨(R Z615 u108 108),Z1818,(R u121 Z2939 121),Z3999⟩,⟨Z936,(R u120 Z2043 120),Z3335,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z115 65),Z1325,(R u78 Z2371 78),Z3712⟩,⟨Z489,Z1642,(R u120 (R u116 Z2686 116) 120),Z3895⟩,⟨(R u78 Z723 78),(R u101 Z1895 101),(R u57 Z3112 57),Z4021⟩,⟨Z1001,(R u57 Z2076 57),Z3460,Z4117⟩⟩,⟨⟨Z161,Z1434,Z2413,Z3760⟩,⟨(R u27 Z515 27),(R u101 (R u65 Z1704 65) 101),Z2753,Z3920⟩,⟨(R u78 Z816 78),(R u101 Z1936 101),(R Z3206 u122 122),Z4040⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2166 u108 108) u122 122),Z3525,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R u101 Z2310 101),Z3615⟩,⟨(R (R Z352 u69 69) u79 79),Z1515,(R u57 Z2490 57),Z3817⟩,⟨(R (R Z588 u28 28) u44 44),Z1773,(R u120 (R u116 Z2903 116) 120),Z3984⟩,⟨Z897,(R u101 Z1997 101),Z3317,Z4079⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),(R Z2355 u14 14),Z3661⟩,⟨Z459,(R u78 Z1546 78),(R (R Z2616 u52 52) u59 59),Z3875⟩,⟨(R (R Z643 u5 5) u14 14),(R (R Z1842 u44 44) u52 52),(R u121 Z2943 121),Z4003⟩,⟨(R u27 Z945 27),(R u120 Z2049 120),Z3351,Z4103⟩⟩,⟨⟨(R u65 Z127 65),(R Z1338 u122 122),Z2382,Z3718⟩,⟨(R u78 Z496 78),Z1653,(R u120 (R u116 Z2691 116) 120),Z3903⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z4025⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2096 121),Z3491,Z4122⟩⟩,⟨⟨Z175,Z1438,Z2439,Z3764⟩,⟨(R u15 Z519 15),Z1726,(R Z2777 u56 56),Z3925⟩,⟨Z820,(R u101 Z1940 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4044⟩,⟨(R u21 Z1081 21),Z2170,Z3563,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z1205 u56 56),Z2329,Z3620⟩,⟨Z401,Z1530,Z2560,Z3824⟩,⟨Z596,Z1791,(R u57 Z2925 57),Z3991⟩,⟨Z903,Z2011,Z3322,Z4084⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),Z2361,Z3668⟩,⟨Z473,(R (R (R Z1605 u79 79) u91 91) u127 127),(R u116 Z2675 116),Z3879⟩,⟨(R u78 Z707 78),(R u37 Z1875 37),(R u121 Z3028 121),Z4008⟩,⟨(R u27 Z956 27),(R u120 Z2054 120),Z3432,Z4107⟩⟩,⟨⟨Z150,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u15 Z2389 15),Z3724⟩,⟨Z500,Z1659,Z2700,Z3908⟩,⟨(R u15 Z785 15),(R u37 Z1909 37),Z3178,Z4029⟩,⟨(R u21 Z1050 21),Z2117,Z3509,Z4127⟩⟩,⟨⟨Z181,(R Z1443 u91 91),(R Z2459 u64 64),Z3780⟩,⟨(R u27 Z528 27),Z1732,Z2804,Z3929⟩,⟨Z830,(R u37 Z1960 37),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4065⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3569,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1223 120),Z2340,Z3645⟩,⟨Z405,(R u78 Z1538 78),(R (R Z2567 u52 52) u58 58),Z3835⟩,⟨Z605,Z1808,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3995⟩,⟨Z924,Z2029,Z3328,Z4088⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1310 u28 28) u58 58),Z2367,Z3696⟩,⟨(R Z480 u14 14),(R (R (R Z1629 u28 28) u31 31) u64 64),(R u116 Z2681 116),Z3883⟩,⟨(R u78 Z713 78),(R u101 Z1890 101),(R (R Z3101 u108 108) u122 122),Z4014⟩,⟨Z989,Z2064,Z3437,Z4112⟩⟩,⟨⟨Z157,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3749⟩,⟨(R u78 Z504 78),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3912⟩,⟨Z796,(R u101 Z1932 101),(R (R Z3184 u58 58) u64 64),Z4036⟩,⟨(R u85 Z1064 85),(R (R Z2141 u44 44) u58 58),Z3517,Z4133⟩⟩,⟨⟨Z187,(R u21 Z1456 21),Z2476,Z3786⟩,⟨Z542,Z1753,(R u63 Z2826 63),Z3933⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),Z3303,Z4069⟩,⟨Z1129,(R Z2218 u108 108),Z3575,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
