import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941189333009) (lf 981902380739747986) (lf 141304358772929)) (node (lf 9731940485) (lf 1107986675685277846) (lf 69825498701911) (lf 3309885)) (node (lf 103364831690892) (lf 1153027619828400288) (lf 128108608413863) (lf 123154966773776)) (node (lf 1035927981531652230) (lf 8560262142083443769480) (lf 132507192107217) (lf 126458870415456))) (node (node (lf 11074084997) (lf 106114751783081) (lf 47834259308566) (lf 3227913)) (node (lf 114910844559501) (lf 3959840795) (lf 53332555735073) (lf 3293511)) (node (lf 123158188531856) (lf 125908377247941) (lf 128108474212521) (lf 105564391079976)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 2023651) (lf 6789194545579406164104))) (node (node (lf 13355786375) (lf 8855234388183685070992) (lf 1794139) (lf 3211553)) (node (lf 945853788618670227) (lf 12953559227) (lf 1859683) (lf 3178845)) (node (lf 125906229469349) (lf 113812943986823) (lf 131957301805228) (lf 123157516910646)) (node (lf 4094042157) (lf 1513271053890756624) (lf 2056315) (lf 4094042157))) (node (node (lf 2751602697) (lf 4094074917) (lf 1810525) (lf 3244331)) (node (lf 47832446984199) (lf 1432213955031810094) (lf 128108474179749) (lf 3342701)) (node (lf 56628540137479) (lf 40136872591368) (lf 140203773452463) (lf 125357748158536)) (node (lf 1433647) (lf 8855446076609906966728) (lf 8188035132) (lf 1433647)))) (node (node (node (lf 1106053) (lf 35737416605737) (lf 121510599237843) (lf 141304291655872)) (node (lf 13758734477) (lf 106115288719541) (lf 1576329145188302934) (lf 3244351)) (node (lf 120958896783500) (lf 46734143692805) (lf 8781695141208057757862) (lf 1376296)) (node (lf 26940786647049) (lf 1794253) (lf 8892402629997261095088) (lf 131956697071716))) (node (node (lf 13221798021) (lf 132503030849681) (lf 8191327264458147414166) (lf 3293455)) (node (lf 7674638247921714299016) (lf 16845856923) (lf 53332488618016) (lf 3244363)) (node (lf 55528357437477) (lf 1026932878649892996) (lf 1080992019110232232) (lf 123156577386536)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 2056403) (lf 8560118009301034123400))) (node (node (lf 11208417415) (lf 3557187603) (lf 6376087635) (lf 3178789)) (node (lf 434181) (lf 12953559213) (lf 15436906723) (lf 3211615)) (node (lf 125905692565637) (lf 127008023109831) (lf 62129856897071) (lf 139650191573046)) (node (lf 7315234853) (lf 132506252353743) (lf 8523833435) (lf 7315234853))) (node (node (lf 79791760605864921497911300) (lf 103366442524850) (lf 6510321749) (lf 3178801)) (node (lf 100065692762246) (lf 4362575921) (lf 1062975421309026468) (lf 3285391)) (node (lf 100617059377319) (lf 119310502125765) (lf 1080995317645164718) (lf 117661971955796)) (node (lf 385063) (lf 5839167571) (lf 8523735135) (lf 385063)))) (node (node (node (lf 73733) (lf 62126769446957) (lf 118761551708356) (lf 3195139)) (node (lf 113809185431687) (lf 105565532897460) (lf 140202833862871) (lf 3350935)) (node (lf 6509830161) (lf 1459221259681832964) (lf 132506789404901) (lf 1638472)) (node (lf 26391030824968) (lf 15906513101) (lf 1007715) (lf 26391030824968))) (node (node (lf 2617319431) (lf 106114751766673) (lf 9076798001593970114710) (lf 3293461)) (node (lf 1204243) (lf 4362575931) (lf 141302345441489) (lf 3178833)) (node (lf 55528894341157) (lf 47833655336967) (lf 62129722662957) (lf 105565196386356)) (node (lf 483375) (lf 8781650092566125265038) (lf 1728691) (lf 483375))) (node (node (lf 1122313) (lf 12282405043) (lf 16846135515) (lf 3326245)) (node (lf 1243039680132431876) (lf 4362526767) (lf 55531981545509) (lf 3342687)) (node (lf 1368103) (lf 1035941177416278150) (lf 1648386740367253550) (lf 123158187999296)) (node (lf 11879686285) (lf 132505178579145) (lf 17114816699) (lf 11879686285))) (node (node (lf 92918464454789) (lf 1499191) (lf 14832853205) (lf 3162419)) (node (lf 2214780937) (lf 35738154827808) (lf 56631493189671) (lf 3219847)) (node (lf 127005875314855) (lf 128106595147913) (lf 62129856946257) (lf 131955623329876)) (node (lf 11879702671) (lf 5839151123) (lf 9445881521099734106334) (lf 11879702671)))) (node (node (node (lf 303109) (lf 62126769446929) (lf 52232641470535) (lf 3293443)) (node (lf 44533509529617) (lf 499771) (lf 1843297) (lf 3342661)) (node (lf 12953329809) (lf 112713432342661) (lf 132506789404841) (lf 1867876)) (node (lf 101716705222821) (lf 13758931085) (lf 811059) (lf 101716705222821))) (node (node (lf 4765048839) (lf 132504104607913) (lf 123709622493385) (lf 3227927)) (node (lf 10403111059) (lf 4362575917) (lf 9445746397716005191840) (lf 3293521)) (node (lf 99517413531813) (lf 1468229558448218118) (lf 132507057823949) (lf 105565330604086)) (node (lf 1532079) (lf 62127843385361) (lf 17114783927) (lf 1532079))) (node (node (lf 4899020807) (lf 12282388627) (lf 14967070875) (lf 3309863)) (node (lf 3691175943) (lf 8523276335) (lf 55531914428452) (lf 3342691)) (node (lf 30239321546759) (lf 44535120453701) (lf 132507192058031) (lf 139650862661696)) (node (lf 15906218149) (lf 132506252353737) (lf 8255152189) (lf 15906218149))) (node (node (lf 900812293645844612) (lf 30239925518358) (lf 14832804045) (lf 3178813)) (node (lf 12550627475) (lf 869298094524989600) (lf 56631426072614) (lf 105562780467216)) (node (lf 127005338427527) (lf 8560262142083443769540) (lf 62129789829168) (lf 126458199326806)) (node (lf 16040452239) (lf 14295916691) (lf 1153061708850118878) (lf 16040452239))))) (node (node (node (node (lf 155653) (lf 62125695688745) (lf 1744981) (lf 141303419248833)) (node (lf 11611021453) (lf 9076626847213796245654) (lf 69825364451415) (lf 3326269)) (node (lf 120957017735308) (lf 9445602263833815416992) (lf 131407143297191) (lf 125353990062096)) (node (lf 1384489) (lf 8560262142083443753096) (lf 141303419314385) (lf 131956428636256))) (node (node (lf 13221568645) (lf 132503030849705) (lf 51682885550102) (lf 3326217)) (node (lf 97317584773257) (lf 12685107355) (lf 53332622934096) (lf 3342663)) (node (lf 1351717) (lf 125907840311429) (lf 132506789159081) (lf 109962437656616)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 2023635) (lf 8560118009301034123428))) (node (node (lf 10134610055) (lf 1466419) (lf 6376104027) (lf 3244321)) (node (lf 434195) (lf 12685107381) (lf 6913040483) (lf 3293533)) (node (lf 125905424130181) (lf 127008023060679) (lf 130307430383788) (lf 125356540198966)) (node (lf 7315267629) (lf 123709085573321) (lf 1040507) (lf 7315267629))) (node (node (lf 4899086345) (lf 32988906012708) (lf 53332555817045) (lf 3260715)) (node (lf 10256777044238822162438) (lf 1432213955031777326) (lf 1062977070778040516) (lf 3162479)) (node (lf 10846928735012546469894) (lf 43985364631560) (lf 131407143362735) (lf 126457259802696)) (node (lf 3288719399) (lf 8855446076609906933904) (lf 67077457805372) (lf 3288719399)))) (node (node (node (lf 1204357) (lf 26941055115281) (lf 121510599237829) (lf 141303352131776)) (node (lf 918828891648401540) (lf 101717107974313) (lf 123710025195735) (lf 3277119)) (node (lf 120958896832652) (lf 55530236715013) (lf 9076843046387410583718) (lf 1474612)) (node (lf 26391030841380) (lf 1794255) (lf 9445818464107209818288) (lf 139653278580836))) (node (node (lf 882795696314450053) (lf 106114751766697) (lf 9076798002144061571222) (lf 3178773)) (node (lf 7674638256168252850316) (lf 1126003273486450842) (lf 123710025212065) (lf 3260747)) (node (lf 29139809902597) (lf 1026937276696404100) (lf 1080992018976014504) (lf 126455112319016)) (node (lf 8560118009301034107016) (lf 13893165199) (lf 2056371) (lf 8560118009301034107016))) (node (node (lf 13355901063) (lf 3959873587) (lf 8255168603) (lf 3195173)) (node (lf 696325) (lf 12685058221) (lf 1876069) (lf 3244383)) (node (lf 125906229436549) (lf 118211393151111) (lf 69826572574767) (lf 109964048269376)) (node (lf 7315365933) (lf 123709085573265) (lf 8523833403) (lf 7315365933))) (node (node (lf 92918464454791) (lf 101167217918116) (lf 1567305453124927572) (lf 3211569)) (node (lf 117657878806662) (lf 4362575905) (lf 1062977070777794724) (lf 3342703)) (node (lf 96218610196615) (lf 119311039013063) (lf 1144046262788145326) (lf 123159530176596)) (node (lf 7449468967) (lf 6107603027) (lf 69827176546398) (lf 7449468967)))) (node (node (node (lf 2483101701) (lf 35737416572945) (lf 120960574963908) (lf 3227907)) (node (lf 113811198713999) (lf 101717040857256) (lf 140202833862863) (lf 3178821)) (node (lf 6510092321) (lf 1459221260487139332) (lf 128108608659657) (lf 1736788)) (node (lf 97318121824421) (lf 14027432077) (lf 1007699) (lf 97318121824421))) (node (node (lf 4764803079) (lf 132504104607917) (lf 123709622509781) (lf 3326229)) (node (lf 188435) (lf 4094124085) (lf 123709622460577) (lf 3211601)) (node (lf 10773132750418941878276) (lf 56629748359175) (lf 7584194605) (lf 116560312827956)) (node (lf 163831125229612) (lf 1712209) (lf 1126035161941164210) (lf 163831125229612))) (node (node (lf 1140924423) (lf 12550840499) (lf 14832853147) (lf 3162407)) (node (lf 1237015) (lf 8523358263) (lf 59930162274341) (lf 3162467)) (node (lf 30239724216359) (lf 1035945575462789254) (lf 1648386740300070958) (lf 125357211287616)) (node (lf 15906250925) (lf 132506252353741) (lf 16846119099) (lf 15906250925))) (node (node (lf 110510650499205) (lf 3691405351) (lf 123709890928845) (lf 3195187)) (node (lf 270345) (lf 106115288670369) (lf 61029808136231) (lf 1179664)) (node (lf 127004935774343) (lf 119311039013061) (lf 62129856946225) (lf 139652204838996)) (node (lf 16040468655) (lf 12470404365078758055954) (lf 1153061709118619886) (lf 16040468655)))) (node (node (node (lf 565253) (lf 91880723694654925561987088) (lf 52232641372183) (lf 3318163)) (node (lf 1771031555610981269512) (lf 4094124083) (lf 53332690051153) (lf 3162439)) (node (lf 15100813457) (lf 125908377215173) (lf 128108608430249) (lf 1884262)) (node (lf 97318121808009) (lf 15906611405) (lf 679987) (lf 97318121808009))) (node (node (lf 9597689991) (lf 132503030800529) (lf 119311374647496) (lf 3277079)) (node (lf 14161207443) (lf 4094074925) (lf 9445746397716005126304) (lf 3342673)) (node (lf 95119098552453) (lf 1468229559387742214) (lf 132507057823917) (lf 109963377180726)) (node (lf 12483674284) (lf 62128917192721) (lf 16577781975) (lf 12483674284))) (node (node (lf 40134925950983) (lf 837769598330101906) (lf 14698569883) (lf 3326247)) (node (lf 5838659591) (lf 1432179869768663086) (lf 59380406452260) (lf 3178861)) (node (lf 56628540153895) (lf 44535120453641) (lf 140203907735759) (lf 116561655005256)) (node (lf 15906349229) (lf 123709085524113) (lf 7315628093) (lf 15906349229))) (node (node (lf 900812294115631238) (lf 101717107859607) (lf 1826911) (lf 3195197)) (node (lf 14698111123) (lf 1153027620096901296) (lf 60480052314150) (lf 109960827043856)) (node (lf 127005875298439) (lf 7969930299079227113608) (lf 62129789599792) (lf 131955757547606)) (node (lf 1071953480082833550) (lf 14698602707) (lf 1148555360443678942) (lf 1071953480082833550))))) (node (node (node (node (lf 155655) (lf 62126769446959) (lf 6241820741) (lf 141304291786976)) (node (lf 13758505101) (lf 1107986675685179542) (lf 1576312652513886294) (lf 3162431)) (node (lf 120958896832666) (lf 1613893) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 26940786663461) (lf 2703450) (lf 9445818464107210014928) (lf 139653010145376))) (node (node (lf 11074117765) (lf 106114751783057) (lf 119311441649815) (lf 3178765)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 53332622934048) (lf 3162443)) (node (lf 29140078370853) (lf 125908377182341) (lf 1080992019110461640) (lf 116559507521576)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 2023603) (lf 8560081976655523119240))) (node (node (lf 11208351879) (lf 3691421747) (lf 6241869907) (lf 3293473)) (node (lf 696339) (lf 106115557138605) (lf 194620404039779) (lf 3342685)) (node (lf 99517413499013) (lf 118210990497927) (lf 1957999) (lf 126456051843126)) (node (lf 4094009381) (lf 132505178595529) (lf 1007707) (lf 4094009381))) (node (node (lf 40134926016521) (lf 103916265447589) (lf 6510321755) (lf 3309867)) (node (lf 118209782145171) (lf 1432213954629124142) (lf 1062977070778040484) (lf 3211631)) (node (lf 10847144907794660253702) (lf 43985364615176) (lf 140203773255855) (lf 131954818023496)) (node (lf 401455) (lf 8855446076609772716176) (lf 7248511036) (lf 401455)))) (node (node (node (lf 1204359) (lf 62125695672361) (lf 990910679573217476) (lf 3162371)) (node (lf 148437156880390) (lf 106115288719529) (lf 140202833862875) (lf 3309887)) (node (lf 1318945) (lf 55531042021381) (lf 9076870068535266164902) (lf 1490998)) (node (lf 22542538801160) (lf 14631420108) (lf 9445818464106941382832) (lf 131956831289446))) (node (node (lf 1105927) (lf 97318390276241) (lf 9076770979996205891734) (lf 3195157)) (node (lf 7674638256168252850312) (lf 1548349) (lf 123710025179297) (lf 3293515)) (node (lf 55528894308389) (lf 1630279) (lf 1941613) (lf 131952670539816)) (node (lf 385069) (lf 16040845519) (lf 1859795) (lf 385069))) (node (node (lf 13356032135) (lf 3691405331) (lf 4501428942933745877018) (lf 3227941)) (node (lf 696373) (lf 4362559543) (lf 59930162520133) (lf 3293535)) (node (lf 810742502202318980) (lf 127008023044231) (lf 69826438291503) (lf 116561118134336)) (node (lf 11879686309) (lf 132505178595473) (lf 8255135803) (lf 11879686309))) (node (node (lf 110510650499207) (lf 103366241173668) (lf 123709890978005) (lf 3244337)) (node (lf 270359) (lf 4362477601) (lf 1892455) (lf 3252619)) (node (lf 127005338443943) (lf 128107668906183) (lf 1144045712428351662) (lf 125358553464916)) (node (lf 909359) (lf 5704933395) (lf 141304358985951) (lf 909359)))) (node (node (node (lf 4630585349) (lf 62126769446953) (lf 120960776315076) (lf 3252619)) (node (lf 113261375783055) (lf 105565532897448) (lf 140202699612375) (lf 3227973)) (node (lf 53330676293649) (lf 117111747322053) (lf 128108608659625) (lf 1753174)) (node (lf 101716705222823) (lf 14832738501) (lf 1007667) (lf 101716705222823))) (node (node (lf 2617434119) (lf 132503030833297) (lf 119311441764553) (lf 3162391)) (node (lf 417811) (lf 35738221977645) (lf 9445746397716005191888) (lf 3244369)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 7315693613) (lf 117659824472116)) (node (lf 1433773) (lf 62128917192777) (lf 17114783975) (lf 1433773))) (node (node (lf 40133315338247) (lf 12148170899) (lf 14967070931) (lf 3211559)) (node (lf 3691175955) (lf 8523358255) (lf 59380406698052) (lf 3195235)) (node (lf 25841275035655) (lf 1035945575865442438) (lf 140203907735783) (lf 126456722931776)) (node (lf 12684992677) (lf 123709085556881) (lf 139654822838458) (lf 12684992677))) (node (node (lf 110512261111941) (lf 30239992635415) (lf 15101305045) (lf 3227955)) (node (lf 2147663880) (lf 141300197695665) (lf 60480052543558) (lf 92368640737296)) (node (lf 100617059360903) (lf 114912455598217) (lf 62129722499121) (lf 123159664394326)) (node (lf 11745419407) (lf 14430150867) (lf 1153061709118619870) (lf 11745419407)))) (node (node (node (lf 4630814725) (lf 91882494582086001678942224) (lf 51682885648454) (lf 3326211)) (node (lf 2951695233922430500872) (lf 8254890043) (lf 53332690051105) (lf 3211591)) (node (lf 15101075617) (lf 117111478853765) (lf 132506789388489) (lf 1966192)) (node (lf 101716168319113) (lf 15906480269) (lf 67076786634802) (lf 101716168319113))) (node (node (lf 10134560903) (lf 132504104607889) (lf 123159866687688) (lf 3293463)) (node (lf 12013756563) (lf 11658630518499585720364) (lf 9445746397715736690848) (lf 3162451)) (node (lf 125905692598437) (lf 118211393167559) (lf 132507057627309) (lf 116560447045686)) (node (lf 1417261) (lf 1513262256791027728) (lf 16577781943) (lf 1417261))) (node (node (lf 2751537157) (lf 1482805) (lf 16846119067) (lf 3162411)) (node (lf 5838921751) (lf 11732696719620588355630) (lf 130307497681061) (lf 3244397)) (node (lf 56627600613383) (lf 44535120437257) (lf 140203907735727) (lf 117661166649416)) (node (lf 15906218125) (lf 132505178546321) (lf 8188166236) (lf 15906218125))) (node (node (lf 900812294115631236) (lf 828762948696850582) (lf 53332690034775) (lf 3244349)) (node (lf 119859250946194) (lf 1153027620096901280) (lf 131407277777095) (lf 116557896908816)) (node (lf 819750800968704134) (lf 8560226109437932765320) (lf 62129655382064) (lf 139652339056726)) (node (lf 1450033) (lf 14430134419) (lf 141304358904033) (lf 1450033))))) (node (node (node (node (lf 141838207991812) (lf 62125695688721) (lf 50583239802948) (lf 141304291786944)) (node (lf 13758472325) (lf 1107986125593821334) (lf 1576329145255452762) (lf 3211583)) (node (lf 990895282853200012) (lf 55531042054213) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 26940786663433) (lf 1695949) (lf 9445818464107210014896) (lf 126459138850916))) (node (node (lf 13221601413) (lf 132504104607919) (lf 9076798002144061571270) (lf 3211535)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 53332622835744) (lf 3195211)) (node (lf 24741763391493) (lf 954875284611965060) (lf 1049465172316979368) (lf 117659019165736)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 2056419) (lf 8560118005452542083208))) (node (node (lf 13355835527) (lf 3959857203) (lf 8255152219) (lf 3326241)) (node (lf 5704687635) (lf 12953559221) (lf 15504023779) (lf 3162463)) (node (lf 125906229502117) (lf 127007083520135) (lf 69826572574823) (lf 131953610063926)) (node (lf 3020201997) (lf 114912858284177) (lf 1007675) (lf 3020201997))) (node (node (lf 4899282953) (lf 846777897163571364) (lf 6241869909) (lf 3326251)) (node (lf 118209782145159) (lf 1581121) (lf 1044961022799544484) (lf 3244399)) (node (lf 10847144912193109417990) (lf 114912455614661) (lf 1144046262788341966) (lf 139651399532616)) (node (lf 7449485359) (lf 1728595) (lf 2089087) (lf 7449485359)))) (node (node (node (lf 9798992004) (lf 35737416605713) (lf 120960776315090) (lf 3187075)) (node (lf 96216999387271) (lf 106115288703145) (lf 123710025162959) (lf 3326271)) (node (lf 4362346513) (lf 1459212463588810756) (lf 9076870067985174806694) (lf 1572928)) (node (lf 26391030841352) (lf 14027432133) (lf 9445818463007429755056) (lf 139653412798566))) (node (node (lf 1543577607) (lf 132503030833321) (lf 9076798002144061472918) (lf 3227925)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 141302345474257) (lf 3342667)) (node (lf 55528088969221) (lf 56630687899719) (lf 7584194661) (lf 100067638165556)) (node (lf 483373) (lf 16040714383) (lf 1859763) (lf 483373))) (node (node (lf 7305658333200028598407) (lf 11289668611578937106450) (lf 14832853203) (lf 3309861)) (node (lf 5704687621) (lf 8523358267) (lf 59930162520101) (lf 3318163)) (node (lf 1026915284316102788) (lf 963883583378350214) (lf 1648379043718676526) (lf 117660629778496)) (node (lf 12685025453) (lf 123709085556937) (lf 17114816731) (lf 12685025453))) (node (node (lf 110512261111943) (lf 103366442524836) (lf 15101305051) (lf 3309873)) (node (lf 188425) (lf 35738221944865) (lf 61029808365639) (lf 3187075)) (node (lf 100616656707719) (lf 119310502125705) (lf 1974385) (lf 126458065109076)) (node (lf 11879702695) (lf 6107619411) (lf 141304358887647) (lf 11879702695)))) (node (node (node (lf 4630618117) (lf 62125695639569) (lf 1761367) (lf 3260675)) (node (lf 113261375774854) (lf 105565532881064) (lf 140202699579599) (lf 3293509)) (node (lf 1297089473536073744) (lf 125907840344261) (lf 132506789404873) (lf 1835104)) (node (lf 128104984289447) (lf 15906480325) (lf 811091) (lf 128104984289447))) (node (node (lf 4764917767) (lf 106114751733905) (lf 123709622509769) (lf 3211543)) (node (lf 679955) (lf 4362575925) (lf 8302034753247350751392) (lf 3260753)) (node (lf 10773348927599370608644) (lf 1468220762355195910) (lf 1639371844329701420) (lf 123157382692916)) (node (lf 1532077) (lf 53331750363153) (lf 17114783959) (lf 1532077))) (node (node (lf 2751537159) (lf 12550856883) (lf 16846151899) (lf 3227943)) (node (lf 5838659603) (lf 8523309111) (lf 59380406698020) (lf 3309923)) (node (lf 56628003282983) (lf 1646665) (lf 132507192058063) (lf 131954281152576)) (node (lf 11611185293) (lf 132505178579089) (lf 8255283293) (lf 11611185293))) (node (node (lf 110512261177481) (lf 3691307031) (lf 15101305037) (lf 3309875)) (node (lf 155035032051730) (lf 141300197695649) (lf 60480052543526) (lf 100065222246416)) (node (lf 127005875364007) (lf 119310502109321) (lf 62129789829200) (lf 125358687682646)) (node (lf 16040452263) (lf 14698586323) (lf 1153061709118554334) (lf 16040452263)))) (node (node (node (lf 9463472261) (lf 91882494649641645491191824) (lf 51682885648406) (lf 3350935)) (node (lf 88520417992841) (lf 483379) (lf 53332689952801) (lf 3227975)) (node (lf 123708011454609) (lf 125907571875973) (lf 132506789388457) (lf 2080894)) (node (lf 128105521160329) (lf 8707854109071898083468) (lf 2056439) (lf 128105521160329))) (node (node (lf 11208302727) (lf 8855301943827497320616) (lf 123159866671304) (lf 3293467)) (node (lf 14161240211) (lf 106115557187765) (lf 9445746396616225063072) (lf 3277139)) (node (lf 99517145063557) (lf 127007486189767) (lf 130307497500845) (lf 117659958689846)) (node (lf 3288703013) (lf 1513271052884049936) (lf 16577650871) (lf 3288703013))) (node (node (lf 4899020805) (lf 3557187621) (lf 9224371956933029675162) (lf 3195179)) (node (lf 47832446984211) (lf 1432213955031810102) (lf 130307766132901) (lf 3309933)) (node (lf 56628540203047) (lf 43985364631620) (lf 140203773452495) (lf 123158724870216)) (node (lf 8707709976289488437388) (lf 132506252353681) (lf 8188166204) (lf 8707709976289488437388))) (node (node (lf 147337511018500) (lf 1107986675685277862) (lf 69825498701915) (lf 3277117)) (node (lf 12684894349) (lf 1153027620096835744) (lf 131407277777063) (lf 117657408552976)) (node (lf 1035923583082487942) (lf 8560262138234951729288) (lf 141303419363565) (lf 125359358771296)) (node (lf 35737416622121) (lf 14698569875) (lf 141304358904001) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa123c8c32f0839 0xa0213ec27d0b4a 0x4fc137428584a2 0x1e561f4841e8f27) (w 0x1e5e2ee8593080d 0x1e662db8497084d 0x1e6e27c859904f1 0x6ca3cec32f0845)) (q (w 0x184c30a866105b2 0x16bc283479f800e 0x16a42f847a18b4a 0xa8c07e47a38b46) (w 0x107a151c1030216 0x16dc21547a58b36 0x1ea62e185e08f4f 0x10a621485a3085d))) (q (q (w 0x13d2217c48f067a 0x1bc435347ab8986 0x1ebe2cb84d88f5b 0xa023d8c3430a15) (w 0x1ece38687150b7e 0x17aa3dac3430859 0x164c2f547b78b86 0x1eee18a840c8f73)) (q (w 0x1ef624883450851 0x6ea3dfc5a504d1 0xc5420a47c18456 0x186e30d863c8f87) (w 0xe1433286cf0d59 0x15740dd463d8366 0x1f1e12a82688f8b 0x199a3e4c345001d)))) (q (q (q (w 0x103a333c1b30c3e 0x166426c47cb87ea 0x18e637686388f9b 0x1f3e18a84790829) (w 0x104a3e8c259001d 0x50418d826d0b62 0x168c2d882828fa7 0x199633281b28fab)) (q (w 0x117a3ebc3a90ad9 0xa0a3ecc3ff01f6 0x8e40d447db8b7e 0x86417847dd8a46) (w 0x1f8618d84e68fbf 0x1b923f1c5d30b65 0x153c3f2c3850f5a 0x1fa637686128fcf))) (q (q (w 0x15023f5c0070cc2 0x1fb627184e703b2 0x1aa23f7c4610825 0x1fa61c280070fd2) (w 0x98a3f8c52d0bbd 0x1bb435447f3848a 0x1fde2c884d68feb 0x29a3fcc4810839)) (q (w 0x187c30e47fb810a 0x187e12a80c08c3b 0x1ff6203859709a9 0x62a3ffc2570b65) (w 0x170c2ee4801825a 0x1d4c183874a9007 0x1d0c2978746900b 0x20261da84a8900f))))) (q (q (q (q (w 0x161c1d0853d0719 0x74c2c2480b8b1a 0x16142a1880d8b1a 0x203e2e881ba8a87) (w 0x108a408c2b705e1 0x14cc2ef481381ba 0x205e06980f4902b 0x177240cc307080d)) (q (w 0x184c003481b8a5a 0x14bc3b246138c2a 0x18407a46158ec2 0x1f8e1fd87e2903b) (w 0x1baa40fc06706c1 0xc1c39d48218cce 0xa419548238e86 0x209e1288266904b))) (q (q (w 0xd8a414c16d0375 0x20b6033882b876a 0xd7a3f5c7eb0365 0x19840d9482f876a) (w 0x20c62c884d48cc3 0x6ea354c6a90709 0xb0c0dd4833857e 0x164c2f048358596)) (q (w 0x9a241cc407106f 0x2f412d483b83aa 0x96e040810a817b 0x20f603380630de9) (w 0x1836307860d000d 0x1292307c0d30845 0xc14203483f88f6 0x210e06c80f49083)))) (q (q (q (w 0x103a422c24504f1 0x166c13c484788c2 0xc9427348498842 0x213629785dc9097) (w 0x2aa427c12d0319 0x16542f048518106 0x2156192841490a7 0x16ca42bc067109d)) (q (w 0x1c8242cc3f904b2 0x10aa42dc73902e2 0xa9c2d9485d87ea 0xaec2ef42a98552) (w 0x1eb4364485f8a66 0x218624487ad870a 0x20ca431c21305e1 0x152c2f54833858a))) (q (q (w 0x118408684ba90cb 0x21a6182841490cf 0x161a435c3f50821 0x25a2c3c58d0722) (w 0x19c0c7486d83ea 0x10842cb84f490df 0x21ce16382fc90e3 0x3aa43ac5470bd5)) (q (w 0x6ea43bc00b0012 0x73c12048798ac2 0x21ee18082fd03e6 0x6ea43ec48f084d) (w 0xc0417e81cf0582 0xfec245842690ff 0x3941fe842c9103 0x12442fa48838b7e)))))) (q (q (q (q (q (w 0x18437d48858b7e 0xb240dd488780ce 0x130c27b42c18582 0x12c02682829113) (w 0x2236091826e9117 0x18f2447c3a90ad5 0x165c27c48918a9a 0x225626385069127)) (q (w 0x21fe180822710fd 0x12f244bc3cf097d 0x12e244cc3c9091e 0x177a44dc48b08de) (w 0xcb4287489d8a5e 0x14bc26d489f8a8a 0x228e23084149143 0xc02452c3b906c9))) (q (q (w 0x5dc13f48a783de 0x130c19784f89153 0x22b62a284f49157 0x1ea2449c8930841) (w 0x16e413f48af88c2 0x2176219885c9163 0x2212459c02104dd 0xcbc21048858c02)) (q (w 0x22de020850a916b 0x17ca45cc5470f6d 0x22ee2da850f0b4e 0xd9245ec5af04cd) (w 0x16bc13548bf860a 0x187630e80069183 0x142a461c4910851 0x74c27448c58b76)))) (q (q (q (w 0x23260328364918f 0x15f2465c2271065 0x229c13f48cd8772 0x233e0bd8282914f) (w 0x9aa468c3db0159 0x7dc13f48d38296 0x22a62de88a891ab 0xe0246bc5bd0509)) (q (w 0x20ec13548d9868e 0x1e9e24887a69077 0x15e246dc15104f9 0xab444648dd8a8e) (w 0x8541098706911b 0x238615285b291bf 0x13e2471c0250215 0x16e414248e58986))) (q (q (w 0x23a640785f291cf 0x1c12475c31b029d 0x1dc2476c78d042e 0x29237ec6fd042e) (w 0x1bea477c03f008a 0x138a478c765042e 0x17ca479c539062e 0x131c28248f58b56)) (q (w 0x1be410b875691ef 0x17d42ae880e91f3 0x1fd434a48fb8bf2 0x23f618887f5870a) (w 0x232e18088cb05f9 0x17e247fc5a709d1 0x53a2fbc5f70b3e 0x21b22fcc02503ae))))) (q (q (q (q (w 0x10dc217486d808a 0x2f615380bc885f 0x1ef2153c28911cd 0x186400347bd886e) (w 0x184630880068c33 0x6ca003c617000d 0x197c0d946178cba 0x6ce33181b28cbb)) (q (w 0x93a32fc675049d 0x19dc12746638ce6 0x93e338824e8ce7 0xe12338c6a50709) (w 0x1aac1c246758d4e 0x1a9635683848cef 0xfca1c2c6af0709 0x1af41f946a78d7e))) (q (q (w 0x1aae36c84c487e7 0x1312356c6d50989 0x1b4c26246af8dae 0x1a163778684898b) (w 0x194a31ac6ef0c69 0x1bbc34d46538dde 0x1af637786c68d37 0x185a35fc6ef0dc5)) (q (w 0x1bbc12746178dde 0x19c63778670849f 0x13121f9c6ef07e5 0x1bc431644c58dde) (w 0x192e378864a8c5b 0x184233dc6f10cf5 0x1bc432e46118de2 0x198e37886628cbb)))) (q (q (q (w 0x1ab233ac6f10ce9 0x1bb431046ad8de2 0x18be376862e8c43 0x195a326c6ed0c99) (w 0x1bb434a46578dda 0x1a7e376869e8d2b 0x1ada32fc6ed0cbd 0x1ba400346b78dd2)) (q (w 0x6ce37481b2800f 0x18a233bc6e90ced 0x1b3c31846298d9e 0x18fe367863e8c63) (w 0x1a5a322c6cf0c89 0x1b3c35046978d9e 0x1ae636786b88d43 0x1b32361c6cf0d85))) (q (q (w 0x1b3c30c46c78d9e 0x1a9636786a48c33 0x1942347c6910d1d 0x1a4432d46518d22) (w 0x188e34886228cb7 0x1a0a319c6910c65 0x1a4432346838d22 0x179429684e88c8f)) (q (w 0x105420884610b5a 0x1b3609684da8d23 0x1b3e09687cd04c5 0xe0a369c4930719) (w 0x1b5628e83d9063e 0x5c436bc5bd0a15 0x14e41e985848db3 0x1b4e24686d28dc7))))))) (q (q (q (q (q (q (w 0x1ba626b81c30c79 0xfc4376c3310c25 0x12d2377c41f0846 0x3a378c4930792) (w 0x1840c847cd87f2 0x4b41314901842e 0x241644e85951207 0xc3a483c1131011)) (q (w 0x17e408549098d26 0x16442ee490b84de 0xfac3f4490d89ae 0xed41b243ed87da) (w 0x9bc09184d8921f 0x1faa488c4070b2e 0x62a489c15702ba 0x209c13f812302a2))) (q (q (w 0x94c134491584a2 0x8c411281ba922f 0x64402880ae8463 0x24660c181230bf2) (w 0x1a9248dc0d50c25 0x56c444491d88fe 0x1c31d80e2923f 0x197434382e4800f)) (q (w 0x3d413b818e8c77 0x248e10a82f09243 0x4bc0ac80c50fd5 0x24960c8818f0252) (w 0x245e17a89170461 0x32c0628035000d 0x1c32493c0f5031e 0x24ae17c89298512)))) (q (q (q (w 0x24562df82891229 0x32c06280d90c39 0x15c30e492d81ea 0x24be062892d00ba) (w 0x1292498c463080d 0x184a231c46308fe 0x6c41714933818a 0x44c38742df85be)) (q (w 0x135c097830e85c7 0xa24134493589aa 0x944136493784a2 0x1e6619e87989273) (w 0xd940c884d30af9 0x187249dc067076a 0x56413c493d82b2 0x25062968576927f))) (q (q (w 0x1cc1c683c7015d 0xa2414040738102 0x250e08c86f2878f 0x246a4a2c2150e1d) (w 0x251e13c891b81b2 0x4bc4a3824d01a1 0x3d24a4c62f031a 0xc143f7494b80ce)) (q (w 0x19c1da83650952 0x253e2a38576929b 0x12a24a8c52f09a9 0x170c44e495388d2) (w 0x255e33c82bc92ab 0x177414e89598c2e 0x14bc234895b8bca 0xbe4144874312bb))))) (q (q (q (q (w 0x18f24afc25d021a 0x17942ee85c5053a 0x1d0c297846912c3 0x14bc234890c92c7) (w 0x12a42ba85dc92cb 0x184c33084690b8e 0x3d402e8057018a 0x1eca4b3c20d0406)) (q (w 0xa24128896701a6 0x257c101820d12c6 0x7f410a8203041a 0x257e08c82f88f67) (w 0x1ecc37e873d0512 0x1bf616381fd0ade 0x17742ca80ed04f1 0x11a44b2852f030a))) (q (q (w 0x56406589328f67 0x16542e382790cc2 0x178414c89589267 0x1ecc38c49339266) (w 0x17742e283848f67 0x24bc23484a90aea 0x252433047b38f66 0x171c26b8189030a)) (q (w 0x1ecc38949498b22 0x25743a646fd8dfa 0x80c10686fd0ea6 0x255a37ec25d042a) (w 0x17742e2829d0ce2 0x259429781290bca 0x6cc345429d88d2 0xa643d9c2e10d17)))) (q (q (q (w 0x97414e871892bb 0x1fd449a429d85ce 0xaf23fac5910b8a 0x259e09489638532) (w 0xd0c28781510316 0x1304261876f0b76 0x19c43418693126a 0x22742ee8465070a)) (q (w 0x15e43ad85450fea 0xa743b6852f1276 0xa7637e825d05ce 0x4a42bc81ed12c1) (w 0x24d623489650a5e 0x11941c249698e32 0x7b4333896112d7 0xbc42bc82b10572))) (q (q (w 0x1db43a6852f0226 0xa7637e829d12d2 0xd9415689390e75 0x16440918189113a) (w 0x10d418284d509b6 0x14bc1fa840f0826 0xe6401383288dfb 0x10d43b6c10b0826)) (q (w 0xab408683f50f96 0x1bf42018949113a 0x14bc4ad84610942 0x97410a8203041a) (w 0x1db408c88f08dfb 0xab41fa840f086a 0x100c2b787f5113a 0x24e621a840e91e3)))))) (q (q (q (q (q (w 0x118447883f50e96 0x80c106852f12c2 0xfd437e894d042a 0x17842e288608dfb) (w 0xa6433248f18f52 0x1bf438c494d8d4a 0x17418746fd853a 0x199a4b0c19109b6)) (q (w 0x258409481ed0532 0x11941c286710d26 0x15e43fa889d0bba 0x17823fac52f1276) (w 0x1864327493b8b8e 0x1c624b4c13712c3 0x16dc2fd496d8fea 0x100c37e896c92df))) (q (q (w 0x23c056429d853a 0x6ec007837306ee 0x9543b6840f0826 0x20c13685b104a6) (w 0x46408585f90102 0x11842348769058e 0x83437f874f12b6 0x7f410b82150406)) (q (w 0x1ddc297818304ba 0xdcc49a87f486e7 0x197214ec29d0eee 0xdce10f866b05ae) (w 0x87c37ec6750cd5 0x24d633a86b28feb 0x9bc13682510529 0x3d401a818c92db)))) (q (q (q (w 0x24d41df497180ae 0x25ce30b8668926b 0x6c26d4975843e 0x16ec1a1842692ef) (w 0x25ee19e838c92f3 0x6c187861d0d31 0x183431580d092fb 0xfd421a842a92ff)) (q (w 0x3d40c382789303 0x25de0978976830f 0x260e1c282cf0ccd 0xa2417d82c511f5) (w 0x39400749858bfe 0x7043fa498781ce 0x26263d4847f03ca 0x1c3c495c2c71255))) (q (q (w 0x24ca4c5c113021a 0x24ce0e180ed03ca 0x17940e081e512b5 0x7f412e898b1266) (w 0xa6c2ce49338226 0x263e0e1895c931b 0x17740e081e51291 0x263c2f049498bca)) (q (w 0x263e0e189750b8e 0x26244c5894903ca 0x97408981111266 0x7944a6493383fa) (w 0x11fc3d489498382 0x38c00080d0929b 0xfac40c83be9313 0x19bc35e86b90912))))) (q (q (q (q (w 0x17924c8c21f0cd2 0x265629a89938382 0x19fc18386b7077d 0x23c41f582bd080e) (w 0x26440d884a910c2 0xefa33fc4a9132a 0x101c33283070d72 0x218447883eb0562)) (q (w 0x2646158893a8d6f 0x19fc0ff86b70951 0x9d42ce467f932a 0x13344b8818d000e) (w 0x17141f5840709a6 0x32c062886112b6 0x184109820101ea 0xcea33fc9950cfe))) (q (q (w 0xc2c071881f123e 0x3d405980d10002 0x1ade2a883bf00ce 0x18d434d86bf0d72) (w 0x19ac334866f0c5a 0x18b62548995043e 0xefc35986630b39 0x133c0038037103e)) (q (w 0x634059812f09a6 0xaf231ac25d01ea 0x19c1df86b30cf6 0xefc19d881e8cc7) (w 0x184c30e86b50d46 0x4bc26980d9123e 0x3d40c6863501aa 0x171422485dd0cc6)))) (q (q (q (w 0x12a412e886111e2 0x18b40d881e703c6 0x79e499899504ba 0x1a8435c86eb0d6d) (w 0x199433386310c36 0x79c0ff89910952 0x79e499899504ba 0x2602316c4cf0b39)) (q (w 0x18c63b3878f0b76 0x18c42db89810e21 0x112443046318e26 0xa6c31884c30b3a) (w 0x34c23d85c70bc2 0x19e415e88f08c63 0x3d412e86310c2e 0x18410983b70402))) (q (q (w 0x12a44a6867f03ce 0x265414e825d1266 0x79414c897483cf 0x48c4b646318f52) (w 0x26544c7895a8c6b 0x18c4088811303ca 0x79c25281130222 0x79e14e825d132a)) (q (w 0x135a318c03709f1 0xd431846638986 0x19a6086892a8c63 0x2312337c6130cd9) (w 0x163233fc5170686 0xa24387469b8aaa 0x1ade12885bf04fe 0xa1a35fc3f51271)))))))) (q (q (q (q (q (q (q (w 0x35430848c582a2 0x9dc0c6493381b2 0x2536373854e9273 0x25f24c0c44310c1) (w 0x24cc13c498f880a 0x25d410f824b0cd6 0xa24163826e9267 0x265e2aa85f6932b)) (q (w 0x934033898f09b1 0x25c40c380f50b32 0x263e1a18504830f 0x104a4ccc4c30c61) (w 0xb34330499b87ea 0x267e0338362933b 0x59c32c861b01c5 0x6c30dc4d90986))) (q (q (w 0x177a4d0c0b312fe 0x18aa4d1c5350382 0x794499462b8ce2 0x6fc0fe81111316) (w 0x18b2499c12f030a 0x20c42ef45d78bae 0xf1e12883c68c5b 0x3d4059862b01a1)) (q (w 0x119412e89330c57 0x20c6097818908d2 0x24ce38886bf0e25 0x18aa4d2c46108d2) (w 0x62409788310226 0x626234846504ba 0x3a315c0b312fd 0x176c26d48318052)))) (q (q (q (w 0x6c30d818c934f 0x974315800300ba 0xe089897108d2 0xc07a80671349) (w 0x17449c40038226 0xc0c3c1870c56 0x97408981ff12e2 0xa740f3818908d2)) (q (w 0x186e03389328007 0x19b249cc25d0c55 0x70c0b3821f0cae 0x136426d81e30986) (w 0x24e402e801b031a 0x8044d0818c843f 0x87e12e821f00c2 0x25c410f861b01e9))) (q (q (w 0xd9210fc1fd1316 0x25c40c3466d876e 0x268a0c3c46904ba 0x1fd249cc5350fee) (w 0x61c088893903ca 0x11940c48003043e 0xa740f3846108d2 0x61e0bb82868007)) (q (w 0x1c620c4c0571085 0x640c640038006 0x87e0e1899283cf 0x17d42fd85550c15) (w 0x4bc02e81908feb 0xfd421a87b492e3 0x59c33a86549327 0x3d401a862a9343))))) (q (q (q (q (w 0x25c430d89a3831e 0x26a623089a584ba 0x26a21e3c5bf078d 0x17fc17f49a98006) (w 0x26b631a81909357 0x26a24d7c23d05fd 0x89c0dd49a988d2 0xc144cd87129363)) (q (w 0x128430d893306ca 0x186e23489a908c2 0x26b24d2c0031349 0x184c35a49a98306) (w 0x15c03083bf018a 0x26a415688f08d6b 0x112c26985dc91e3 0x184c1f686a9080e))) (q (q (w 0x6440c780c5006a 0x26a606586b501ea 0x12924d6c08d0135 0xc14e84a91352) (w 0xfb24d4c9a50c36 0x3d40c78407006a 0x26ce03383070196 0x186c00189a51352)) (q (w 0x17344ae85e0934b 0xcec34e86750cba 0x5644ad84d306c2 0x63c089815b02a6) (w 0x173603381910252 0x26a63a3823d0ded 0x173449586b78d6e 0x444089810d04ba)))) (q (q (q (w 0x24ae033818f02a2 0x13cc2a782991041 0xd9424f85eb03da 0x170c2ee84d306c2) (w 0x4a40c7892b0f52 0x24cc495c0670322 0xc30d89a505c6 0xa644924933853a)) (q (w 0x54c4ad84d31072 0x24960c88129031e 0x44408986b71315 0x134c49489108d6f) (w 0x54449286b69253 0x97435bc0f3031e 0x269449982e30226 0x24ce30d8003053a))) (q (q (w 0x19740f486350315 0xbc44c882ad0572 0x1acc001870f0306 0xa7430d84a9077e) (w 0x23c4252463580c2 0x23c4033863491e3 0x268a31ac61b0006 0x171424448f180ce)) (q (w 0x258a244c7a90bc2 0x259c33d890d0a6a 0x122433d82e704ba 0xefc35986b10d7a) (w 0x122625484a500c2 0x25c4244825d1345 0x9744b8863511e2 0x122630d8003053a)))))) (q (q (q (q (q (w 0x26a31ac7990719 0x4a40a9808d00fe 0x18940308191031e 0x184430683bf0c4e) (w 0x24bc0c480c50d76 0x1ad4493407f8196 0x26cc06584a900fe 0x122430d8003053a)) (q (w 0x26e1cd838c80ff 0x1fa1dfc2290375 0x24544d4448985c6 0x18960888669058e) (w 0xfd438884350c69 0x1c4c23884790e3e 0x1adc12e86250b9a 0x24cc30d829d04ba))) (q (q (w 0xc244807f0226 0xe3404880ac8b9b 0x9b412a800f00da 0x245c1ee80731232) (w 0x11c423c87110de6 0x26bc37940738c0a 0x12642f380730e3a 0x642039c111021a)) (q (w 0x1c4c07989251252 0x170c2ee811304ba 0x24ac1638073058e 0x24cc03f84890b9a) (w 0x1c64001829d0c36 0x1a9436f85368007 0x1fe15c87ea80e7 0x1782048c4690949)))) (q (q (q (w 0x824332429d8b8a 0xc38a448983fe 0x261411988fa8007 0x17ea2e6c5ff0b72) (w 0x1554282861b8b4e 0x10b2312c3430b76 0x18d62df834501ce 0x101a334c3f50861)) (q (w 0x17fc47d467b87d6 0x8cc11388e88d63 0xc2c1b046b58bfe 0x1ade16389368617) (w 0x189235ec15b0319 0xfd44bc46258a2e 0xcb421448e9886a 0x24561a1838091e3))) (q (q (w 0xe5419449178a2e 0x2c48cc40f0822 0x109c02580e8924b 0x11fc35449278856) (w 0x24ae1f589309253 0x129a498c2331361 0x16ac1354933876e 0x34c196843092c7)) (q (w 0x2444156883892cf 0x11a429787fc9223 0x9b42fc81008ffb 0x8a611480aa930b) (w 0xbc24c5c5c50bb9 0x8c1bc49a38572 0xab42f249a58702 0x26be22885d49353))))) (q (q (q (q (w 0xd161a280e70851 0x150a4d8c3fd001d 0x21408545438ab6 0x26d641a82689367) (w 0x26de2fc85b104d9 0x8724dcc6a30675 0x18c33649bb8dfa 0x26f602c80f48cdb)) (q (w 0x1b7a4dfc2ad04d9 0x270629b83110d2e 0x186448d816104f1 0x15424e1c6650cc2) (w 0x7c05549c58dca 0x15542c4401f815a 0x83e10782f0938f 0x4ca4e4c495084d))) (q (q (w 0xadc2ef49cb8392 0x273e1d48350939b 0x11cc4e8c46d0719 0x3f24eac40d13a7) (w 0x1b6c29b49d78172 0x44449949d98c2e 0x27761d3835493b7 0x233a488c3071221)) (q (w 0x14bc31648cf8b7a 0x1ad24f0c30713bf 0xd8235ac5b50aaa 0x1041a849e3860e) (w 0x22de01f88b693cb 0x277a4f3c5390b1d 0x140c0bf49df856e 0x129a4f4c04d03ee)))) (q (q (q (w 0xeec25449eb876a 0x27be12a800e93db 0x23aa41fc10d107d 0x230427348eb863a) (w 0x1834349831093e3 0x27d61fb841293e7 0x27de29d814709c9 0x13924fcc3b50945)) (q (w 0x23ac20a49fb898e 0x27f6024817e91d7 0x18724ffc049001d 0x1bbc500c0d701b6) (w 0xc0a501c6a9070a 0x203a118c1190462 0xc0e2fb85f511aa 0x1032502c30709b1))) (q (q (w 0x23aa503c4390636 0x10cc3e548eb8872 0x229603188a48f97 0x5fa475c8eb04d5) (w 0x11f42524a0983de 0x87c1784a0b88ca 0x3742104a0d8572 0x284626385b2941f)) (q (w 0x9bc13482551061 0x12d2509c2c70826 0x105250ac3d9086e 0xf7c25d4a17863a) (w 0x286e19f85049433 0x17c250ec5b50abe 0xa8a50fc5b50aaa 0xf241c64087810e))))))) (q (q (q (q (q (q (w 0x288e24985f69443 0x7640a64a258ab6 0x1ed62dd87b4944f 0x28a60a0828f04dd) (w 0x4d2515c31b0821 0x131c3f04a2d8c9a 0x28c618d84ea945f 0x28ce21583a70859)) (q (w 0x104251ac1130949 0x10aa51bc40f072a 0x3d251cc4270096 0xf141c14a3b80c6) (w 0x28fe04282a2947b 0x29062cf85a91471 0x28a2521c3cf096d 0x5041354a45858e))) (q (q (w 0x292618d8414948f 0x1502525c3f9081d 0x131c27341dd83ba 0x12342e7845e949b) (w 0x205615c8814949f 0x294610c83b90af5 0x28e2529c1db0a81 0x8542bd4a5587f6)) (q (w 0x296615b826294af 0x163252dc085015d 0x60c2934a5d878a 0x29862ad858c94bf) (w 0x101a531c351084d 0xfec2154a6588d2 0x139c51384e294cf 0x16fc1434a278b5a)))) (q (q (q (w 0x29ae0f5855094d3 0x9aa536c1710505 0x195c0b34a6f84a2 0x29ce0eb814c94e3) (w 0x29d61ff80fb0181 0x29de145814114dd 0x17f41c383c90a85 0x29e63d282788a87)) (q (w 0x10a4215834d1361 0x21408149b18b76 0x8843e04a7b88ee 0x29f62de827e8f83) (w 0x141253fc3e90841 0x110c1c24a818b6a 0x264e2dd89929507 0x14323ffc5bd0ffd))) (q (q (w 0x18f2542c5550b6a 0x58a543c2d705b2 0x2a2627a84f903d6 0x129a36cc4c70db1) (w 0x20e2078c36301e2 0xfe430f4a8b88d2 0xf0c1e7838c951b 0x6430e8a82951f)) (q (w 0xe32548c2630bc2 0x2a5623c8a9388e2 0x27262db83fb1391 0x13a254bc2bb0bc1) (w 0x145436c4a998a7e 0x16b423987ba8db3 0x2a6e0e485e48f77 0x2a760fc83af0ad1))))) (q (q (q (q (w 0x2a6e15d8a9b04c5 0x108254fc5ab114d 0x2a8607082790072 0x107a44ac1771129) (w 0x1840c647b98f72 0x2a962d8826a9547 0x2a9e1fa84351455 0x1a9a4c7c4c7131d)) (q (w 0x11ec2fb46778cee 0x16a42184aa98a8a 0x170c24085ea9557 0x2abe29b85de955b) (w 0x15da558c7e50aa1 0xc6c2094ab38a8a 0x29762ad8a5c956b 0x28d255bc39109c5))) (q (q (w 0x16f444a4a358902 0x108c44f87b8912b 0x9f413f80d30b5e 0x44c178489f8b7a) (w 0x2aee23a840e9573 0x1eea0eec39d03b9 0x17f4378439d8872 0x1eee08d8a7a8de3)) (q (w 0x232a53dc2891195 0x6fc49c48cb8bfe 0x2af610889a29273 0x1fd2181c5b90605) (w 0x20ec47547f58b6a 0x1ec004807c91d7 0xf941c383e280f7 0x14242d0850c80fb)))) (q (q (q (w 0xf961fc892487c7 0x1b9c33085310aa1 0x57402b818c8a13 0x14c62fe8a188a1b) (w 0x12fa492c15b04f1 0x35c2104a1987b6 0x2b061978abf87e2 0x28dc01484e10651)) (q (w 0x2b0e19784f48053 0x16e42d94ac58986 0xf6421c84b4958f 0x2b2e06b841e9593) (w 0x11d4566c11d097d 0x2b3e30183d90872 0x1b2633a86c9090d 0x104c568c369081d))) (q (q (w 0x16dc1fd843095a7 0xe14233840695ab 0x9e256bc61d13e6 0x1fa126c0df049a) (w 0x1fe20385e10036 0x25a256cc1bf026d 0x6fc06580cd018a 0x25a6033818f031a)) (q (w 0x1c7a56dc0dd14f1 0x1f0256ec7150902 0x27ac38e47c1857e 0x1fde3fb889c95bf) (w 0x21e62da88790a1d 0x10c2570c4690945 0x12ea571c5b70922 0x128a572c3d308ee)))))) (q (q (q (q (q (w 0x15ea573c4450892 0x22c2574c1e303d6 0x1a9a575c28d02e2 0x43c10744498892) (w 0x12402684288d4f 0xf4020842895db 0x16ec1a1888095df 0x172424185ea9103)) (q (w 0x2bce351833895e3 0xe3257ac4830c79 0x104a57bc3d50796 0x19640b24af98b5a) (w 0x28bc3bc4afb8c32 0x263a517c75d0eee 0xccc27c498f8a26 0x7640e6858895fb))) (q (q (w 0x25864b0813495ff 0x2c06330865702c5 0x1222581c3b50af5 0xed447e4b05859a) (w 0x2c2608c82fe960f 0x2c2e13c859909ed 0x3942154b0d82b6 0x11aa587c3fd0b7e)) (q (w 0x2582588c6710d82 0x13aa4b0c2630032 0x119c54341498292 0x2c5614588269627) (w 0x29b258bc47d0d51 0x1041a74a6d8b7a 0x2c6e28885069633 0x141258ec12d0321)))) (q (q (q (w 0xce258fc507009a 0x22aa590c6a90d3e 0x56c0c74b2382b6 0x27b608889ec964b) (w 0xa02593c5330c79 0x63a4fec27f13fa 0x16d42f94b2980c2 0x2bce30e8af29657)) (q (w 0x183a596c2ad12a9 0x143c307c287065a 0x3744244b2f8b7a 0x2cce1f8859c9663) (w 0x12ea06fc0df083d 0x94413f4b3588ea 0x2ce600c8132966f 0x2cee0e281cb09ad))) (q (q (w 0x224a59ec6131251 0x1982449c33501c2 0x2d060998b3f8c9a 0x2d0e2e284670bb9) (w 0x15425a2c0670321 0x1341a84b479042 0x65c0c984ea9693 0x65e2a4863c8327)) (q (w 0x198a5a5c26105e1 0x177a5a6c52f025a 0x3c42114b4f8b86 0x1962078c3b5065e) (w 0x22425a8ca890c32 0x11c1a84b5388ca 0x32406189c296ab 0x204e240881296af))))) (q (q (q (q (w 0x13525acc4650945 0x1fa226ac4d91396 0x91c13149cb8186 0x2d7600d862a96b7) (w 0x2d7e30e86990625 0x1faa5b0c9990c31 0x119c33d4b639272 0x13625b3c30716cb)) (q (w 0x239226cc12f061a 0x2dae0ae8b69866a 0x87402f80590cdd 0x2db60f48b288cdf) (w 0x12da5b7c06706c9 0x7a40c74b7187b6 0x19840ac861296e7 0x2dde06e879496eb))) (q (q (w 0x17725bcc15b14f1 0x12925bdc5c50886 0xacc2ef4b7d92d6 0xa2c1424b7f8b8e) (w 0x130c18389509703 0x15ec0e185769707 0xcc0188848970b 0x197432a4b8781ba)) (q (w 0xb3c3324b8982ca 0x164427b4b8b85aa 0x2b25c6c54710ea 0x11f431e45838b06) (w 0x2e460f6857a971f 0x224a5c9c47d0709 0x7b427b489382c2 0x57457e4b9583d2)))) (q (q (q (w 0x2e5e0e5857c95fb 0x184a3d7c3070f5d 0xe40c74b99819e 0xce45cec0331737) (w 0x2e865bd86c8973f 0x7a414c81c50cc9 0xbc40c781910c32 0x2e8e07680ef01b6)) (q (w 0x187454189f3080d 0x2e8c3ca8421066a 0x85406280cb07d2 0x187419a8420974b) (w 0x110c33d4ba79402 0x2ea634c83850622 0xcd40c7802f14fd 0xa7c339402f82ba))) (q (q (w 0x1e5422586a894ff 0x167406280cb1746 0xfa430c861314fe 0x130c01780c50196) (w 0xa86150844c805f 0x19942e3829f0b39 0x31406583e90c32 0x111e223859c853f)) (q (w 0xfa45d5cba70709 0x2ebe0f4818a975b 0xbc10481ff053d 0xbe12e84c316d6) (w 0x280430e8b9d0841 0xfa45cf8420973b 0xfa45ce86a31746 0x3d25cfc0c50196))))))))) (q (q (q (q (q (q (q (q (w 0x177a5d8c05705da 0x6342c884cf0562 0x19540b3829f0cc2 0x3bc06d86130c22) (w 0x7fc10480c50196 0x19842338990853f 0x119c14e44cf8d52 0x32c14f8ba29767)) (q (w 0x2d9c1c2429f818a 0x32c1f48b9f173a 0x2ec43094b9f818a 0x2e7c10481ff099e) (w 0xbc06280cb053e 0xe145b38338805f 0xbc384429f8d46 0xa7e30e829e805f))) (q (q (w 0x198a267c5350bbd 0xb4c28486610252 0x247c30982cd05a2 0x32c14f450996d6) (w 0x63a5d8c0c5173f 0x6240ac805705da 0x32c06285091762 0xbc38483e9141e)) (q (w 0x16541508672805f 0x2eb423385c50b3a 0xfa426184d90c32 0x1e5406d80d704ba) (w 0x14260f28b728543 0x6340c881e302cd 0x2ede23b838c976b 0xa845cf4bb988de)))) (q (q (q (w 0x1e5420e80d701b6 0x191c08b42a187d2 0xa6c2f04b9f870a 0x110c225859d0ce6) (w 0x13640628bad0c32 0x9741f484c316d6 0xe40c644d98542 0x2eb606d80570842)) (q (w 0x108432a80ef1769 0xfa45d68bb10c22 0x255a5ddc0c50196 0x178c2ce829b049e) (w 0x112c20384d309a2 0x175c2ef424f8886 0x7943328a7f0532 0x1a945ce81290b86))) (q (q (w 0x32c1f48483070a 0x200a14dcbbb018a 0xfa414d840709a6 0x4a412786c91776) (w 0xfa412e80c51776 0x17742e382bc8537 0xe1426986830bca 0x93c14d8469080e)) (q (w 0x13640628bbb0252 0xbc12e83e90542 0xa6e34382e0849f 0x18440f685e90496) (w 0x56c5b5891f04f2 0x31406580dd0f2a 0x197457a829a8543 0x92c0c7812903ca))))) (q (q (q (q (w 0x5645508057175a 0xfa450782a11762 0xbc12780dd0f2a 0x2cec267402f8e12) (w 0x2aba127c483150e 0x171c2ef429b8b8e 0x63c0d681668543 0x13665da8ad9026e)) (q (w 0x4dc0d781ad05c9 0x1804144874085cb 0xb1c17f82f90e3e 0x29fe32d8bb492af) (w 0x193c26c832f15ad 0x3bc30886190caa 0x37406b80db0196 0x9741f48795083a))) (q (q (w 0x28041c24aaf805e 0x824158829a9763 0x1c3c5d28ba30912 0x186432784d90dbe) (w 0x32c06286110caa 0xd8412e80dd01b6 0xa6e20d80ef080a 0x2aba5d1c2cf0911)) (q (w 0xf0214dc02f0536 0xb940c88213042a 0x27cc241899f0e1e 0x184c20d8bb1162e) (w 0x186432786b30d0e 0x97406e80db0c22 0xbc1f4829b080e 0x3bc06280cb155e)))) (q (q (q (w 0xb9608e87168537 0x4dc0e481c50bc5 0xb944ab81fd0322 0x2a0c5d8844b0906) (w 0x1ace06e825d162e 0xa6a4abc1fd05fd 0x1874309864f0d66 0x32c557802f0c32)) (q (w 0xa6e07780db018a 0x2e7430e8ad91759 0x3141c286b38ca2 0xfa412e802f0196) (w 0x1c3a4f9caaf0886 0x193c26c4b9d85a6 0xcc430886190caa 0x2e965d48067065e))) (q (q (w 0x10825ddc4830709 0x32c06286b3174a 0x48c1354ba587d2 0x90c12584890322) (w 0xcc435586190b3a 0x112c5d48067065e 0x9c414a82d3090e 0x2abc210870f174a)) (q (w 0x31414d86b30da2 0xfa412e802f0196 0x2ace55985fa974b 0x44c07a80670621) (w 0x1acc34c8ba50e1e 0xbc06580c50536 0xfa44f9840704ba 0x3143598a8293e7)))))) (q (q (q (q (q (w 0x2a0e1f4825d0196 0x97435986990621 0x2725d2c3e9080e 0x19941058191038e) (w 0x121c225859d0496 0x13640a9808d1776 0x190432a864f022e 0x184430c89690c4e)) (q (w 0xd6419880f50d56 0x101c5d28067065e 0x1acc36884211506 0xfa412e80cb018a) (w 0x2b640c7408d85ce 0x2e4c046409d831a 0x31414d86b313e6 0x9741f48aaf0196))) (q (q (w 0xb82017c709005e 0x1a1c34082bd035a 0x1c2a046c6110c32 0xbe01781c7819a) (w 0x1edc14c81ed05b5 0x1864339429b8f52 0x133e15c84ce89b3 0xe32313c1ed1111)) (q (w 0x4dc0c54673891a 0xa8615882a08d67 0x1982184c3090fd1 0x236c5c646d194e2) (w 0x25a60bd850a91b7 0x6420f3c01103cd 0xa1a4f9c0110032 0x145c5424a718b72)))) (q (q (q (w 0x2abe32a8bb49507 0xe12100c2010cc1 0x70c0c84ad98b92 0x1e7e092879e971b) (w 0x14442aa84c71501 0x2ea635286ae974b 0x8025dac4670d51 0xacc5ad42018416)) (q (w 0x268619789a08417 0x17725adc1e5031d 0xcc41844bbd8b2a 0x2f062dc85f4977f) (w 0x13ea012c02514e5 0x2caa539c15b0bd2 0x55c27d4bc38aaa 0x131c2aa8b1a978b))) (q (q (w 0x9842f24b1b8b6a 0x2f2629b85e4978f 0x13ea5e5cbb30d91 0x7940c54bcd82b6) (w 0x1a5c3274bcf82a6 0x2f4e28884e297a3 0x17da5eac15b0671 0x2f665e68bd78a8a)) (q (w 0xba5e9c4c717a5 0x80c2be4bdb8306 0x1b225eec5770aa6 0xab45d94bdf8886) (w 0x1d042e6878297c3 0x16e445389fc97c7 0x180c53d48a784a2 0x2f9e168866497cb))))) (q (q (q (q (w 0x24345f4c88d0bc9 0x2f8c3c24beb8a5e 0x1d1a39bc7370ea2 0x2cec15e4be38aaa) (w 0x2fbe54386c897db 0xfa406580c51755 0x1d542e6878c97e3 0x9445754bf38e8a)) (q (w 0x3145d5871a95d7 0x1c345328aeb061a 0x11f401783e90e1e 0x1782186c41715ba) (w 0x16542cc824b17da 0x2c841c28aa10d06 0xc3440c8bf1141e 0xc3612e83e908fa))) (q (q (w 0x1a0e5758be30bed 0x136432c81b102c5 0x1eac27b83350c32 0x2da426c41638986) (w 0x58c2a881b103d6 0x32c05a8ba70dd6 0x130c5ed83e90b3a 0x1a0a0b1c84d04ba)) (q (w 0x1cdc5f9870f0c02 0x112c0b1884d04ba 0xbc38f847b0d92 0x9cc3134163861a) (w 0x2fb42f185350cca 0x183430c824b0cf2 0x6c626183350b3a 0x136630085ff0f05)))) (q (q (q (w 0x154618087c105f9 0x2e1c07a810d09b2 0x97414781b1053e 0x31450780cb01ba) (w 0x1c7c426870f07d2 0xc340b186c90896 0xb020b1c1c7005e 0x6c618082fd0442)) (q (w 0x914550429f8c02 0x178e5228788861b 0x23f2313cb070951 0x2efc1b146798036) (w 0x127c33c80c501e6 0x299400d847d0c4e 0x147c4f8462787d2 0x189c2f187190282))) (q (q (w 0xa3c1f48a65060a 0x1dfa2f1c163005e 0x18042a84627948a 0xbc14782e50c4e) (w 0x189c522878a8c4f 0x58e2f1802f02c6 0x71a103c2070cc9 0x1541b1416382c6)) (q (w 0x4f429d84ea80ab 0x58c38745e38a3e 0x189e2dc88fa82c7 0x1c6233cc28f0e15) (w 0x1f142fd46839452 0x2a2239bc5ab04a6 0xadc2f246318c62 0x187401984208f83))))))) (q (q (q (q (q (q (w 0x44c0628a0101ea 0x6c23e838507d2 0x1f160b183e9080e 0xba47ec59504c5) (w 0x1f1436449f18516 0x2e1c168807e9453 0x3d2522c3e91322 0x3740628a4505d6)) (q (w 0x112c0b185e10e1a 0x14545264a459452 0x299615b8bca949b 0x2bae15782b50cc9) (w 0x112c2f082ad04d1 0x291412889f11452 0x28a647e85e08897 0x112c3854a4589a6))) (q (q (w 0x58e3e2816314ca 0x112e07083310841 0x58a3e2c46902c5 0x3d20b1c7c517be) (w 0x8bc0dd405380a6 0x9740e347c58446 0x299608e870e838f 0x2a22583c1411629)) (q (w 0xa3c39c4a898986 0xa9c3874b1593e2 0x1cbc146873096d3 0x1954544472f962a) (w 0x1cc62ae858a8cab 0x2a2638580d316d1 0x1c321c8c39106f9 0x58c3ca80d311ce)))) (q (q (q (w 0x27c438648e78e16 0x58c5bb88e70e16 0x15ea0b1c71f019a 0x94453648e78a92) (w 0x5960f4816494db 0x118c5d84b15849a 0x12043ca80ed0196 0x263415e446382c6)) (q (w 0x1ea41888535099a 0x13362e184071006 0x1efc14080b9001d 0x9441638793020a) (w 0xcc438684cd08c2 0x1a043498613005a 0xfa435286710d52 0xb9406580c50906))) (q (q (w 0x118e0b18463005e 0x118c2108a011775 0x1c3c0b183e90196 0x93c163868288c7) (w 0x32c30e8aa10b32 0x2eec01783e9018a 0x13360b185c308c6 0x16641278a470ea5)) (q (w 0x32c30e8aa10486 0x118c5dd84cd018a 0x58c2e1802f07d2 0xab43f844638e16) (w 0x504263826d09ca 0x166428d824f0ea6 0x2a843aa874b0486 0x32c30e8ba70662))))) (q (q (q (q (w 0xfa41478a0f018a 0x1c2c0b18bbb0b86 0x93e01784630e5e 0x184c3448bb50535) (w 0x1e5401b80b30196 0x2ddc1f48163083a 0xb4c0b1424f849e 0x314065861c8537)) (q (w 0x16f40b8827e88c7 0x2eec23183350e36 0x58c38683e90842 0xbc386825113e2) (w 0x13362318384805f 0x58c241868181b6 0x20d4136402f805e 0xbc14d824e8d07))) (q (q (w 0x101c2338680805f 0xa6e017879507d2 0xb54059840500fd 0x107401b82cf0b86) (w 0x58c127879507d2 0xbe385802f0536 0x2e2a03fc1c904c5 0x12ea0b1c5c310be)) (q (w 0x180c43f424f8792 0xfa62a585788537 0xb6a017c1c7005d 0x1a1e32e86818d0e) (w 0xaa344c88f0a0d 0x243a397c4eb03ba 0xdea3cac0110036 0x256218cc3cf0632)))) (q (q (q (w 0x1fc60f683cf8396 0x2c5a43fc5590a0d 0x7941f4498d8c26 0x15240af84f693e3) (w 0x25062a28940948f 0x28ea5b4c2cb04d9 0x4740d84b77821e 0x14e418b84ea8363)) (q (w 0xfa610283e89757 0xd3a5d8c54507c5 0x16842734bb58abe 0x222e445800e977f) (w 0x6025e5c03109f1 0x69e0d581a703de 0x18f25edc1dd0215 0x7a44ae4bdf88ce))) (q (q (w 0x1f7a5f6c27917c7 0xf4c25f47df821e 0x2fce1e8858e97e3 0xdf20d8c28d0361) (w 0xa7a5fac051065a 0xcd43f4429f823a 0x1fae0b087ea97ef 0x4d25d8c32d1761)) (q (w 0xb345f34b3f967e 0x2fe61e9838c97cf 0xedc1b14bfb8792 0x36c19a887097fb) (w 0x1e7e095879e97ff 0x236e20f80d311b5 0x53240ec1111039 0x52c2734c0183aa)))))) (q (q (q (q (q (w 0x155c1c64c03863e 0x301e2b08506980b 0x1c32344c6890a15 0x20a46034c0981ba) (w 0x286a414c5b50376 0x5445d84a1b8aae 0x27ee28889fa9763 0x2bc05381f1047d)) (q (w 0x302e02b80f4980f 0x20aa606c11b0159 0x158444a482b80b6 0x30460928262981f) (w 0x100222cc45901f9 0x1ffc15580bf08b6 0x16c0c740bf84ae 0xaae21b888080b7))) (q (q (w 0x263a22dc49515a9 0xa2c53648818b76 0x29b628e8baa931f 0x17ea50dc5171435) (w 0xa3c2a84ad58b72 0xa6e08e829a8aa3 0x229a39bc5a50e6d 0x1458a48a78512)) (q (w 0x268619889a0962b 0x2b5a046c2990119 0xd041be4ad787da 0x167c2d582869757) (w 0x304e0e585788b3f 0x154a60ac1591641 0xfc1be45539042 0x3d4028837c9043)))) (q (q (q (w 0x8441028666982f 0x306e50d838c9833 0xd9e1b3838f064d 0x1f163e2880b1051) (w 0x34c28585af050d 0x16f43fc841f065a 0xabc4b048298902 0x36c20f4c1d835e)) (q (w 0x30860188166983f 0x6ea611c02f0e25 0x10e450c4c2582ee 0x131c28987e09433) (w 0x7240df857c984f 0x30ae1088b8a9853 0x15141f187a10c1d 0x120441485930bd6))) (q (q (w 0x30ac178460f8b7a 0x20a657883848f43 0x107c37783ef0d51 0xca61c783289857) (w 0x2e2c3d081ad15d5 0x30b612b82868f43 0x151428785af14f9 0x16f421187b9065a)) (q (w 0x30c61f88afa985f 0x30c2619cbb10f71 0x37453c841f05b2 0x30d601c84229863) (w 0x20a261bc0e104f2 0xb542f482cf0cce 0x292621c8a489053 0xecc3848b6f0e21))))) (q (q (q (q (w 0x30ee190838c9873 0x25363dc86ef1299 0x3d2557c611155d 0x1a4c1894c3d821a) (w 0x302e06d8c0a987f 0x1ee24dec0db1379 0x30c24a6c94d03da 0x30c606e8a79186a)) (q (w 0xbc25a5cb4b0321 0x1f641c64ba39746 0x9c01180a6986b 0x1561dc80549883) (w 0x120c621c3ef083d 0x37e1f880de988b 0x311e1c783a30719 0x1e7a49fc0e1127d))) (q (q (w 0x21a43674c4985ae 0x312e122890290d3 0x24924bec24912f9 0xedc3884925848a) (w 0xa3c17d4c4d8de6 0x37440e428f8472 0x25d60f18974903b 0x1b32627c06317f9)) (q (w 0x123450f46cd860a 0x314e0ad8b3098a3 0x2cc60ad832f1661 0x21c262ac5651445) (w 0x108a5ebc0dd17ae 0x2f5e06e8bd708f6 0x129a62bc2d70cc9 0x30840c54c4d989a)))) (q (q (q (w 0x164c46d4c218322 0x164c3c848db90ea 0x7b431d4c5990ea 0x31762f48ada98b7) (w 0x2f9a62fc5471619 0x42a630c2f10422 0x1b3a4dbc76d136e 0x153a4bec90312fa)) (q (w 0x164c2a7c5eb03da 0x13ac26385288bd7 0xc14296812309d2 0x194464857d0322) (w 0x108a032c357042e 0x1e4419785970c62 0x18c64f587108a53 0x23261c28a0101e9))) (q (q (w 0x305e196841b182d 0x2bc2631c3f70719 0x7ac4e24c658a8e 0x22ae56288ab0cea) (w 0xd8c1af80150625 0x2b162d3850e938b 0x1872633c32f17ad 0x1962634c0c90186)) (q (w 0xc6c1be46598d42 0x14843f04c6b8a42 0x31be598871a98db 0x1a62638c32f103d) (w 0xfbc3644c739402 0x23760df88dc98eb 0x31de1e283d10719 0xd82185c05f0615)))))))) (q (q (q (q (q (q (q (w 0xcd42114c798036 0xfc45654c7b81b6 0xcbc5608b509597 0x2dc608d8b7096a3) (w 0x31f6438827709f5 0x3743ce85e910e1 0x17a42114c7f865e 0x3072640c0dd10e2)) (q (w 0x31d42114c1d848e 0xcbc06e8c75941e 0x32160a0870a9907 0x2cda643c2151689) (w 0x2cde0b8828b0b7a 0x32260a5832509d1 0x109a499c1151265 0x12ea645c491086e))) (q (q (w 0x11a42f04c8d8236 0xfd42198426991f 0x23de2ab88f69923 0x184a649c9a5001d) (w 0x54c5ba4c958192 0x325e297857896eb 0x30c0648b75128d 0x1340be4947848a)) (q (w 0x1c5264cc5070a0a 0x259c1b14c9b805e 0x43c379496781ea 0xa1a64fc70f193b) (w 0x12345e04ca1809a 0x329619e84269947 0x19c42781e30321 0x10dc652484f825a)))) (q (q (q (w 0x244c0c74ca5891e 0xd145878c92994f 0x123c21b83c3067a 0x131c612850e8787) (w 0x322e2db8c8a984b 0xd4a654c00901d1 0xd245404425884a 0x4407a4cab8abe)) (q (w 0xae41588af48023 0x28344c88660995b 0x32c608f80ac995f 0x32ce5d2804d1635) (w 0x212a608c2bb1821 0x179265ac14b1182 0x7140c54cb78a5a 0xc401984f89973))) (q (q (w 0x3024ccc99901ea 0x3061fe825901ca 0x16962d285b1084d 0x32ee39f802f0e79) (w 0x218a032c3b900c9 0x120c3c84863821e 0x70c0c5479187de 0x322a65ec1290cc6)) (q (w 0x107265fc4910f46 0x1212660c3ef0886 0x85464b44858f5a 0x105423085e48f5b) (w 0x290a661c30509a6 0x31c5cc4a4388ee 0x58419984fa9733 0x331e1a88430998b))))) (q (q (q (q (w 0x225a664c3a106a1 0x24745c5489788e6 0x3cc45f899a9997 0x25ce4b9821a917f) (w 0x262a666c0e90861 0x124442e498b88ca 0x122c23684b890bb 0x334623a87ca999f)) (q (w 0x307a669c6c308d5 0x11ac30c83ef0906 0x1b0c06480cd0186 0xd441d485f6983f) (w 0x186266ac6010922 0x15aa66bc0c50196 0x3366285850503ee 0x23f266dc5c31099))) (q (q (w 0x337642f82bb0262 0x231a563c251158d 0x151c56148c7839a 0xfbc5bd841c9587) (w 0xed423e84a299bf 0x338e2458a3899c3 0x173c2e887c51501 0x287c2aa85190b4e)) (q (w 0x164c21047c58bfa 0x16cc22e838c9503 0x294a672c4c70692 0xa244b684e70a22) (w 0x234c192814b1912 0x339e2638a7704a2 0x33a654683f90551 0x206255bcab70fd9)))) (q (q (q (w 0x1244584ceb8b26 0xa9e1288289054e 0x2e52676c0c30c21 0x214c4814cef8986) (w 0x1ebe3d7840690a7 0x2d4602f805916a1 0x104247bc34911ed 0xe9405240298052)) (q (w 0xb021d2c119015e 0x1a541874225844a 0x29661228a5899e3 0x16ec28283ad084d) (w 0x1af603386bc875b 0x33ce02c803501e9 0x259a67ac0c31929 0xd2443e4cf780ce))) (q (q (w 0x10bc1c6487d8b76 0x1eac0f58b46885f 0x2fc25a3c4c309f2 0x333c1c64bf188e6) (w 0xbc25f8c89917e2 0x210a667c1cb0386 0x131c36b484380b2 0x33ee05c810099f3)) (q (w 0x1042229c45301f9 0xacc5ba4cfd87f2 0x304406180c919ff 0x340612282790fe6) (w 0x340e1a3806d06f9 0x19ac06d80530439 0x794332865d0c32 0x11d4524421d85e2)))))) (q (q (q (q (q (w 0x341e21c84b69a0b 0x103a245c48b14cd 0x11d46834d0988e2 0x342e2fe869a9a0f) (w 0x21a5f9c53d17e5 0x25a043c38908ee 0x21ec2f941f983f2 0x2fc62198bf090f7)) (q (w 0x89e2c282270ad9 0x17723f2c7e517b9 0x85c5944bdd99d6 0xb5c16c89589653) (w 0x89e113858e99d7 0xbf2686c20d0af9 0x1752112c301044a 0x343e15485b308ba))) (q (q (w 0x23da4f3c3d113cd 0x14e45e948f78b76 0x272452a83509a23 0x7e61d781f894ab) (w 0x17e02f80590c25 0xebe39a802f0e65 0xd3a399c14318d9 0x1ac239acba51966)) (q (w 0x17fc50f4c6d8b72 0x33ae1698cea9a27 0x142a68ac53b17a5 0xd0c263851303ee) (w 0x159e2b3856b0b76 0x4da2b5c23d1611 0x144447b4b098032 0xd94019833a91ef)))) (q (q (q (w 0x1fc43db436586be 0x170c3d482990bba 0x96407282828fe3 0xd0463542838b7e) (w 0x2cec5a04d1780de 0x136e0e284da9683 0x346625281130fe1 0xa6431e82b905b5)) (q (w 0x1a9434687b703da 0x28ee0888a3a9a37 0x266a68ec5cf0be9 0x17c07a4d1f864a) (w 0x348e2ff89969a43 0x1aa2692c00b0545 0x184c6574d2780be 0x264a695ccef1a53))) (q (q (w 0x21a696c31d130e 0xe6419340878016 0x3246764027804e 0x17ec2d5827e8733) (w 0xff40744ced8b72 0x10b41b889e49a5f 0x165460843719466 0x54187442d902a)) (q (w 0x46c23a8a18802b 0x16f41a3896893cb 0x9a413d861e9433 0x16f40c3461f84a2) (w 0xc9c60d85409467 0x99427384e5072e 0x131c2de80bf11ae 0xfe42d481b70016))))) (q (q (q (q (w 0x2fe1ff80bb07fa 0x3941c688f3069d 0x141c14383a9111e 0x203c2e9800d0dae) (w 0x131c12880bf0b66 0x187c0db81b90b7a 0x2fc2d982a9054a 0x2fe12884c70b7a)) (q (w 0x51c27281db04d9 0x131c0bb81bb0553 0x1df21ffc0bf04a2 0x1c5c56e87b70846) (w 0xd9c1b484b50ba7 0xe2422b8ad30fda 0x16cc30385d5135e 0x34c07280bb069e))) (q (q (w 0x21fc46a8a330512 0x151415481bb181e 0x1b5c283832d0752 0x2c00680bf07fe) (w 0x2fe12884c70b7a 0x9b40dd840111c1 0x13941a7853b0716 0xda6004814b1806)) (q (w 0x9442de817b050d 0x52c34143ff81a6 0x28cc1ff861f801e 0x2fc12885d301a6) (w 0x5dc0bd861e87ff 0x16f41ff832d0a16 0xffe05f8251098e 0x139419182a90a81)))) (q (q (q (w 0x3c0a5836909ce 0x141c282889502f6 0x2fc12884c70b7a 0x20c450c832686d3) (w 0x15043f684e50296 0x203c2d984010712 0x2fc12884c70b7a 0xaa2200c3690aaa)) (q (w 0xa1a154c251098e 0x174e0bd86d70096 0x3c12884c70b7a 0x113c25a461f817e) (w 0x16042d9838d08aa 0x150415285570afe 0xc8c13683ff0876 0x52c60184e709ca))) (q (q (w 0x16f40dd84010c3e 0xda42a28251098e 0x300c1a743ff8552 0x28cc36b804b001e) (w 0x131c1ff81770ac6 0xd3e1b480bf04a2 0x3a1b4c14b001d 0xffe007814b1096)) (q (w 0x2fc12884c70ba6 0x25a21a7c5bd069e 0x1502200c5bd069a 0xc8c272838d0aae) (w 0x113e263800f1062 0x1f8c227836909cd 0x14140bb82a90376 0x2fc12885bd0a16))))))) (q (q (q (q (q (q (w 0x113e263834f0802 0x6ec0bb887f0a81 0x1394191838d0fc6 0xaa4007814b09ce) (w 0x100405f82510b7a 0xd3c2278349098e 0x2fc288871c817f 0xd3e1ea8c0c8553)) (q (w 0x3c227c0e514d1 0x155e4df87de88ab 0x48c2ab89950e95 0x155e12887231202) (w 0x155c1dc883d06c5 0xa0c469888a8aaf 0x11522c0c2510aff 0x48c27481dd0056))) (q (q (w 0x85440f83050322 0x1bec37a86f9110e 0x944263807b0aae 0xd3419685150a26) (w 0x144428085810512 0x2da222ac5bd017e 0x9442274557828e 0x27c05181fa889f)) (q (w 0x13a441a839b0546 0x52c191802b04da 0x1154042844f001e 0x140427e8251098e) (w 0xaa41c4834d017e 0x9442de857e8057 0x1ca204fc0bf0a02 0x19c1af811b076a)))) (q (q (q (w 0x248c3a540a3907a 0x28c1b0435f8e46 0x28e081810d06be 0xd7e07a883d06bd) (w 0x117422882ad0145 0xc1401385b304da 0x52c1c684e907f6 0x144c12884c70b7a)) (q (w 0xd2405f832d0a2a 0xac04f82890552 0xff467280c0813f 0x9442de809f001e) (w 0x9b204fc02b069a 0xac04f84df14a6 0xae05f851104a2 0x108204fc283001d))) (q (q (w 0x1a643388a0107de 0x2d1400e83130d26 0x29f2051c215103e 0x28c3a680c18512) (w 0x1d6c3b4832d04a2 0x145428984cb0e4a 0x108601580bf0a02 0xbc3938b450eb9)) (q (w 0xac64d8420889f 0x1c9c40f875c8843 0x1dc4017877a88ab 0x2fc288802b0842) (w 0x30612880c08057 0x132c38480a30e21 0x100c19685150a26 0x28e05f82a90056))))) (q (q (q (q (w 0x7ac0b3800501a1 0x14b432986330af2 0xc4c27486930d32 0x21bc5a28123003a) (w 0x1d7422a8215060a 0x132c13880a30e4e 0x144c12e84c709da 0xac201832d0a2a)) (q (w 0x30438782a9017e 0x26a002c0bf0a02 0x26e68f8c8908a2 0x28e19084790825) (w 0x3c0728a8d19ca 0xd241fa85b30136 0x16f40158005069a 0x28a002c251098e))) (q (q (w 0x125c2ea402b87ea 0x10c422e802b071a 0x140728a8d19d2 0x131c12883f50b66) (w 0xe6c529402b8b7a 0x347c0a58c8904da 0x39c0bd8a688137 0x26c015800e8147)) (q (w 0x144412884c70146 0x61c0dd402b817e 0x1c1a04dc2510b7a 0x28e396875710c6) (w 0x94467485570135 0x28a060c4c70b7a 0x3092051cc9f06be 0xafc419816791aa)))) (q (q (q (w 0x16f414489371076 0x6ea15fc00504a2 0x1f1c41d82a502ce 0x16f442c800504a2) (w 0x2dbc3b24167898e 0x46c59a83b314ae 0x104c5258305087a 0x17544d7860708ae)) (q (w 0x1c3c38482a507f2 0x9ec287854510f2 0x34c15f80a3000a 0x144428a802b0182) (w 0x216415280bf0a26 0xb2c0b384c70b7a 0x104c23a843c8183 0xa613684e10052))) (q (q (w 0xfe401582510182 0xa2060c0bf0a26 0xac12880c1055a 0x30605f851307f2) (w 0x155a0b3c5d110f1 0x30e459a435f84a2 0x9b415680a30236 0x103c18284e1087a)) (q (w 0x26bc06984570826 0x1454289809b0baa 0x131c12885b30056 0x2fc28886070b7a) (w 0x108415280288843 0x1405f851302ce 0x131c12885b30056 0xda413640298b7a)))))) (q (q (q (q (q (w 0x13fc0bd8c25054a 0x1405f835f0052 0x131c12885b30182 0x1eec05140298b7a) (w 0x11e420a843d13ae 0x13a415680d314a6 0x28e1fb8c3b04ca 0x1c3c38e8c870e21)) (q (w 0x28c13681230e12 0x26c0dd88d50ac6 0x94426385bd184a 0x2fc28885150a26) (w 0xa6014802b000a 0x8540c881230d05 0x1c3c38e871100ce 0x144c128802b8e12))) (q (q (w 0x6e405f85150a22 0x51c54c40a38052 0x131c19080a304cb 0x6e401440a3857e) (w 0x1454288802b036a 0x9fc14480bf0a26 0xa612885bd02f6 0x28c0148ce7001d)) (q (w 0x39c46740298182 0x16f4462886e8057 0x1c52051c21504a2 0xaa401780a301ca) (w 0x3c073844e8147 0x94413588d30246 0xd7e07387148183 0x4340fc8c41193d)))) (q (q (q (w 0x9b427482ad1246 0x14b41af800f0296 0x151452b85790766 0x16f4060827b0a1e) (w 0x142898251098e 0xaa410a802f057e 0x1605180bf0a2a 0x16f409188c50315)) (q (w 0xb2c04d40a384a2 0x14051826d0586 0x16154821504a2 0x1405f85130e21) (w 0x1605f85150e12 0x1600280290e25 0x1600282bf0e1d 0x23e2014cc9b0e25))) (q (q (w 0x221c0c7809b91be 0x12cc4eb81068147 0x940a6839f036e 0x30ec23984e91802) (w 0x14073843b087a 0x142c28986d9071a 0x2fe0bd84c70b7a 0xf5403d8095009d)) (q (w 0x1f2027c473073e 0xbfc23c839f0232 0x10c42f7827d052e 0x144c027843d07ea) (w 0x16f428785610a16 0x131c274802502f6 0xe32027c6d9000a 0x231c027407b88f2))))) (q (q (q (q (w 0x30ec2748c01029a 0x131c36c838d000a 0x10fa027c00f017e 0xa1c2d8843b15c6) (w 0x131c2de850b0a26 0x2fc027800f02f6 0x12b4151404f801e 0xa5c21e86011782)) (q (w 0x95c143827f01ce 0x14fc1cd81bb02ce 0x144c2b0804f03ba 0x16f428586d90a1e) (w 0xe340bd8005098e 0x30ec271404f801e 0x15840dd843b0a7e 0xa1c2f9825709fa))) (q (q (w 0x131c2de86010b3e 0x4f461681ba812b 0x16f428a8a4d181e 0xa5c3ea8412817f) (w 0x10ec61d8473017e 0xd1c0258095000a 0x13c0bd838d069a 0xd1c1a6843d001e)) (q (w 0xa8a027c00f009e 0x33438940958242 0xd3400283af017f 0x11e420640c1801e) (w 0x30461d82870b62 0x13c1c6817b0b7a 0x3452027c00f0096 0x79431e40c18636)))) (q (q (q (w 0x486506899105e2 0xaa62f08299079d 0xafe19c865902c9 0x9bc0a589ef04d1) (w 0xda62cd844a86bf 0x1d443ab87c50e41 0x239453587aa875f 0x10861ef8c8c879f)) (q (w 0x1c5a21dc11b0a61 0x16dc42e444b99a2 0x1146232863c889f 0x22b42fd4455894a) (w 0x18f222bc5c10b22 0x12b657a841d07de 0x3152259c1ed0f6d 0x12c21244df8c02))) (q (q (w 0x13862e78ca2884b 0x279a280c3fb19c5 0xd241d645318a3a 0x59e2d38166875b) (w 0x1eba15fc039057d 0x19c5a8453f860e 0xd4e66a83528aaf 0x25a032c18300c9)) (q (w 0x25e05780a703e2 0x34420f8c3d91a15 0x7bc64c4563862e 0x31422bfc5890a0e) (w 0x29d22c0c5fd0b9e 0xae4353459f84b2 0x203c0f785068ba7 0x16722f7c5b50b4e)))))))))) (q (q (q (q (q (q (w 0x2eec2a7461f9752 0x1fca329cad90dd6 0x196615d8b4f0392 0x1b04593846b1005) (w 0x110c2f046838ce2 0x16423146a78b8a 0x14f41cf46d7925a 0x6fc26b46d98112)) (q (w 0x340728cc68deb 0xa2413f47218b7e 0x131c28987b08e47 0x124451c47258b76) (w 0xd9c2bf47298b6e 0x16ec282814b0282 0x14445e989fb098e 0xd9e5908a0e8283))) (q (q (w 0x13ea114c3df0451 0xd8227dc1e903da 0x1584407457f8626 0x1da623a8a168e5b) (w 0x25ea3cdc15b0f35 0x11b450347ab9486 0x13cc3dc47af87ee 0x37464084810f63)) (q (w 0x3742408b788f8b 0x21ec54f82408fab 0x90618082fd039e 0x20864f4882102fd) (w 0x7ea41ec12b0c39 0x14440bc83e3008e 0x7ee2ff869a808f 0x269234dc4711569)))) (q (q (q (w 0x218e155885d951e 0xe4618b839109c5 0xe023edc2510fb5 0x118c4dc487b8682) (w 0x222e10489a288c7 0x2d3a447cb9316f9 0x12ca44ac5351676 0x17f456448ad8902)) (q (w 0x231e3388908918b 0x1072467c11312a5 0xc1445048d786b2 0x14bc4c5838491bf) (w 0xefe11a83be91c3 0x16b451380210fc1 0x18764de861c91cb 0x23ce2b4880f0bf5))) (q (q (w 0x1b841c285371685 0x24266678b4e91f3 0xaa62e182a91005 0xe32270c60109c1) (w 0x15542c085fd0dc6 0x6ec40787fe8dc7 0x10c428185fa8fff 0xf7403b8c6a8a07)) (q (w 0x24b604280aa87bb 0x180414f82250481 0x19ec00d8310844b 0x32bc3338695070a) (w 0x3432120c2d1157a 0x19ee543829f8a66 0x2c9a3e2c7c514f1 0xfc0c0495388fe))))) (q (q (q (q (w 0x26565b388f892d3 0x25ca4d1c4370f55 0x25ce2bb857b0386 0x93a1d5c3ab16a9) (w 0x20cc385424f8926 0x26be077818c9067 0x27da4dcc1e712fd 0x34724dec4c70a22)) (q (w 0xda449f49bf8b6a 0x1934168899c86d3 0xa940dd493f826a 0x26761da8ae0854b) (w 0x34724f3cd2d06fd 0x1e7c4d749e9892a 0x249416b80d501b2 0x1964543479f82b6))) (q (q (w 0x12543ec87c8935f 0x3245fb47d98b9e 0x107c565842307de 0xacc49d49ef81ba) (w 0x281e0968d0093ef 0x270250cc46110a5 0x1b3420a4a3389a6 0x17ea366c4610bb6)) (q (w 0x7a43f54a39958a 0x299a3f5c24504f2 0x1f0a526c5b7092a 0xd041bc47c388e6) (w 0x299e144870a94af 0xdea124c2491665 0x189a026c04d007e 0x123c1d846278922)))) (q (q (q (w 0x2edc25f4a6b867a 0x180c08e889b1132 0x2fca44cc3d9086e 0x10e43b4489b8466) (w 0x29d601787728ed3 0x1c7444c87690051 0x29ee53d870a9133 0x1c74546cacf0051)) (q (w 0x220c245897a9533 0x122e2df843701ca 0x10dc0738501085d 0x122c007442f8b7e) (w 0x10be44c8a99085e 0xe5c25f82f30b15 0x5d4026856d072a 0xf643018a690502))) (q (q (w 0x39c3de85bf070e 0x13621b86350b62 0x14c42ea84c90b65 0xe240bf8a090372) (w 0xff421b87a714d2 0x3c12c80e50c06 0xa342df84ed009a 0x3c12c80e50502)) (q (w 0xbce2df84ed009a 0x1c120d8c6030361 0x28240fa8cb11546 0xdc4534815102fe) (w 0x4b4007825907fa 0x145c3c3804d0e56 0x16fc21b83d90a3a 0x6c414d82890e16)))))) (q (w 0x89c1cd8acc809b 0x189c21b838707b2 0x136301804d1136 0x16c4007803f14d1) (w 0xd0c3da89171106 0x261c21b83d9009a 0x4d85e6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,127008962437301),(3,3173083187703512612868),(8,2147663877),(10,1459212463588810761),(15,7674638256168252850309),(18,98967322140813),(19,116561655931021),(20,1753300),(21,8523364137141049639047),(23,712789),(35,72846562322417913339175047),(38,596755108945929915525045346436),(39,42374010715946587046437488984683856004),(41,17593662578695),(42,508946894765039623),(45,328789163828887559),(47,218257957208073),(50,8855468541822558871569),(57,504463088360833068),(61,121510666346702),(62,1080987069898621072),(63,490925348289396781),(67,123708816752773),(70,38083524775850419605782532),(72,53332622876704),(74,67707963447701947668365452),(75,62871743399174749788635270),(77,1080969473349263401),(78,88255274414892394825711620),(79,7932928714642998476932),(81,8855337980868839153702),(94,100067639189659),(95,1736757),(96,8892371100950303678637),(111,51682885427219),(120,4169428084752600719433),(144,414380648103903264),(160,4888650045273899197649841059971253),(164,8707908163811694452869),(177,1819524076029878325),(178,1324114368224616454),(179,9408970008105223291046),(195,9076838516396282732694),(196,30239321489415),(201,8707894634869595381927),(203,4169464116847885893676),(211,574473698252265855907775185030),(217,220455974060076),(227,696373),(238,16108069005),(243,2751774725),(248,77077913376038260135502000),(252,16040190086),(253,77077913376038258994585776),(256,1783457341564592145),(259,14905478150204336472081),(261,3959857188),(263,292766964148076561),(270,18610956671574681050394330355585925124),(271,6174416941),(274,631423777828900811304762532000),(276,72846082454832482526281868),(280,9445602263833949700241),(288,2292159901028925955884932053524512),(292,549493036447866899),(294,47832447107091),(295,77380661380305079072579744),(301,990895282853126277),(306,8449626711987857039533),(318,101167352037526),(321,968375087236694163),(322,1107986675685302422),(327,9445818439364976746665),(333,132506252222648),(334,6174761020),(335,62127776047145),(336,7248289851),(337,990911775527551116),(338,138001394286764),(339,1148524020133961863),(340,572007734506324014),(341,1040455223679312073),(351,459406749175447591),(352,12953559214),(367,174830805057590),(369,12885696545),(370,12953329760),(385,77380661294714143680905388),(388,3320796779372850855942),(389,55530236723205),(390,391858251249393671),(396,68010047270111171421732997),(404,1026935627428962436),(418,8191327264457543311495),(423,8301958167859664371848),(425,77077507516126396958646406),(431,1031427681110368390),(434,12027736550504988745796),(435,30830929205964564064559110),(436,391853303446970375),(441,314470622262866765796719558672),(450,3342426),(456,70126147164360480325681288),(460,26374217734),(462,1022440824767094985),(466,7637821338010592051336),(469,126457260597391),(470,70126220951342823417462991),(471,631419243692845806467982819368),(479,132503634845841),(481,8560302678328783478967),(483,968380035039142038),(487,13503584177088004661318),(494,72846230199944401588134033),(497,1071984270166769830),(498,1026939476592099475),(500,572019282331312175),(502,46734814265348),(505,14351972260597132320786),(511,70126147164364877029589126),(512,8560329705974398378119),(528,9445818456959444811921),(530,1035947224730230935),(532,999917878962077846),(534,508942495577907241),(535,8301953678007153909872),(541,9408924968812025708689),(547,441403896880578610),(548,14757823148216879308818),(549,14430150752),(551,1148541614467752086),(552,436900295038320684),(553,121508518387858),(554,3579091720553550413856),(555,9408947485154250383430),(556,122608030015634),(557,1148538315932745878),(561,459414446696620038),(578,52782934212694),(580,1819489987478298665),(598,4685864846376607006764),(601,8523595823),(610,213861857525859),(614,6040494086),(615,67076987822125),(618,88255311515560969450618884),(620,1157565304919687264),(621,486444289657118765),(623,1148541613930717359),(624,1148541614736023735),(637,6912786479),(641,5172633493308279950223075567788182),(644,3154452488),(646,56627600588807),(660,88859848194340627136561192),(664,9445818459157327061168),(671,454914145604149284),(673,9408924972660719100111),(679,13503588686185794158686),(680,1153027619627016352),(681,4649079462212430839852),(683,3800470679781305139209),(689,1085494519158907081),(691,76775645059170552631640265),(693,1153054008711544977),(703,97926681115942210632744964),(704,1148550411634614491),(705,636374026570292702559656329352),(707,9445818464106941358256),(719,120408805392531),(722,999917878962077875),(742,9408924967160811806901),(745,4362444817),(747,4021845122763840700453),(753,1085493417432424617),(757,13503588680687564865619),(759,77078282337941882249027756),(763,140754603065566),(764,125355601207437),(774,213856219611140),(775,70126220757660545743331415),(776,216055242866692),(777,218254266122244),(778,1080989268317151304),(779,213858904293420),(780,222652312633348),(781,1148553160883462366),(782,15089828505596316499972),(783,4501464976128744243250),(784,3252489),(785,3350793),(786,9408924972110560551113),(787,77380661380305078736838828),(788,3318031),(789,378330957544996868),(790,59380406452284),(791,3252501),(792,900782054391398432),(793,3350805),(796,3252503),(797,567485442510143532),(798,49481915940908),(799,3318043),(802,3318049),(803,3350817),(805,3219749),(806,3252517),(808,3350821),(809,1837538474472554583),(810,118478530806414892184436742),(811,3252519),(812,69822679785517),(813,3350823),(814,216057927548972),(815,14646976032994075500562),(816,217707194990636),(817,59380540940324),(818,222105241501740),(819,224854020571180),(820,9076798001594171441302),(822,53331213451281),(823,2271810629665761341916591130017801),(824,3186778),(825,1148541615004565708),(826,3219546),(827,405371251101163538),(828,106115288604724),(829,4685981950963511386153),(831,8892371099301170454694),(832,1765446242194079790),(833,38387564169320182544023598),(834,3187007),(835,288262265613172780),(836,628947897750361596845895303334),(837,175375997321260),(839,3350847),(840,8449581680389629706300),(842,3252549),(843,3318085),(845,1031444725486993609),(847,3252551),(848,3318087),(850,3317850),(851,6376087612),(852,3244122),(853,224307217989731),(854,216060880781411),(855,222108194734179),(856,9408947495606255362220),(857,722987208006830026910370938884),(858,1148550411634352305),(859,12953510069),(860,3318097),(862,463910897484898340),(863,120960709206217),(865,3318109),(867,3318111),(868,69275675779162),(870,65289853027080069452308521),(871,454900949786730537),(872,30829748465705265861550086),(873,140202833862860),(874,72846230253995843654844549),(875,1842018981738111008),(876,8892321549808993599661),(881,77077913376038260404134094),(884,30528992912463689322709028),(886,14647106647829904506884),(887,14647138180724011745284),(888,9408924968811891458255),(890,486444291670286381),(894,2498650),(912,569519521387309359252769267859),(913,9076667379610644005030),(914,1040457422434017446),(916,9408852906269715611783),(918,1148555909729673388),(919,72544109497560029528653957),(920,77380661380311125580972207),(921,8449626716386238996613),(922,77077913371533560258347208),(923,9408924967160006467756),(948,123709353959557),(950,68916889244808477935108256),(968,572013783632502857),(969,846777897163497605),(970,62128917127173),(971,59379802611780),(972,9408812373322977894601),(973,463909248217456662),(974,463922444504735766),(975,572013781216305193),(976,14905541230836763238432),(977,1153061708313116883),(978,51682885394454),(980,8523579452),(981,557140121105163047491669123232),(982,508967237810921513),(983,1031448024424554697),(984,38387195225429858958237718),(985,567488741313462316),(986,8523368657784919367830),(987,8523726942),(988,572017632124526614),(989,123708816703633),(991,135802304004277),(992,59379802447925),(993,1013428677710029001),(994,38387195238944507204919318),(995,103366442524819),(996,968384434159108228),(997,123709823836373),(998,117112149426308),(999,118761551667401),(1000,100617327526020),(1001,69219120699707186621096105),(1002,4685936918815998140457),(1003,1144045712428294318),(1004,77077138554231571474866308),(1005,7932928714644005372054),(1006,72845197092194933510815880),(1007,62126769537041),(1008,8560320698775009566884),(1009,9076816018191838306482),(1010,38085332768466318251393065),(1011,504464188006678574),(1012,49479231258628),(1013,255033179546553311831286497284),(1014,8855482116403384385732),(1015,117112082825309),(1016,572008835897098292),(1017,32989040255012),(1018,9408965504507341160640),(1019,508966138299252772),(1020,572010484829143110),(1021,7674768860557446594696),(1022,508962289740324932),(1023,77077544414123640489361580),(1024,454892702644117542),(1025,8523710556),(1026,8412616123095850721344),(1027,1080989267109191734),(1028,508960090381426720),(1029,633898146676441616215547707565),(1030,9445818464106941382829),(1031,140204578291884),(1032,35737685065760),(1033,572010484829044791),(1034,67077793128493),(1035,10133700616),(1036,454914145604223049),(1037,15905800284),(1038,436896996302069777),(1039,40136872591401),(1040,4848070368971887026478075889385639),(1041,8412616117598292582454),(1042,1026937276696404133),(1043,846777897297813668),(1044,572009385317376044),(1045,4169401049959085973511),(1046,508960089106333737),(1047,508960089106333764),(1048,108312969494662),(1049,106115557081140),(1050,12685058222),(1051,6174695484),(1052,50583239688252),(1053,101167217918125),(1054,15089675365617135403014),(1055,122606351818844),(1056,108308070047826),(1057,40135865663495),(1058,30240126844950),(1059,118761551708253),(1060,391851654179504150),(1061,8560320698775009263749),(1062,67077793423452),(1063,454903698095988777),(1064,7674638263316085088398),(1065,454914143926263849),(1066,1031445275444158597),(1067,454903698095939622),(1068,9224480046622218576019),(1069,8523260544995784310824),(1070,70125999554385140944257157),(1071,67077793030189),(1072,69275608629334),(1073,574474001996506921287833665669),(1074,572024230469419055),(1075,9445746397715198877729),(1076,66498890031566697129222185),(1077,118761685950660),(1078,13825794191),(1079,40135395975206),(1080,495452589698629654),(1081,1153027619828441248),(1082,572024230469492830),(1083,14362534021),(1084,77077544414117043620905126),(1085,70125667467950870095790215),(1086,8523409190731657134287),(1087,74357830281905344559308966),(1088,1071983720276877513),(1089,972895730301067411),(1090,9408965501208202059959),(1091,109960826789897),(1092,60480052568102),(1093,35737148137504),(1094,101167216959525),(1095,224306882338848),(1096,4685972950911753338924),(1097,56630687752199),(1098,69825767161901),(1099,77379554463064067738771616),(1100,1013420430030053488),(1102,67077793423420),(1103,69822255308813959751778391),(1104,62129185521700),(1105,118761551593565),(1106,62127306473489),(1107,633902377621486702610177392800),(1108,1040432681274720431),(1109,38085295852459622939680841),(1110,69825498636335),(1111,14832099388),(1112,1148519072331612326),(1113,846777897163235461),(1114,463918595878494230),(1115,9076843046387410083975),(1116,69826572509278),(1117,9445881514501657378982),(1118,1022420481855627428),(1119,8117535783455445032993),(1120,124806919266468),(1121,9408852906269715513494),(1122,77077913344508114606137545),(1123,405370150784114692),(1124,405371797366702084),(1125,9408924951217289207968),(1126,508966136420106257),(1127,53332018856001),(1128,68009493737162027396350088),(1129,1031425481885761669),(1130,9076874545743393079471),(1131,3468379744110390091845),(1132,70126220906302428157116551),(1133,55617339782623201728381015),(1134,4685981960860659458085),(1135,108309479464996),(1136,224307956195425),(1137,990895283188793477),(1138,4706086068968265568331064403099785),(1139,508963388110798895),(1140,1040453574143418569),(1141,557139516457718228401803116712),(1142,8855473062466562695209),(1143,6494006103054195196039),(1144,999917878961684551),(1145,631423777828923345247294308524),(1146,1153061708850118835),(1147,1085494519158989007),(1148,1837530227329900588),(1149,9445881518900375175340),(1150,67623992074276),(1151,1130533264211607716),(1152,62125158727697),(1153,454896551270432809),(1154,508962287257034793),(1155,508960090381426753),(1156,571992890830856224),(1157,68916889132204192324452512),(1158,59380406648868),(1159,508960089106317320),(1160,6789217026189180969033),(1161,31131979875570177766735876),(1162,70126220906306276918108296),(1164,8412688192243150422148),(1165,218256749289476),(1166,222659628245087),(1167,495452590638030889),(1168,247724370536169480),(1169,508942496047636512),(1170,463901001746030614),(1171,74357129233564152391712914),(1172,217711825920095),(1173,53332421550148),(1174,7674768869354546274446),(1175,1842018980530036768),(1176,132504104681649),(1177,436900845800923153),(1178,504452641725153296),(1179,106115490046133),(1180,6778396717),(1181,6174507067),(1182,15089684372816524361732),(1183,30225543814817483055210500),(1184,131407545245776),(1185,12953329680),(1186,105560699969577),(1187,14646976033543898365993),(1188,6040297521),(1189,40134926139414),(1190,314470623664994976676645617668),(1191,572019282331623504),(1192,62129185767492),(1193,38387564227870826728734766),(1194,69826572492860),(1195,1153027620096704561),(1196,2361457992901419450412),(1197,3984911086274843361324),(1198,567488741514788908),(1199,869298094524989585),(1200,247606143699950350403966746630),(1201,138001058799780),(1202,508962289740324900),(1203,609133602644441458771784630280),(1204,1035927981531652233),(1205,27381211229),(1206,864794494696226980),(1207,1148555359906676951),(1208,55528558764037),(1209,279807697290302658488111005712),(1210,33852284393686771089858576),(1211,59380406231045),(1212,8523395679932775022793),(1213,981902929958609095),(1214,30528476322565931942617094),(1215,378330957209452548),(1216,69275608653910),(1217,572006635061755948),(1218,68915708509054978114191514),(1219,118209782145156),(1220,688378080897443154994013593618),(1221,7248552027),(1222,3579096240094217027588),(1223,1040432131384615062),(1224,6174548027),(1225,1040449725718405270),(1226,15053047617338743529516),(1227,1153061708514517214),(1228,463926293533294599),(1229,120960709206212),(1230,508960090515742793),(1231,43985364631593),(1232,27204041003599790977957927),(1233,68010268689594547875405984),(1234,8560262142083443769477),(1235,454914694219014180),(1236,12684460124),(1237,9408924951217557602464),(1238,668502130021185303311632367622),(1239,69825028612149),(1240,8523395679932774531204),(1241,990904630581133457),(1242,101167217918126),(1243,564567156693426008650593665184),(1244,3099287214106366590982),(1245,33853243583844558072774672),(1246,1085494519158710445),(1247,1153061707843354843),(1248,33853944789817235360546820),(1249,255033179546539802133392408580),(1250,11953940565911384170566),(1251,77077913394053208803508400),(1252,1148538315999994054),(1253,49481580068868),(1254,67077457584181),(1255,1076486768202145926),(1256,1013431426489106636),(1257,123709890928846),(1258,8302007727800893161668),(1259,119859250946199),(1260,4132561619849797025836),(1261,53332622778385),(1262,1035950524204638342),(1263,508962287794004021),(1264,508962288934920252),(1265,454910296508121096),(1266,1153045213960806545),(1267,4706091021635264702561671072637064),(1268,1153061708849963223),(1269,508960090515644448),(1270,62128917282833),(1271,463922444504588341),(1272,69826572550191),(1273,3221561349),(1274,120960977641668),(1275,6174498869),(1276,508960090515800137),(1277,1085497268072390820),(1278,74357424237336549335089320),(1279,91819355553924),(1280,224855966539780),(1281,423387848835145732),(1282,454917444139032612),(1283,454893802491289622),(1284,1035925232349929606),(1285,53332421566496),(1286,50581897322528),(1287,47834259308599),(1288,9224480049372071608498),(1289,66498779337642041847226502),(1290,77380144799411771899830473),(1291,990910679573143685),(1292,995351047013048361),(1293,9076883578784056991945),(1294,9408884439714182586569),(1295,9445881521099398504670),(1296,1085491219885859020),(1297,1153061708313141455),(1298,1153061708514468047),(1299,70126147096801536703266948),(1300,50581561843748),(1301,1031443076219551945),(1302,14647165178680061501444),(1303,574468863618817452035002777672),(1304,8707908163812835532964),(1305,33853944663714794848952324),(1306,572010485164728385),(1307,118761551708365),(1308,77078097870500594793889958),(1309,53331213074449),(1310,72846340893922941463986312),(1311,8117549289861649940625),(1312,1130525566757953671),(1313,8302034751047589240992),(1314,4021845122213212553269),(1315,508963389318815791),(1316,1031448024491663561),(1317,120960776315027),(1318,1148538315999994006),(1319,9408852908469007302810),(1320,508967235931873297),(1321,131957301805245),(1322,5172623584951930333818784113606856),(1323,70125667467950870096281735),(1324,35737819324452),(1325,7674768869354546274440),(1326,77380661380308926490812592),(1327,1049465172316979241),(1328,77380661380308926557970608),(1329,4990042282019735149658621567631494),(1330,15100813376),(1331,106115288719412),(1332,968374537145335958),(1333,71939388270291888180371598),(1334,1085493418036633764),(1335,101167352160420),(1336,1148518522240155798),(1337,4685936917715345661993),(1338,139652204838999),(1339,125906363785385),(1340,423386197419933718),(1341,9445818439364641030196),(1342,1040432681274720422),(1343,123616428434603792144596998),(1344,67625804152854),(1345,9408924972109151125670),(1346,9408924972660920205478),(1347,69825028612140),(1348,1148518514588811287),(1349,53332018757692),(1350,1085491219617358017),(1351,123709689569481),(1352,36875742649865312699301894),(1353,121510330745036),(1354,14832804046),(1355,67076383744045),(1357,50581092057133),(1358,131957436235919),(1360,391858251249369095),(1362,116010826244260),(1363,125908511531209),(1364,140754602025055),(1365,9261373532570748764310),(1366,69826371133527),(1367,252556090025577527100190015492),(1368,567515133149659182),(1369,77078245480477026371338320),(1370,1031445275242807497),(1371,8855482116403384426692),(1372,53330676514864),(1373,123709555384530),(1374,62126769414176),(1375,5839044627),(1376,56630687899667),(1377,4685981958111545188425),(1379,9408965501757622247605),(1381,6308945939),(1383,1085491219550249153),(1384,8117526774615044055237),(1386,1148555359906676919),(1387,3689731660293863424004),(1389,51682885427238),(1390,139652338819167),(1391,1080917243191697440),(1393,9408852905719624155286),(1394,9445818456959444689056),(1395,53332421533776),(1396,62127776063527),(1397,1819489987679658030),(1398,999917878961823879),(1399,999917878961578119),(1400,69826371084375),(1401,3763460089243790000132),(1402,4685900884519474806828),(1403,123709689569425),(1404,124809335447748),(1405,30829305680793252013326340),(1406,463924642588205063),(1407,8892402627796626940069),(1408,17531416839961858464342022),(1409,508967237542551600),(1410,1819489987276972073),(1411,1031427681043259561),(1412,1315106070263595045),(1413,495452587550883862),(1414,495452587550908438),(1415,999917878961954963),(1416,52782799994964),(1417,572008285671448620),(1418,10847144930335655264275),(1419,217709812637783),(1420,963883583378350217),(1421,1148550411634647206),(1422,454892702644117512),(1423,9076870068535266394247),(1424,459416644847460358),(1425,3800484190580187258921),(1426,463901001410486280),(1427,508966687316852782),(1428,62125158744081),(1429,1153061709118554343),(1430,103912372576357),(1431,589329282504676333603024257111),(1432,463918595274367017),(1435,127005875413161),(1436,1315079681447624741),(1437,55531914371117),(1438,4685909896114091376644),(1439,30225285519868054475153412),(1440,2048766024654777453000669905854468),(1441,7248502869),(1442,40135395975204),(1443,38085295852459621597265964),(1444,1035941177416278183),(1445,2398315446753523138568),(1446,508963389520125993),(1447,8523710524),(1449,38387490413872933992087596),(1451,31131979925116371476004908),(1452,53332622925904),(1453,25841275027464),(1454,378340305340129286),(1455,3689727155044968611844),(1456,14942326625993236824068),(1457,30527516988283608685920260),(1458,6107603012),(1459,55531444805705),(1461,463926292795170823),(1462,26391433519121),(1463,43985364615209),(1464,8302034753247350694033),(1465,26391433519112),(1466,17531453724441157293981700),(1467,40136536670225),(1469,7248535643),(1471,7248240693),(1472,1107986125795172502),(1473,508963389520388169),(1474,62129789599789),(1475,47832446869511),(1476,30829748429675369062522886),(1477,222109872169004),(1478,490917101146767368),(1479,3579096240096901709868),(1480,62127776071727),(1482,6913015855),(1483,508950742452011053),(1484,218258762801158),(1485,319781964573900807),(1486,12885942327),(1487,432395046546055184),(1488,69276481093727),(1489,14905541204448148529184),(1490,1148550411634647238),(1491,15089900570890291265540),(1493,70125372315538792245166215),(1494,391858250309730311),(1495,26391433519140),(1496,1044962114592628775),(1497,6107603004),(1498,77077839584549018143350918),(1500,15101305038),(1502,7248511027),(1503,1112516666678870180),(1504,1153061709118423223),(1505,1153061709118578919),(1506,495452588557590569),(1507,59379802349605),(1508,13429734143800574967852),(1509,463924642386616327),(1510,495452588557656105),(1511,30239724216356),(1512,2662693),(1513,1085497268072390852),(1514,98530110949524704778838022),(1515,9445881440274957778999),(1516,77380661294669605875671081),(1517,1080994217462300832),(1518,486444291267928137),(1519,418881498482327596),(1520,12684320853),(1521,567488741514772519),(1522,8892344059559316725920),(1523,222105711337516),(1524,828761844486996005),(1525,828761844822614108),(1526,38083524775852071021019158),(1527,432397797070135340),(1528,9445818456958974992544),(1530,8560226109437797523465),(1531,3800434650984151662596),(1532,1085491219885859022),(1533,132506252427473),(1534,436889300727111688),(1535,60480052453383),(1537,8560320698774204096645),(1538,1085498917339742412),(1539,4868293345967529398097962876371080),(1540,12214525975),(1541,47831507533831),(1543,9408884439714383716527),(1544,29140413947945),(1545,508967235126427693),(1546,30830929138404521199083559),(1547,574467049787510283661124100128),(1548,1842034374364053553),(1550,30225543832836829366861830),(1551,14942434709640212832309),(1552,88859811120687052333850660),(1553,1736791),(1555,1040457422299799716),(1556,62127776047141),(1557,423386198627762180),(1559,571983915489803958286568579094),(1560,38387158331941710465400836),(1561,574473998380395573308752715798),(1562,9224371956932157210771),(1563,423386197420032007),(1565,1031444175731146949),(1566,10804707336),(1567,1747451636638851076),(1568,7674732831760427630725),(1569,51683154124822),(1570,69825095983126),(1571,131406270963909),(1572,38385424153325907069779974),(1573,454896551404675113),(1574,900799096821628960),(1575,53331213467665),(1577,463918595073040425),(1579,1819524072137408556),(1580,4685981958111276752969),(1581,567514579836780588),(1582,572018181410316326),(1583,4685981958108659130390),(1584,14905478154053365456928),(1585,117112150016204),(1586,572019281995980887),(1587,9445881440274957803575),(1588,27447959558),(1590,9408924967160811806892),(1591,1035875747950420009),(1592,463918595274473513),(1593,178676478173188),(1594,4649011899972488454166),(1595,132505782591689),(1596,40136872099845),(1597,56631157776391),(1598,495452589698629687),(1599,572013783363952695),(1601,4649043430118823370807),(1602,125905424130100),(1605,9408852905719624179910),(1607,67076719550524),(1608,9076811516241478590662),(1609,70125667467947571359662214),(1610,218256615030790),(1611,62129789771824),(1613,1753173),(1614,9664208929),(1615,12886081569),(1616,9076694401208206672007),(1618,9076811512392852299977),(1619,255033179288258360753170481156),(1620,100065692762245),(1621,9408884439714182652111),(1622,4685900884519944691758),(1623,1783476034336047136),(1625,1148550411634647175),(1626,8560320691626237665413),(1627,15905554492),(1628,274745968568901670),(1629,117661972742198),(1630,463926289976598566),(1631,77380661366794279854874822),(1632,51133398310982),(1633,7969952762093124419621),(1634,495452588758982663),(1636,1035942826683719814),(1637,572010485365874732),(1638,609133602644441523650286469254),(1639,59927746158624),(1640,15101255893),(1641,1824010631885045844),(1643,27179786246),(1644,628947897750361596845895565510),(1645,69826572492892),(1646,62129185398829),(1647,59379735519302),(1648,4169401060405856100425),(1653,571990691472113708),(1654,9408911456361325715622),(1655,6913040431),(1656,1787975236386856964),(1657,40134791921671),(1658,26642653190),(1659,609133602644441458771784704032),(1660,8560329707622524969126),(1661,846764701010518156),(1662,118761551593619),(1663,151045309478389147428267900932),(1665,70126220870269782511984775),(1666,125909182619849),(1667,8302034749398523125920),(1668,120411020501202),(1669,77077913376038260135559344),(1671,9372053999211693621403),(1672,1085494519158907076),(1673,9408965510005369061569),(1675,69218862422775455957721223),(1676,572010485298987060),(1677,572008835762855990),(1678,1153061708849987803),(1679,1031445275377049733),(1680,1787969186388164626),(1681,1148550411634589889),(1682,990911775527501957),(1683,49482922344457),(1684,27807692135049229513048068),(1685,255046176864227267147611553796),(1687,968389930576437382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2a0d8c4390f85 0x13454642278b9a 0x1c4438e8899085e 0x404229810a809b) (w 0x18f2179c2c90513 0x1adc385437196fe 0x122e2308ab4885f 0xbec14786b51411)) (q (w 0x140606489ca851f 0x15b616a8aeb1745 0xf822e6c0c312c1 0xc8c1c643e18746) (w 0x175624689be8647 0x187231ac52f17b9 0x1e8230ec0c90186 0x1b3448646b7923a))) (q (q (w 0xe4c1f046cd825a 0xf86432863c8727 0x892395c2b90ccd 0x3343a64225823a) (w 0x1e9e50c88688f43 0x1294232861d0709 0xe001870a8c3b 0x4023dec52f0fed)) (q (w 0x169c59547c388a6 0x20d408547f78aaa 0x21a66798aae90cb 0x1ed244cc0cd0005) (w 0x95413647b5930e 0x245e23e8c429137 0x38607083310845 0xdfc1f18c470701)))) (q (q (q (w 0xdc642f837086ff 0x33fa4b0c55f1445 0x34224dfc2630576 0x330c3de49cb87ee) (w 0x236250cc52f0c5a 0x2fa44b248d9916e 0x2a2a511c4690a5e 0x37438a4a8d855a)) (q (w 0xf4024837e9533 0x2a7e48086f886ff 0xc1c4f0888d1141 0x2a8e23e8b58911b) (w 0x9e2562c9c90719 0x2a124dfc245137e 0x251c3304a8582a2 0x37413c8153128f))) (q (q (w 0x19c461f4ac9848a 0x2b4e2ba818e959b 0x177a56cc3d50975 0x2b2203fc2bb00fe) (w 0x251a564c2451822 0x2c024a3c2451822 0x78e2bc803903c6 0x1bda570c4751495)) (q (w 0x21ea575c7470fbe 0x347243dc38d151e 0xb1c3854b018b6e 0x271629789c4858f) (w 0x149a595c1f3003d 0xd24405858b0a76 0x170440d45278742 0x296a405c5f10b16))))) (q (q (q (q (w 0x2f8a40dc119047a 0x7945c84a5b9536 0x9a6134870a9667 0x346a208c5a90821) (w 0x2c4466d4b35950e 0xb5c16c868296a3 0x7942bd4af195e2 0x7c03c4b558a96)) (q (w 0x1046644b69815a 0xeac0418851014a 0x21464848b8a8757 0x922484c6a7090d) (w 0x145c0f84b798b8e 0x2df65608d2683e3 0x29561c5849514a9 0x129212ac2550e15))) (q (q (w 0x25542e64b9388ca 0x170c42f82b3048e 0x27340df88fc9747 0x23f615a8ccf05e2) (w 0x1c2a165c2cb0e15 0x4e43854145828a 0x99e133870a8273 0x1c2a135c26b0e15)) (q (w 0xb143854285850a 0x9b6136870a858b 0x1c2a137c26f0e15 0x4fc38547938f26) (w 0xa2e145870a827f 0x1c2a128c2510e15 0xb0c385425384a6 0x51e0a3870a8587)))) (q (q (q (w 0xa5a0a5c14b0e15 0x974149429784ba 0xa4612e82908527 0x1c2a0a6c25d0299) (w 0x209c38547d38fa6 0x20d641a870a904f 0x1c2a05ec25d0179 0x20ec38548b39166)) (q (w 0x234e469870a9077 0x1c2a45ec8bd0e15 0xf1c38548c19182 0x25b64b6870a878f) (w 0x1c2a49bc9370e15 0x21cc38549b5936a 0x242e485870a90e7 0x1c2a4c2c9850e15))) (q (q (w 0x23ac38548cb9196 0x284e509870a91d7 0x1c2a513c25d144d 0x29bc3854a7794ee) (w 0x2446488870a94df 0x1c2a5c0cb810e15 0x1cdc3854ba997d6 0x229e453870a8e6f)) (q (w 0x1c2a4c7c98f0e15 0x15443854b07960e 0x2ede5f2870a8aa3 0x1c2a3dfc7bf0e15) (w 0x300c38547c78f8e 0x2cde59b870a9777 0x1c2a4dbc9b70e15 0x2b1c3854be5996a)))))) (q (q (q (q (q (w 0x9612e8024958f 0x1c2a153c2a70e15 0x99438543ff87fe 0xd7e1af870a84cb) (w 0x1c2a002c0050e15 0x50438547238e46 0x1f6e3ed870a8283 0x23924b1c9630e15)) (q (w 0x2a94385425d84ba 0x226e44d870a91cb 0x1c2a147c28f0e15 0x288c38549bd937a) (w 0x2236446870a9447 0x192385c8650e15 0x116468e40658ade 0xe3c275445981fa))) (q (q (w 0x2d42432c5390b1e 0x2522552c52f16f6 0x1edc5a7857916f6 0x174412985b29293) (w 0x1eb40f6863c8b67 0x2fae5a1863c97d3 0x2e44ff4bf38a5e 0xa2c5c0827f0f26)) (q (w 0x24524ffc5b904a2 0xb0c1364915886e 0x2c045474c0184a6 0x28aa580c491097a) (w 0xe0c02083ff0b5a 0x139a1bcccfd06f2 0x16dc33448c19182 0x1cae158872a8cd3)))) (q (q (q (w 0x109c2d4855f0bf5 0x2692601c3430b76 0x2bb400785fb09fe 0x16ec21383fd0b52) (w 0x11bc21d44ff8686 0x10d43cc49a5891a 0x14bc4a44c0d87ea 0xfd421b840e9837)) (q (w 0x30cc2114c2588ea 0x31745854c2d94f2 0x17a46164b0b82b6 0x2ab45784c2d81ba) (w 0x1bd60e186f495e3 0x16dc2e784950be1 0x30ce2308b708be3 0xa61cc0c90fd1))) (q (q (w 0x159c4404c3f800a 0x311e200800e9887 0xbca628cc9f01e9 0xf7c5b442f3836e) (w 0x2e360928b8c96d3 0x14fe18389a70a7d 0xc5c29c851d09c5 0x315629b89cc934f)) (q (w 0x64222ac91d08a9 0x32142754c6b80ae 0x27045a14c818a42 0x147463b8382990f) (w 0x32265aa89528707 0x2812646c24304d5 0xbbc0c54c998246 0x2e461018b9085df))))) (q (q (q (q (w 0x14da651c25310f1 0x6bc1058b7f025a 0x32d62e7838c9963 0x28aa473c20311cd) (w 0x97618d807504ba 0xd561c3856306a9 0x269c0378a3d0719 0x16b41fb8a27001e)) (q (w 0xc6c20688551496 0xf1468b43878a3a 0xfe41c68a27001e 0x295a2b1c51d0636) (w 0x28aa42ac38d078a 0xe1c23c84710ac6 0x289c12e8382944f 0x147418d838708e2))) (q (q (w 0x21545dd800e84bb 0x1f3c51589cb0b5a 0xc6c12e8cfd0a3a 0x302454c873e84bb) (w 0xe341fb869a8707 0x1a6e24584a8870f 0x2be242ac46115f1 0x28a2513c38d08e2)) (q (w 0xe1a245c2b70916 0x1c5a1c3c3c507a2 0x2eaa1e2c25d0872 0x28ae00783d180de) (w 0x1ac456a8291034d 0x156c1e8837d074e 0x8e42ff8530834f 0xbd617a827e8523)))) (q (q (q (w 0x3282298c47b0d61 0x51c2754a3d8096 0x5e443f4a4b8a76 0x1f9a0bcc1bb001e) (w 0x2b6c40987b909e6 0x120440182d908ca 0x295e296856f01ba 0x56c44881c11971)) (q (w 0xf12448c56f0fce 0xb644484a5794ae 0x29ca448c2d70f6e 0x318a19bc189066e) (w 0x131c34d85a31436 0x10d429c83c50ef2 0x127434f833704ba 0x2d3c448849b1252))) (q (q (w 0x295c393880308ca 0xf1412e843506ae 0x26bc3e943378a5a 0x11842328b4f055a) (w 0xcdc29683c51006 0x204c3d88c30866f 0x126e24080dd15b6 0xb644e1469b8192)) (q (w 0x914064849b0ef2 0x1964105859d016e 0x60c64082450b86 0x2f4c1e2825d086a) (w 0x13ac09184e30982 0x2de28e831b066e 0x126c61b815b15e5 0x1ec62408adb1026))))))) (q (q (q (q (q (q (w 0x1ec4393879f0ef1 0xd5c12280c90186 0x2f4c1e2825d086a 0x1ec605b831b066e) (w 0x56c0c68bf509f1 0x1f4e393877909f3 0x1fc2448c0dd1615 0x1f4c24082d310aa)) (q (w 0x130409180b70f62 0xcdc2718bd309d6 0x97421a851d0636 0x1c6a05bc3c5070e) (w 0xe1c28e831b09f2 0x13c41b343378e12 0x3745078279122e 0x165c55085970b32))) (q (q (w 0xf141ab83370b32 0x283c24e8c16866f 0x2b6c13c859b177a 0x56c38d436781ba) (w 0x13ac29683670e12 0x147418d83370246 0xd9a19bc3c5070e 0x1c7c2968b1b02a2)) (q (w 0x147418d833717a6 0xcde05b83c5070e 0x1c521b3c5a10c35 0xcde12e8435066e) (w 0x13e60918a591909 0x186e12e84350e29 0xf7402880dd18a1 0x17cc4ee85ff06fa)))) (q (q (q (w 0x186c12e843506ce 0xf4426385a70b42 0xc6c28e8387066e 0xc6c5368a270ab6) (w 0x1c3c29889ee87a3 0x131c2d0871b09f2 0x13e452d43dd990a 0x3214122812304c6)) (q (w 0x178c1ee83d089f3 0xf4630d83370636 0xf461e880b70e3d 0x13e21eec3f70ac5) (w 0x2dc4228ab508c2 0x14743f08c8507ba 0xf444d383370e66 0x13aa05bc61b01ba))) (q (q (w 0x2ab438a4337996e 0x200c29685890a8a 0x10d428e871f0472 0xf461e2838704ba) (w 0x17fc1488a5d1525 0x8e4230851d07a2 0x88c3eb837c8523 0x18242c785850336)) (q (w 0xf4624587388337 0x64e0c9819904fd 0x64c2c4855b00f5 0x48c0cd83d108e2) (w 0x2f4c27585a10b5e 0xe1c21c851d09c6 0xa4418d8409016e 0x17042ee407b84ba))))) (q (q (q (q (w 0x2a4a0ccc4610327 0x66426e88591456 0x2dc204812307a2 0x1ec29685390286) (w 0x147412e83870522 0x200c38f41998636 0x2dc1e881990b72 0xa4412e840908c2)) (q (w 0x666091807b0a5a 0x2b5423d8c9f0949 0xe340d3855b00ee 0x66e2d3846108e2) (w 0x66c56e82e30949 0x1ce20cdc461086a 0x309c3f0819b0f82 0x14b429c8199177e))) (q (q (w 0xc6c2f1829100f6 0xf141c3825d0a3a 0x1c3a03dc461016e 0xe342ad85f30bfe) (w 0x1f0438f85a708e2 0x13ac29684611006 0xc6c5df8a6d0fc2 0xbd430441998a3a)) (q (w 0x16142d085af1412 0x200a0cdc4e30b12 0xcfc1d4819b0a5a 0x534010837d0012) (w 0x1ec1c3851d0636 0x10e40cc871f08c2 0xa020cdca9504ba 0x17ec14b85ab10ee)))) (q (q (q (w 0xe341d483a718da 0xd540cd85b908e2 0x534004802106fa 0xe1c21a851d0636) (w 0x53603d819904ba 0x66e2ff829713f9 0xbdc01e8cfb001d 0x18241be89fd050e)) (q (w 0x16842d7819b0fae 0x75441084e30b1e 0x14ec0a481cd15fe 0xc6c0a681b50182) (w 0x9741c384390a3a 0x1c3403d8199004a 0x120468c4025816e 0xf1421a873f0e92))) (q (q (w 0x9412e8461016e 0x151456e87b680f7 0x1184401852d0b0a 0x1ec21786090e3e) (w 0xf141c38439086a 0x1ee28e802504ba 0x10242308193158d 0x14b403d802504ba)) (q (w 0x13744d4896c8183 0x9453b842f0182 0xd9a060c52d08c2 0x44c2ad84a508f6) (w 0x1c3c23c8471071a 0x147406084e308c2 0xf14012842f0636 0x9605b870d00f6)))))) (q (q (q (q (q (w 0x199a03dc0b70e19 0xaec1c28b53178a 0x2dfc4018b4f08ca 0x1c7c3fc87790e4e) (w 0xcb44ee83a915aa 0x286c004802106fa 0x318c1ee81430a5a 0x269c2d185a907ce)) (q (w 0x2be455a87e109c6 0x97421a851d0636 0x1ec01283c5070e 0x1b404580948013) (w 0x318c007834106fa 0x27d44d38bbb07f2 0xe1c21c8af9156a 0xc6c28e8a4b004a))) (q (q (w 0x97403d8009085e 0x964c383c68013 0x1ee203dcc0b18d1 0x151c3dc408b8902) (w 0xf6468340958902 0x3062fe8a24816f 0x1a3c20f80dd05b5 0x5263f3865307de)) (q (w 0x516165814504d9 0x83a0a6c14704d9 0x70c4c141938e56 0x44c16a82f108ca) (w 0x170c15b87a9139a 0x66e23f8b928333 0x15e20d3c4791365 0xad410882630392)))) (q (q (q (w 0x18f45ef829c8387 0x7565a78533039b 0x13fa107c5110dc5 0xaac2488437151e) (w 0x9761a4838c8423 0x16fc1fe80e50861 0xa5e33886488523 0x2a2a14ec5951535)) (q (w 0x11a415b87c1148a 0xa841f48bf285b7 0xbd629785c3102a 0x278a17bc1cb09b5) (w 0x135400080130676 0xe1433a86510d3a 0xcee2cb8a0507d6 0xec21a0c00b1951))) (q (q (w 0x18642b643558a8a 0x44c408437d8192 0x22c21c3c7570f06 0x20545c543a784a2) (w 0x170c46d84830d4a 0x205441488b8878f 0x1eac21443d18b86 0xfae42385e087bb)) (q (w 0x1c221fcc43716e1 0x10144c84409960e 0x35406c860c8917 0xb6432c8c5689ab) (w 0x1376234873c89b7 0x13e62838bb50a15 0xebe3a88491075d 0x1caa27fc3431915))))) (q (q (q (q (w 0x1a941c2885105aa 0xdea28ec1150336 0x6ac384453198ee 0x158e163826e8357) (w 0x1c222c2c5af04d1 0x2c9438d45a1990a 0x182612a826a8bc7 0x129230dc9110e31)) (q (w 0x16ac134467190c2 0x118446f84128d1f 0x18042a888a68dc7 0x1c9e29d858a8aa3) (w 0x1632399c7dd0e11 0x155439a86b50742 0xe8628885ff174a 0x125c65585a71a25))) (q (q (w 0xcb40a888488f57 0x141606e85050a0e 0x14123d8c32d1509 0x1ee62da855506ce) (w 0x20d23e9c23303bd 0xa2c128827f02d2 0x1f761ea892c8faf 0x1b4c083845d0bf5)) (q (w 0xf545dc8569071a 0x23bc05382350796 0x41e022803f0106 0x3041ef87fb0719) (w 0x272c2588d1c8fc3 0x2b436983cb071a 0x117456a434f869e 0x40c15186d303e6)))) (q (q (q (w 0x3405083d50e16 0x32d456a40a188ea 0x10ec11f81f30762 0x29c04180850da6) (w 0x16e423a834f0142 0x20c67d82888143 0x2b820f9c1b70596 0x14446842898872)) (q (w 0x854437818f0e22 0xd3e2fb85fd0e3a 0x123424987dd0719 0x28240fa81f7069e) (w 0x29c4384815102fe 0x5fe1288c9d021a 0x12c43f0823f0159 0x1244576845b0bea))) (q (q (w 0x41c017880f0e2a 0x5d405088350e26 0xa1c51e803f008a 0xb9c1288c9d02fe) (w 0x16e45c085b9021a 0x308a022c1130e2e 0x12dc1d884251a0e 0x124c1e580930aca)) (q (w 0x414527838d106a 0x3c05c80bb0f76 0x308a05dc71510ee 0x10c025803d0142) (w 0x308a050c7150176 0x5a41d340bb88ea 0x2ec050828b136a 0x28617382510e2a)))))))) (q (q (q (q (q (q (q (w 0x17ec25881f91655 0xb0c22c85cf14aa 0xfe408182a3106a 0x2ee040849104b6) (w 0x8431a84e90e31 0x310405383670e22 0x1244049856514d6 0x7a049c0c10e3a)) (q (w 0x17ec4ff81f9047e 0x24c41a880f0202 0x2ee457b80c10a82 0x21c05d846108de) (w 0x1c4c007808103e6 0x334424880e501ce 0x1c5c2dc8c9d0142 0xb9c0868113008a))) (q (q (w 0x11662d87ac803f 0xe7429540938542 0x2b541f1850f0da6 0x7cc3d681670a8a) (w 0x1c5438e802f0e26 0x16e40868c9d0e32 0x124384801f000a 0x22ea050c0eb0096)) (q (w 0x17f407580490096 0x2cdc00f80a10aaa 0x17e413740a1803e 0x944454883519f6) (w 0xe32053cb37000a 0x14ac1b6833f1486 0x173c0b385070bfa 0x2ee2fd83670bee)))) (q (q (q (w 0x124c1c687bb193d 0x20d42b080bb091a 0x29c13d89850596 0x94405080b9166e) (w 0x142dc810d05ce 0x12bc60340a1803e 0x20d42fe890b1166 0x1412888a90606)) (q (w 0x17ea053c081166e 0x2ee4229855f0ba2 0x2e6040825b0202 0x17ec2e7825d02cd) (w 0x9ec05c88350ac2 0x327404381f3014e 0x124407280e7001e 0x16e408682e70142))) (q (q (w 0x44c38b40a1803e 0x1c42050c0a1014f 0xbc5ee87150422 0x2e623084750e26) (w 0x6ec12d80f9001d 0x2e4082810b0106 0x5ec0bb88350a5e 0x29c438e80050e32)) (q (w 0x4340508c9d04a2 0x149c1c640b9803e 0x1e8c572823515c6 0x155424886270c4a) (w 0x20d205dc5fd0b02 0x11d44f289b7030e 0x2ec38a802f0e26 0x94464e80b90bfa))))) (q (q (q (q (w 0x2844c780050b72 0x286053810d003e 0x1c7205cc0e70509 0x1c640fa822905ea) (w 0x48c17787a88177 0x96c137870908c2 0x20405d88350f26 0x3940a8800f11a6)) (q (w 0x1c5405c828504fe 0x32740868251005e 0x1c7205cc0a10e3e 0x1c6c47583c716d2) (w 0x1f5c02481f503de 0x3274086827f1152 0x9a44da84750e3e 0x1c54050828504a2))) (q (q (w 0x2e605c871319a2 0x1ea41978cc11621 0x1efc21c82ad0e22 0xbc3898475081e) (w 0x16f42df871b0e2a 0x28438f80b90b46 0x184a05cc0a70932 0x2bd433089711596)) (q (w 0x133c16a82ed059e 0x73205dc5c316d6 0x133c16a82eb059e 0x261c53440f98b86) (w 0x1440a884370daa 0x2d140c8818b0e22 0xb3c5a789d90392 0x1c6416a82eb05da)))) (q (q (q (w 0x944017871501f2 0x28438f828b0e12 0x3e6053871d0172 0xf140e48b450e21) (w 0x40e38e871913b2 0x2ec26786670ca5 0xbb41678b4f0206 0x1c4c2e182d505d6)) (q (w 0x3e43898cd10e2a 0x29c089828b0e12 0x2ee05c80a10e3e 0x141368b2d0e31) (w 0xf445a2871b0246 0x33444f287150e22 0x1c7c64e80a704a2 0x181c1458709042a))) (q (q (w 0x28405c80bb0ade 0xb3c0ea40b985ce 0x2e438982d505d6 0x286050871f0176) (w 0x1c4205ccc250e25 0x2d9426640bb8012 0x40e3538b9281f3 0x1c22083c19b1305)) (q (w 0x16dc4f441678a46 0x5ee2fe824e82eb 0x206a0bfc439112d 0x125c601418787ae) (w 0x75621b8b008337 0x1c820f7c2510e45 0x156402341f787fa 0x8462fe8626808f)))))) (q (q (q (q (q (w 0x13e2114c5b90be5 0x16d428142358b6a 0x93e2618998847f 0x1a3a12dc6cd0f4d) (w 0x9762d5883b054a 0x1c22115c22b0e11 0x8bc384422d845a 0x4ee09d8708845f)) (q (w 0x1c2209cc1390e11 0x8dc38442218442 0x8e611c8708846f 0x1c2213dc51f0e11) (w 0x148438442878a2a 0xb0e28c8708854b 0x1c22177c51b0e11 0x19e4384428d851a))) (q (q (w 0x8ee11d870885eb 0x1c22111c2230e11 0x1dc3844195832a 0x1c6038870880ef) (w 0x1c22035c06b0e11 0x4fc384406f80de 0xa2e1458708827f 0x1c220cfc19f0e11)) (q (w 0x5ac384416982d2 0x5b60b6870882d7 0x1c220b9c1730e11 0x4f4384417182e2) (w 0x50e0a18708827b 0x1c2203ac0750e11 0x5bc384419d833a 0x68e0d1870882df)))) (q (q (q (w 0x1c220d0c1a10e11 0x69438441a98352 0x5f60c1817c834b 0xa520a7c183029d) (w 0x60c29542958306 0x1e60c18078867f 0x2bc20c1c1830525 0x48c1364293805e)) (q (w 0xaec5c68b4e869f 0xe762d084e686db 0x142a1d3c2390351 0x23d413f43b182e2) (w 0x1fbc51443c58b72 0xf2e48e854e878f 0x13a429687ef0bc9 0xe721e3c3c70246))) (q (q (w 0x16f41d843d584f6 0x82c01a8b628763 0x4b442b884f163a 0xa3413e43f980ce) (w 0x3b4503445982e2 0x63449c897488bb 0xd4c648448d8322 0xd4e61285b70922)) (q (w 0x12c611c828d0601 0x98c4be859b1759 0xdf6605837c89f3 0x30c30c8cb10911) (w 0x1ec60580c90dc2 0x48635381208913 0x140e4c5880310c1 0x1292287c24f1a55))))) (q (q (q (q (w 0x2e9c37545158242 0xcbc45583cf07de 0xb5c0a443cf9582 0x120416988ad155a) (w 0x2d14106854e8a33 0xcbc5438165024e 0x29e421186ef0b26 0x1aa432b841f01c2)) (q (w 0x37462286750dca 0xcbc0648afa82cb 0x4f40d2451b8072 0x840ce809e8a3f) (w 0x67614683a6813f 0x29f21d3c075130d 0x2eb45574521851a 0x5162d581448a47))) (q (q (w 0x6ea293c2f505f5 0x1f02295c22f0446 0xc7c397456588d2 0xa34458431f8286) (w 0xc8427545a382e2 0xec05545f38a72 0x1cb42fa403b815e 0x10642bf40af8bee)) (q (w 0x19c064861f1406 0x21122fcc6a90d2a 0x165c06e8a0f09e2 0x187e300871e89e3) (w 0x2a42274caf909d1 0x2ffc25685990566 0x22e41978ac310be 0x1c4456085c30a8e)))) (q (q (q (w 0x2a9438c44ad8e3a 0x30bc34482870e3a 0x9f453e80d30b5e 0xcbc27d46258b7a) (w 0x1c5430184ad0e22 0x167230fc71b0c3e 0x307c58886af07de 0xacc12387a912aa)) (q (w 0x170c42f84b30d0e 0x3242fc81348c4f 0x12b457a82470416 0x2b745a885c310be) (w 0x19442f3802f082e 0x120c388856f070a 0x187c0b88624895b 0xa3408f82370602))) (q (q (w 0x7a41dc886f0de6 0xb640f28b550e1a 0x58c38784ad03c2 0x120c56e87170d4a) (w 0x15bc2f3802f082e 0x32450144ad8e22 0x217c64a86608bf3 0x189c2b88b588c3f)) (q (w 0x36c30f82cf16fe 0x2b2c2fc8c4502ca 0x12b462c87b70966 0x59601787110b86) (w 0x1ea2256c171113d 0x6409a45719622 0x192c32e820b0c3f 0x96e297825a8c4b))))))) (q (q (q (q (q (q (w 0x189e0b780e704f9 0x159c1d188d91925 0x16ec4408513098e 0x2a5450b43a38686) (w 0x272423887d88acf 0x1e9a31acc0d0ace 0xc8420a464b856e 0x15144b7465388f2)) (q (w 0xf8a344cbcd0cf3 0x212a1a3c34702e6 0x50e14384c70286 0xf8e177834313cd) (w 0x8840dd82570a41 0xbbc0b881a90456 0x1b3609f826e8a43 0x6ea36ac5a114dd))) (q (q (w 0x7ac40046ef8442 0x1eca0f5c203192e 0x1c262978cdd16fe 0x2c9c105883d0709) (w 0x1c8634a83128e17 0x1c8e0b8828719f1 0x18f2396cac100bd 0x31ea397c4c3172a)) (q (w 0xa3c13f47938902 0xa3e5338251054e 0x7be419816903dd 0xa9e526836b08b5) (w 0xd44334843f0851 0x189e146862686d7 0x1bc0b3816f0339 0x6ec09c81aa8f77)))) (q (q (q (w 0xf1201fc16b007e 0x21fa1e2c55d02d2 0x104a2aec2c302da 0x168427547d7872e) (w 0x1ca453144eb84f6 0x32fa394c5b70922 0x11bc1c6897b0ab6 0x1f662488a1508ee)) (q (w 0x1f76197830b079d 0x14e661d853909d5 0x1554685880d0bdd 0x20cc11582fa8bdf) (w 0x17dc2e885610376 0x17ea3f0c2f50bea 0x1ca41d484df04ba 0x16dc1fa84331922))) (q (q (w 0x28dc4e844df8922 0x17541c647ef881e 0xa3411245d592c2 0x2b923f8c5b5044b) (w 0x32d42fa47f9823a 0x1fee2db84910182 0x156c2c6872714bd 0x1e8c57147278792)) (q (w 0xfe01f81a28f47 0x8e40fd85871441 0x7ee2aa85810586 0x20361e9853d0b15) (w 0x11cc1e987d70b15 0x16a42e8838d1262 0x15542c08bc312c2 0x1f5e146829a8b17))))) (q (q (q (q (w 0x206e11c81ef0a4d 0x4f609e853b13f5 0x12f425c846d151d 0x5fe0bf86d30872) (w 0x7f405683930149 0x2962a28a9d0af6 0x7660e981d90355 0x1f6a1c9c139104d)) (q (w 0x39e145816f01ce 0x48418182ad0725 0x94423484a508f6 0xe120b7c0a10516) (w 0x5bc38943039832 0x1b543bf43938e1e 0x1e043af87831706 0x2fc14583930ed6))) (q (q (w 0x2e5a1c9c60b0e1a 0x1684292446d8382 0x12a225ec1a10352 0xed401789eb1302) (w 0x149638e80a70bce 0xc46065831116c9 0x2182292c5250e21 0x27ac221860b18ce)) (q (w 0x1dbc3b889070226 0xe4c2f385250eb6 0x273c21343938e1e 0x17d42fb85a91482) (w 0xe4c38b45258b6e 0xadc23485148727 0x4d432686dc8a2b 0x9bc1828a8c8da7)))) (q (q (q (w 0x1dbe13d85a11182 0x13ae296830509d5 0x1d0a28ac0a70a29 0x2d9c5b28b4309d6) (w 0x11a4252802f10c2 0xa2c204861a89d7 0x48415685e709d6 0x44c3888469094a)) (q (w 0x1b5c4ca867089d7 0x11a4506802f0ade 0x32c28789c08c37 0x21845b28b43018a) (w 0x129430d87630ce3 0x11a4017856f141a 0x14542f384eb014e 0x111422343938726))) (q (q (w 0x40c166863c888f 0xbc437a8be689d7 0x14561c286a50e56 0x2ff21c9c3930e25) (w 0x18c23d80d311e2 0x26ea30dc9db1476 0x23f408186d783ca 0x1bd608982b71022)) (q (w 0x1dba1c9c3930e1d 0x2d843f5476f8516 0x23f41668be7127e 0xe4c38b477194b2) (w 0xb7634582dc8727 0x3332345c28b0da9 0x173c1fd8351186a 0xe262db838b0712)))))) (q (q (q (q (q (w 0x1c3414586d50e31 0x1bca36ac71d13c2 0x13cc13c47db8236 0x14cc2ca84570af2) (w 0xb4416681cd102a 0x1c6c18182f101da 0xb345d985b70922 0x1e1a0e6c71d0daa)) (q (w 0x1d141458409111a 0xd642ed84068607 0x13ec2bd85790b2e 0xba431d8549172a) (w 0x1c621acc2b10572 0xc0c5c1870d0812 0x130c64c4303855a 0xa2c204878904de))) (q (q (w 0xab4181878d0e8e 0x102666b8be68607 0x115e15c82eb1086 0x71c1c981cd0606) (w 0x1c4c388870f1936 0xc0e3698c54839b 0x77a2edcae50ff5 0x173c1c6853d0112)) (q (w 0x30447d85f50272 0x77e2db84910bfa 0x21941c683c914c1 0x1b4e2fe827b0b42) (w 0x77e11782cb03bd 0x16dc24885fd11f5 0x3340e681df0dab 0x156c40541cd8726)))) (q (q (q (w 0x326a0efc38d08c2 0x1c020e6c713039a 0x1b3401243938232 0x7be14685b703de) (w 0x16941848be104d1 0x243c1b1832d0666 0x202423d80c501e6 0x1c7423483b5133a)) (q (w 0x334388871705ea 0xc260e6871b087e 0x21ca380c3c50581 0x71c17a861b1286) (w 0x734184843f0bfe 0x21ca184c7170e22 0x186e17a8601023a 0x1c4c0e68309038e))) (q (q (w 0xd8a0e6c7131936 0xc2619783b516fa 0x82a3ecc5fd0fb1 0x32431d85c70606) (w 0x44c47e8ab903ca 0x9540074303856e 0x1684016831f04da 0x143c3a18ad7054a)) (q (w 0xab403b80c50196 0x2444f681210dee 0xd5c3a084dd0226 0x5bc38b41218ade) (w 0x2fc0e6860b0242 0x182c0b741218ade 0x2fc09087810e8a 0x283433841218ade))))) (q (q (q (q (w 0x1d0426e81130122 0x34a20b7c02f06ae 0x33bc12780cb018a 0x284234876f0e32) (w 0x179c38e816f0e2e 0x1c6c09080bf039a 0x264412041218e1e 0xd5c053816f88d2)) (q (w 0x745238b408483 0x32ba18fc4c312a2 0x4cc089864d05a2 0x17943fe801d0572) (w 0x11a412089650a5e 0x48405f81cd0e2e 0x2d9400d8c868243 0x44c0488a0d10c2))) (q (q (w 0x11a401783570bce 0x314287871a8483 0x11a412081130196 0x1c3c0e681210e2e) (w 0xe0423789a28243 0xf6c03b8b710236 0x15a41b34077886e 0x12441528bbb0786)) (q (w 0x16dc145827f02d2 0x16bc136424184a2 0x15245f5438189ca 0x8641c0852d0af2) (w 0x1bdc15682b90562 0x15bc345807715d6 0x3a10cc5a1054a 0x12440738b0f0482)))) (q (q (q (w 0x8643a24241886e 0x8662b784910482 0x9bc56a88d51069 0x1792120c25112c6) (w 0xf6e57583c39866 0x65c27a81e309ed 0x2d0c15083db0572 0x1d143a188070986)) (q (w 0x4fc12041978ade 0x39c1458b0f001e 0x12442db8219032e 0x14b41c04197886e) (w 0xab41588beb03c7 0xb4437987df0ba6 0x1de2d082a500ee 0x1c64379852f0785))) (q (q (w 0x86621b84910fbe 0x1c64297831f0cc5 0x1dc10c82b10e36 0x4840e68491032e) (w 0x1c7203bc70f017e 0x4840e680770fb2 0xddc0ec854080ef 0xa941ce84e5062e)) (q (w 0x1dc64d41218b42 0x20e4182833680ef 0x1de03b8712832f 0x2b1210cc23712bd) (w 0x16c418b87c90f32 0x99c1ce8bbb0242 0xbd416388bd0f8e 0x78a120c5a1054a))))))))) (q (q (q (q (q (q (q (q (w 0x9040e641e3855a 0x1c0a0e6c077038e 0x11a44f68a230432 0x71c38e82f5058e) (w 0x186c0e6871700ee 0x1c4c64d8077038e 0x17fc11c8526839b 0x1dc0e680bf058e)) (q (w 0x142c1a681f880ef 0x3a0e6c86d0a0e 0x230c42e83fd06fe 0x10dc155834309fe) (w 0x17bc6558bf88483 0x17f42488a1f0b4e 0x169c11443178b02 0xec2114c1710a0e))) (q (q (w 0x8d218fc5a30b5e 0x5c413e831f0096 0x9f62d185af051a 0x17fc2f887ab0719) (w 0x16ac442431f8aaa 0xbbc12043378b46 0xe5c529826e86ef 0xa1c2d084e509ce)) (q (w 0x5c453e437f898e 0xec6128828b0703 0xf0e06680770e1a 0x139c29683050f2d) (w 0xf6e26385a109ca 0x15740dd825304d5 0x137626389bd0b42 0xcee183833b1031)))) (q (q (q (w 0x13d60378075001d 0x140a1edc28707b5 0x44c48380910c2a 0x1e22048c469082e) (w 0x105c04887650676 0xa5c099409188d2 0x1a544708310852f 0x283465786670c7a)) (q (w 0x11a44c8811305a2 0xf6c04883570e3a 0x11a4066807709da 0xaf4326867c8123) (w 0x171c59d8b39057b 0x14bc42684d10bca 0xf6c3a989650ffa 0x1dc23480910eae))) (q (q (w 0x24638b83c3019a 0x8bc111880f0fe9 0x21845a1852d0b12 0x233c25283b308f6) (w 0xb0c2aa85e70226 0x244387841708d2 0x24664d871700ee 0x131c00285050e81)) (q (w 0xbd42d085628447 0xc4617a837e845f 0x1c644888a230ec9 0x24417a84690622) (w 0x2b1219dc077019a 0x139c0908a1d072e 0xbbc26385a109ca 0x288c38c41218686))))) (q (q (q (q (w 0xbd419d871d0242 0x48603b80cd0122 0x15541618587063d 0x1c5a18fc2390bfe) (w 0x1dc048831f0242 0xd0411f40919936 0x74c2e783fb034a 0x150419380230646)) (q (w 0x13942738cab072e 0x131c00282870b42 0x33404883770922 0x6414b412180ee) (w 0x18b415c853f052f 0x1cec40387431686 0xddc1d887391046 0x1dc04880cd0242))) (q (q (w 0x9e4069823e8243 0x90c2d585b102a2 0xc9c011826d034a 0xe5c2a081d303b6) (w 0xa1c2d084e509ce 0x27820edc077098e 0x8fe38e871908ae 0x2d9c45082f7052d)) (q (w 0xebc3a9880513c2 0x1c441bb8499047e 0xddc09081db06ee 0x24406680770922) (w 0x1372090c02f0e2a 0x16d458d86d3032a 0x17bc5e141958b02 0x6542a1838d07a6)))) (q (q (q (w 0x48416185810bfa 0x48604880cd00ee 0x180464d84910fc1 0x16d406680910242) (w 0x187a03bc71300ee 0x199c150820b0a5e 0x223c47e82050ca2 0x24615b81131572)) (q (w 0x184a02ac33100a9 0x294a090c657162a 0x2aac2fa4195872e 0x24945ec80d3065a) (w 0xccc41541db8b6e 0x116c1b780ac847f 0x1c42121ca4d054e 0x1a2214bc47b133a))) (q (q (w 0x10ac21485a9065a 0x80c0c542a78b6e 0x3a191cbe312ba 0xe3461a845b069a) (w 0x2572193c38d0b9e 0x171c647433b88da 0x19821bbc2b306df 0x2c321bfc61313ee)) (q (w 0x16cc0dd43af8cf2 0xf6e0798b248787 0x18ec0f4834f0315 0x1704426816f069f) (w 0x11ec1da85f50b56 0x248c25284a9055a 0x8542db85e7157a 0x182c05384691322)))))) (q (q (q (q (q (w 0x5be03b81c705ce 0x2d0c0ae805715a5 0x132c062886115ae 0x105c2f380030196) (w 0x11a425284a9076a 0x15cc4ad415d8e36 0x3b4101820d161a 0x234c01243fb87b6)) (q (w 0x1c34128842b94ce 0x105c0e380770006 0xfea22bc16f0e1e 0x57422b871b08d2) (w 0x5760b781c700ee 0x31456b81890e19 0x12a426583b50196 0x105c0e38c3f0006))) (q (q (w 0x5be0ae846900ee 0xb468183ed1081 0x5442b081e702fa 0x9c439288810a26) (w 0x3a4016846287f7 0xcb4213842907fa 0x105c1ab882d087e 0x90c1c8838c805b)) (q (w 0x5f40fe806d0092 0x157c2b081cd0af6 0x1c9444085130a8a 0x1bcc01687110686) (w 0x131c27680770b6e 0x57422b8271021a 0x105c001816f0222 0x2ef2016c1c700ee)))) (q (q (q (w 0x56413c818f0aea 0x3cc06580c515ae 0x132c01683b501da 0x71c0b784570006) (w 0xb62348077082e 0xc14b83fb0de5 0x128c1d983bb08ae 0x11a40ae802d08f6)) (q (w 0xb603b8417038e 0x1c5a036c8e304d9 0x8541ed402d805a 0x5be2d587f482bb) (w 0x62449182b90811 0x1e603c8096839b 0x94c1bd883104d9 0x11bc257845312f6))) (q (q (w 0x25ba04bc10b0202 0x2ee4229855f0ba2 0x204248810b0202 0xaac0cd838c8203) (w 0xcb42d48c8a8487 0x34c248879b075e 0x53214bc491054e 0x29341ee414d8596)) (q (w 0xd243d142a78922 0x90a1c8c4910abe 0x248a121c4371486 0x28438d871106b2) (w 0x1dc0e385e70e1a 0x1c342a8870e86b3 0xd6601681c706b2 0x18404b80810de5))))) (q (q (q (q (w 0x248c07a82ad00a2 0xd140508b0f130e 0x1804069870f0e1a 0x10dc0ea8a43054e) (w 0x124403b81c706b2 0x2d9c5f44097805a 0xa6438887190572 0x22344f08a670e1e)) (q (w 0x1c3400287110e32 0xa9e0e3809700ee 0xab41a2c0a11245 0x84135826d052a) (w 0xe541bd803d001e 0x2a3c1c6870f096e 0x18042d288c307fa 0xd0c27f82ab0336))) (q (q (w 0x25c153843703aa 0xb424881c700ee 0x85403385e28043 0x1d8a04bc0770042) (w 0x840e6809702ba 0x21ba04bc70f00ee 0x1c6c388815b12ae 0x71c04b82c70c02)) (q (w 0x25e01680770042 0x25c21b82970e35 0x25e03b802d0042 0xe445dc8ad9064d) (w 0x48c137415d8922 0x25ba0eac215168a 0x75441a856112c6 0x12440e38b450246)))) (q (q (q (w 0x1dc10a8097005a 0x8413882950e22 0x94c3f1402180ee 0x86010870e83ab) (w 0x572005c00b0201 0x2ec2005c00b03e6 0x21bc4cf857b067e 0x40610b83b900ca)) (q (w 0x1804080800b0de5 0x18040578711058e 0x1dc24885b70042 0x90c0e3802d012e) (w 0x2e04b802d0922 0x248401a841701c5 0x2cc01a86110c6e 0x28c04d888701ea))) (q (q (w 0x2c08680cb0236 0xb408e8077005a 0x2db431d40218016 0x248c15882b90fb6) (w 0x26c532810d0bce 0x1dc016800b0236 0x4340e68754806b 0x8421b82970016)) (q (w 0x25e01a8077005a 0x239441d8319029d 0xe3406980f500a2 0x66c21485a50a26) (w 0xd0c12084ff0556 0xd41388295012e 0x4342488077038e 0xb401084370016))))))) (q (q (q (q (q (q (w 0x1c74016800b023a 0x278c01b80f88017 0x86033830701ea 0xbb4016c18919ad) (w 0xd60ad886f160a 0xd7a04bc437052d 0x2c64d409b858e 0x192404e400b8e26)) (q (w 0x28e0f384d501de 0x2be0f5852f06e1 0x223a071c2af18b5 0x2a8c4d0407b80f6) (w 0x183207cc3b515d2 0x1a4c30b84c516f2 0x634101812b0626 0x19c07c885710de))) (q (q (w 0xcc419783b5053e 0x3e61da882d16de 0x7b40f487ad0d65 0xae4328872b13e6) (w 0x8540898ab9111e 0x93402e8bf682bb 0x245c0ad8b2518a6 0x92c3d9405d81ba)) (q (w 0x1b2420f419b84f2 0x71e40a85930b8a 0xce417580671241 0x2dd406f8abf1212) (w 0xb3410a815b02b2 0x71c5f386c70d42 0x2e1c30c40df81ba 0x2f9c06f824d031e)))) (q (q (q (w 0x8544f980dd038e 0x10b415c834481bf 0x7a402d860c838f 0x14dc4e0863b0db6) (w 0xb6c2458565024a 0x31c41b84071452 0x179c15b8469019e 0x1c5c03b800b0ade)) (q (w 0x4c1ae8a3280b7 0x62c0c7892b1686 0x129431d81e910c2 0x1c3405084a9141a) (w 0x2c2b785e71322 0x16c20b846900ee 0x29ea02dc7171936 0x2c2ff8227107e))) (q (q (w 0x16c066870d0e1e 0x276202dc71708d2 0x91416d85651822 0x33e2348bc8818f) (w 0xb340e6c66711f1 0x2ae426582b905a2 0xb4406384170006 0x2c2b7805b059a)) (q (w 0x2f3a063cc9b00ee 0x1b8430b86511612 0x178406785c70db6 0xaf409b40cf88d2) (w 0x33c14c8be30316 0x33c2658002819f 0x1a32067c9f3019a 0x62c0ac82e119ae))))) (q (q (q (q (w 0x6bc23485e50392 0x31404641ad835a 0x6b40e2818b02b2 0x105c06680cf13e6) (w 0x1dc005856f0bce 0x16e64d80c700b6 0x1c5a046c9d90bbd 0x219c2f0405b80b6)) (q (w 0x10ec44340c785e2 0x14dc2ee8461142a 0x4c09b86510dc2 0x18ec0f4818b031e) (w 0x179c06382b70562 0xf4c2e080770ade 0x16dc2fa85cf071a 0x16c06085fd0922))) (q (q (w 0x222438d40138016 0x31c158863b03d2 0x15541c6801307a6 0x17dc2e085cf0a8a) (w 0x179c2db84910bea 0x2c02d80c10bfa 0x1a1416f40139936 0x15bc2ef85370db6)) (q (w 0x9e01387d2819f 0x1d0c39c89a711fe 0x1d2a0d6c53d0b4e 0x19c0268753134e) (w 0x62c0c78123035a 0xab414c82dd03d2 0x17042d385e7019e 0x3042fa85cf071a)))) (q (q (q (w 0x17f42db849111f6 0xbc005856f0e2a 0x33e03b805b0026 0x1e841cf81450655) (w 0x297c2c7823303a2 0x14f41e98461142a 0x1d141478754828b 0xb740f488011112)) (q (w 0x5142f082ad0532 0x1dc2f380cf0996 0x173c1c685c10a8a 0x17dc2aa80c10bea) (w 0x17f42db849111f6 0x4c017800b0e2a 0x209436c401380b6 0x285414a8267028e))) (q (q (w 0x15bc4ec85dd08c2 0x247c38d40cf87a6 0x31c15682b7019e 0xe341e982e704e2) (w 0x15542d585c10b9e 0x23ec2fb85f50a8a 0x3042fe85b70922 0xb4438a80770016)) (q (w 0x43449740c7859a 0x118429b84bb0dc2 0xf4c2b785e10bbe 0x76c0a38266819f) (w 0x9c43aa8753052a 0x9940a38026828b 0x1e1a013c53d14be 0x60c0138097134e)))))) (q (q (q (q (q (w 0x514119858f05f6 0x1dc13880cf055a 0x15542e085ab0b4e 0xe3429e83d30bee) (w 0x23ec06085f50b9e 0xbc38a84910b6e 0x1d52013c00b0bfa 0x151403b891f0ff2)) (q (w 0x173c1c685f70aaa 0x1c5424885b70bea 0x2c06085fd005e 0xbc00980c7004e) (w 0x1b5438a401380b6 0x16c0178013037a 0x91460840138016 0x17840e585dc804f))) (q (q (w 0x82403982a080b7 0x2bf204bc2b71766 0x19840468b990b22 0xadc10481ff012e) (w 0x11a44c881cc812f 0x31c2658898818f 0x11a410f802f03fe 0x1dc005856f0026)) (q (w 0x1ecc4ae836e818f 0x31c234821f03ca 0x31e38b80130bce 0xadc42984050d9d) (w 0x25c3ec873a819f 0x4c005856f0e8a 0x10820a2c077018e 0x1bec393818b9772)))) (q (q (q (w 0x17f400981fd00ee 0x6b606384910016 0x6b404b818b0e09 0x17f40fe856f0e4e) (w 0x124400982130016 0x8443ec8077018e 0x25e063800b028a 0x10844d2847703bd)) (q (w 0x16dc2fe86f707be 0x9440a641458922 0x84c04b81450422 0x31c005801303fa) (w 0x84c0d6409780ee 0x1c620a6c01300ee 0x8403b4097812e 0x843ec814c8043))) (q (q (w 0x33c0a28211003e 0x1dc109800b03fa 0x7e04b80c70026 0x51405080210e21) (w 0x1dc1098719019e 0x144400981fd03e2 0x7c00580c7062e 0x4c01a871a8027)) (q (w 0x2c3ec871100ee 0x2c2fe8997018e 0x4e64d80c70922 0x12442fe8a650bb5) (w 0xbc00580130e2a 0x251a009c713018e 0x2ae200fc2d1059a 0x13e2010c1130912))))) (q (q (q (q (w 0x1f3c1c64035825a 0xad41578b5680ef 0x26044f5409785a2 0x205c33440c7920e) (w 0x19ba067c32d06b6 0x1c4007414580c6 0x30c30c407180d6 0x17dc2a281c317ce)) (q (w 0x44c4f5847b048a 0x105c2f380c6829b 0x1c5c388871d0226 0x10320d6c70f0317) (w 0xc5421a83f5152a 0x30343058175071a 0x18c20bac013035a 0x70e38e811308f6))) (q (q (w 0x79431e82cd0e19 0xadc40888fd0206 0x134c33686f48397 0x18ec181820b16fe) (w 0x20440f288fd0e76 0x210c3b141cd8226 0x2f9c06187710c32 0x44c47e81cd0192)) (q (w 0x5d438b856f0bce 0x2d240248430839b 0x168413d81a483a3 0x1ac4308c4c83bf) (w 0x14ac1c681df0882 0x168413d8c010be6 0x2d1a0f3c0130bce 0x26442548a0d019e)))) (q (q (q (w 0x33bc261851508ca 0x7c608980130bce 0x11c41c481d103cd 0xfd42db8417071a) (w 0x1684009827b0be6 0x12401e81de83cf 0x31e20f9c34b0862 0x3d44b3862b019e)) (q (w 0x4c1fa85b70806 0x2b407f826c83ff 0xf340da87370152 0x77c379818103ea) (w 0x7cc0ff805100c6 0x1684600852b03ce 0x1c4442181f10e32 0x4c2b783f50b6e))) (q (q (w 0x5d4386871b0226 0x33b2028c717039a 0x29605282c102d2 0x16ac14084250821) (w 0xea4417896f060a 0x23ca054c5b7065a 0x12f2056c22b0442 0x1061a88b490082)) (q (w 0x10c40e8803d0979 0x1f41aa40ff8082 0x12f40fe82371606 0x10c40248043007a) (w 0x4c1fa85b70696 0x33440ba403d85ea 0x30a42e640438026 0x1c2419d81610fe6)))))))) (q (q (q (q (q (q (w 0x7a412283b50e36 0x3bc1b14049908a 0x16dc0698431065a 0x1f61da801307ea) (w 0x10c17385e70092 0x1c4438e870d0e2e 0x10cc30085248093 0x12602180130092)) (q (w 0x1bcc17c80710149 0x1c5c1da8a3b1286 0x7dc056836b01a6 0x124313828d0b6e) (w 0x2041d240a58086 0x28ec379823700e2 0xa44218800f01a6 0x4c1fa85b70152))) (q (q (w 0x1240218627051a 0x1c4438e8717014a 0x4c024862706a6 0x1ef438c40498086) (w 0x9ac15681230b42 0x3332052c2550f8e 0x16dc056804101fe 0x10617a801307ea)) (q (w 0x10c44b183a912dd 0xf400780e9027e 0xfd42db80a50082 0x10c02482f509be) (w 0xbd426f87170026 0x1c7400980430092 0x1c44021804903de 0x10d431a8076807b)))) (q (q (q (w 0xf601e8013181a 0x18ec061889d1839 0x1fd410280590b82 0x44c55c88fd12ce) (w 0x1cec39c83b5056e 0x23a41fa85e70e8e 0x1062db803d0026 0x1e5408988430299)) (q (w 0x126305870f0087 0xadc0f281bf09d5 0x1d5c1c3811314b2 0x170444e40498092) (w 0x32447e87f5127e 0x1d2c52c82b70226 0x23a402080490eca 0x10638b803d0026))) (q (q (w 0x154a024cc3b1335 0x14bc5bf857703da 0x54451c4077876a 0xd2421880d3108a) (w 0x4c1fa85b70abe 0x36451d821a8153 0xcec31285cd0cd6 0x14bc2a2857b03ca)) (q (w 0x179c55985fb0a66 0x2b61da824505ce 0x4c54a80490e31 0x170442f80770b9e) (w 0x2a42db85e7015a 0x23a4388803d09da 0x1c3438e803d0026 0x2a6c31e40418082))))) (q (q (q (q (w 0x10438b40a99622 0x117c05e8a108083 0xfd42db80490b9e 0xd0419440ad8026) (w 0x11d40568415096e 0x10cc43e844f11d2 0xf400983f50082 0x1f6c3ef871c815b)) (q (w 0x10438782b7015a 0x27541c784b4815b 0x2b430085d508e6 0xf41fa843310fa) (w 0x1f42020c0130082 0x261c2188a71069a 0xd82056c1710b6e 0x227438c40e980be))) (q (q (w 0x1fd405685c10286 0x4c01e83f5056e 0x3fe38e870f0082 0x8c0a6ca951335) (w 0x1ffc115813b0342 0x33b42d7855f0ac2 0x3fc14685a3015a 0x10401e817107ea)) (q (w 0x286438c40238026 0x1c3c0a1871d056e 0x10cc2278987066e 0x4c01e80410046) (w 0xf4474818a8047 0x328a020c70f0026 0x9a42c28173069a 0xb1c54a8a130272)))) (q (q (q (w 0x2b617a83f50ac6 0x2b4347855f12dd 0xbd401e8013058e 0x1fba011c0410046) (w 0x8c1fa843310fa 0x1c3a011c013007a 0x1f3c4bd403d80a2 0x10d421384350c6a)) (q (w 0xfd42db803d0083 0x250c1d5403d8026 0xcb411c8c4f0de6 0x11e4044810880a3) (w 0x156c1c689d70113 0x10c42fa85f70b9e 0xfd4164871100a2 0x1ac40db85ff0026))) (q (q (w 0x1c5c02080230b6e 0x4c1fa85b7007a 0x1c3c08981ca807b 0xf438b8023063e) (w 0x2b648d884480a3 0x3fe1fa85b70081 0x1fd41b3855d101d 0x5bc136413b8aaa)) (q (w 0x4ea0b7c1390596 0x5bc011831f0b6e 0x8c028803d063e 0x26f40b683c2807b) (w 0x1bd2028cb1b098e 0x179c20b88611266 0xadc08180230ade 0x2dfa09dc0a70e22)))))) (q (q (q (q (q (w 0xbea0b6c1af00e6 0x17fc358828d0592 0x16dc09d870f0472 0x10438b803d0046) (w 0x4ee00983f50b6e 0xa14135813f130d 0xf409d828b04a2 0xb0c18b403d8b6e)) (q (w 0x1ca423a86f08277 0xf461284330276 0x8e00983f50046 0xf615b81131245) (w 0x1d5209dc7470e72 0x76c3c687630086 0x1e02021c0230276 0x182c021874103b6))) (q (q (w 0x11841bf40438046 0x239c06488bf0186 0x8fc1da829f19ee 0xfd43a3873b0e8a) (w 0x249403e87108277 0x11844fb407d8046 0x2e443d988bf02df 0x1f43b183b519ee)) (q (w 0x4c1fa85b70bce 0x1f6011802705ce 0x7944e186dd1961 0x19c0c780d51236) (w 0x1e343b2815b124a 0x91401380c900fa 0x8c2db80130276 0x16dc02080430e2e)))) (q (q (q (w 0x2d7a013c01307ea 0x34c42280c302b2 0x33dc196845d0862 0xed43ca882d16de) (w 0x4c1fa84030b6e 0x23a438687110046 0x1c5c38e80270026 0xed41718cf6804f)) (q (w 0xfd42db87110087 0x1f0a03ec0230026 0xf1c3ff82ad0372 0xfd42638d1f064a) (w 0x347c0b7866481ab 0x239c06187190c32 0x1c6c0648b4d047e 0x20b41968431130e))) (q (q (w 0x1c441fa83b5053e 0xe4557413b8b6e 0x35438c812d10ae 0x32404080c305e6) (w 0xa4421889870de6 0x33dc196810d0222 0x16dc1da8067105a 0x1c44276827107ea)) (q (w 0x4c013807d0276 0x16dc020871d0046 0x9e38b801307ea 0x207c35483f90e41) (w 0x33dc06781030186 0xadc089894b0192 0x4c1fa84030b6e 0x1d2a03ec70f0046))))) (q (q (q (q (w 0x8c03e873b003e 0x1c340ed871a8103 0x20469185ff0046 0xfd42db8041004e) (w 0x1f438840818026 0x3f4164808880fb 0xe340fb8013036e 0x348c2fb85cf0ab6)) (q (w 0x1f42ff86b11782 0x10404080270b6e 0x1c5c00983f50b6e 0x1060c481fe804f) (w 0x1f601180670226 0x1c3a021c0430e8d 0x16dc021807d80fa 0x10e011801307ea))) (q (q (w 0x2ae4156868f0be9 0x10c3b2874b042a 0x9c2db860b052a 0x2ccc3d940438046) (w 0x257449d87b28103 0xc144cd84611666 0x179c1da890f053e 0x22601180670026)) (q (w 0x10601180670081 0x10c17380890e39 0x18cc34c40438e22 0x33c000857f01a2) (w 0x33dc4a581ff0166 0x16dc39c81130113 0x19c00983f50806 0x8c20b80030996)))) (q (q (w 0x20c379407d80fa 0x1f4c38680410222 0x1ac416281470a76 0x16dc20b800300fa) (w 0x1c4402180270046 0x16dc05080888083 0x19c00983f50806 0x8c20b80030996)) (w 0x105c001842b0e1e 0x3fc02082510046 0x3fc38880270026 0x11c7170026)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026874047126208553),(2,127008962437172),(3,3173083187703512612868),(4,132506520821961),(5,17114726612),(8,2147663877),(9,2089172),(10,1459212463588810761),(15,35737819324457),(16,33853502009408822280888361),(17,140202766745815),(18,968380035038740532),(20,1753300),(21,8523364137141049639047),(22,1824004582020554784),(23,712789),(26,30528587057080167267999785),(29,7674638256168252833927),(30,508960088569323561),(31,574460400068223070638363279400),(34,311995045780855011303334707241),(35,8892371100947820437639),(36,8449599697538193727694),(38,1013416031312281672),(39,42374010715946587046437488984683856004),(40,631423777865821340842898915368),(41,17593662578695),(42,508954591547760647),(45,8188035117),(46,3800466176180469760041),(47,218257957208073),(50,1031386441974095889),(53,79723788034088),(54,8117414167029421744180),(55,110510113611816),(56,80274080735272),(57,504463088360833068),(58,110510113595432),(59,311995045817910650479091032108),(60,4219251289307927616788253274832937),(61,436896996167852064),(63,67073766473773),(64,4649088457317460426796),(67,123708816752773),(69,572017632325853206),(70,36876370019311652746674220),(72,4169401057655331921960),(73,311995046039271561770144464937),(74,4685981958111478079510),(75,3800322046698742784050),(77,1031430429889052724),(78,88255274414892394825711620),(79,64986515060305552884154408),(80,100609676443681),(81,3689596541311469797399),(82,828743153124540456),(83,15032918049),(84,29017540463018626005745710),(86,1787959292192931844),(87,4501514516274400895017),(91,8892344075504248758432),(92,123709488177236),(93,132506520821832),(94,100067571884085),(95,1736757),(96,140203907621071),(99,38085332718917925116321824),(111,38085332714414874707812393),(112,423386198628032519),(113,38085258787812697031745580),(115,968374534258720808),(116,1787969188938678290),(120,4169428084752600719433),(124,279803768539733408214648528937),(128,72544072473421857075568657),(131,4685909879623296319520),(144,119989651124386389173518340),(156,95118829191208),(158,1085494519158644776),(159,90718635196456),(160,4888650045273899197649841059971124),(161,1040457422299242536),(162,277320633504121257558177628169),(164,2576143351784017122506072687853614),(165,125905155432500),(166,118211795861700),(167,1026915284114505769),(174,4169401057655331913769),(177,1819524076029878325),(178,900789752046477365),(179,132506789158952),(180,100617059360808),(181,96218475716648),(182,504458139887165493),(184,127005875298344),(185,127004801294376),(188,4990069519723467428909853051076740),(189,9408924968811891384480),(190,819750800901324841),(191,9445881507353623863456),(193,101717039816745),(195,1085480223091335304),(196,30239321489415),(201,15089729411561979904017),(202,131957301747901),(203,8560320664682027982908),(204,69825498456117),(205,38083524748825525051768854),(206,72846340790326953545629736),(207,128105520898088),(209,8560118009300832780328),(210,8560081975006121230376),(211,959379433189539985),(212,8560118009300832550952),(213,8560118009300698333224),(214,9408920464662172598464),(216,123709353992393),(217,220455974060076),(225,1080986519537983553),(227,824220858578214953),(229,819708462857887776),(234,9076816018191838306356),(236,8744801627218558124072),(238,16108069005),(241,8560320664683168636980),(245,508962286787223593),(252,16040190086),(253,77380661380308377942892584),(256,1783457341564592145),(259,14905478150204336472081),(261,3959857188),(263,9408924972111030395086),(268,869298094524735528),(270,18610956671574681050394330355585925124),(272,106114751782952),(273,4990062092083231730159888158613556),(274,77078097879504493567467560),(276,633902378211985201893505163304),(277,106114751766568),(278,97318390079528),(279,125907033817128),(280,9445602263833949700241),(282,631419546256495281921452195974),(283,106114751537192),(284,132504104607784),(285,132503030603816),(292,549493036447866899),(294,47832447107091),(295,56631627087879),(296,12282388532),(297,12550823988),(301,7969952768692341612585),(302,138001058742324),(307,846777896962129972),(308,103366442500148),(309,101167016476724),(310,103366039732276),(311,103366442385460),(317,132506789388328),(318,631419546256441231028872732712),(321,968375087236694163),(323,128108608659496),(324,123709353959571),(325,101717106917416),(326,106115288719400),(329,572019282465710135),(330,105565532897321),(333,132506252222648),(334,67626139557933),(335,62127776047145),(336,7248289851),(337,990911775527551116),(338,128108474212392),(340,572007734506324014),(341,1040455223679312073),(351,459406749175447591),(352,12953559214),(353,132506789404712),(355,12953559092),(369,12885696545),(370,12953329760),(375,128108608430120),(378,106115287646248),(379,55529901105197),(385,311994743512650738534988554280),(388,4169428084752332283977),(389,55530236723205),(390,391858251249393671),(392,8855477612801541177384),(401,38085332570285391571394596),(419,8781695141206379520040),(423,3813533750223803018476287043141673),(434,12027736550504988745796),(436,391853303446970375),(438,571986292754423816),(441,314470622262866765796719558672),(443,53332018683957),(444,574473397201542205999301558324),(446,38386604798996417347846162),(448,1040432681274720296),(449,14362787863),(450,3342426),(451,8855446067257748660272),(457,1008912430208385040),(460,26374217734),(462,8560320698773867495464),(464,77077913371533560258298049),(465,628946084029577262529404018834),(467,7933005275835657166888),(470,70126220951342823417462991),(472,127005874356264),(479,132503634845841),(482,77380661380282536600920104),(485,122417242824667389733159009),(487,38085295852459622738239492),(488,572019281995948097),(490,8892362092100639424552),(496,38387896287276902407159852),(497,571993588077164205907767263272),(498,1026939476592099475),(500,572019282331312175),(501,972894631594246204),(502,46734814265348),(505,14351972260597132320786),(508,30528070408617470038523908),(511,70126147164364874680680500),(512,8560329705974398378119),(535,12953509940),(547,53882311630898),(548,14757823148216879308818),(549,14430150752),(552,436900295038320684),(554,122408425145856978944622624),(556,1040437629076815912),(566,62127776178221),(578,52782934212694),(580,33853132975441558479642656),(582,277329096538314923719679672328),(589,4685909891718528172036),(598,69822255308792517060386856),(600,9445818439364641030184),(601,8523595823),(610,213861857525859),(614,6040494086),(615,67076987822125),(620,1157565304919687264),(621,222109872087093),(624,1148541614736023735),(628,8707894648066151055524),(632,463925193283657781),(634,110510717607976),(637,6912786479),(640,6040231942),(642,74357719601440902301278263),(644,3154452488),(646,56627600588807),(650,30528992912467538016059424),(652,4685977453962094895159),(653,215423632351540509353345081362),(654,69825498456081),(655,70126146939162904421793832),(656,69822882543158361513328680),(657,2069021205924277774537687931355140),(659,9445602263833277530152),(660,88859848194340627136561192),(661,132503634845736),(664,72845824385085578860331144),(668,596756317982466026143079628840),(679,13503588686185794158686),(683,3800470679781305139209),(686,9076883578784056729640),(689,106115221454900),(691,972894631326457989),(693,1153054008711544977),(694,14905541204447678767136),(696,572009935274672188),(703,97926681115942210632744964),(704,1148550411634614491),(705,636374026570292702559656329352),(706,124807187726388),(709,77380661380308377943056577),(719,120408805392531),(720,125905154768936),(721,9408879915220948369448),(742,30225359338372845508296710),(746,1153061707843379404),(747,4021845122763840700453),(757,13503588680687564865619),(759,633902378396466153429483135184),(763,140754603065566),(764,423387848835145781),(772,101166076813364),(774,213856219611140),(775,70126220757660545743331415),(776,216055242866692),(777,218254266122244),(778,1080989268317151304),(779,213858904293420),(780,222652312633348),(782,3579091736498281029664),(784,3252489),(785,3350793),(788,3318031),(790,59380406452284),(791,3252501),(796,3252503),(797,567485442510143532),(798,49481915940908),(799,3318043),(802,3318049),(803,3350817),(805,7969952762092855926825),(806,3252517),(809,125908578640077),(810,118478530806414892184436742),(811,3252519),(812,69822679785517),(813,3350823),(814,216057927548972),(815,14646976032994075500562),(816,217707194990636),(817,59380540940324),(818,222105241501740),(819,224854020571180),(822,53331213451281),(825,1148541615004565708),(826,3219546),(827,405371251101163538),(829,4685981950963511386153),(831,8892371099301170454694),(832,1765446242194079790),(833,38387564169320182544023598),(835,288262265613172780),(837,125906362728488),(840,8449581680389629706300),(842,3252549),(843,3318085),(845,4685909891718528278568),(847,3252551),(848,3318087),(850,3317850),(851,6376087612),(852,3244122),(853,224307217989731),(854,216060880781411),(855,222108194734179),(858,1148550411634352305),(859,38387564173826529675354144),(860,3318097),(862,463910897484898340),(863,120960709206217),(865,3318109),(870,846777893941313576),(872,30829748465705265861550086),(875,4132476023418390904848),(881,7859258793451202519076),(884,30528992912463689322709028),(886,14647106647829904506884),(887,869296994543566888),(888,9408924968811891458255),(894,2498650),(896,633902378027315075530523861032),(900,4649088468862332477486),(901,279807395427733090111701794822),(913,1040457421293019176),(917,224854490456110),(918,1787985682753986569),(919,463926292996636716),(920,77380661380311125580972207),(921,72845197092194933309243432),(922,77077913371533560258347208),(948,123709353959557),(950,68916889244808477935108256),(968,572013783632502857),(969,572013784035155975),(970,62128917127173),(974,463922444504735766),(975,572013781216305193),(978,51682885394454),(979,7969952762092520382505),(980,8523579452),(983,1031448024424554697),(984,9408924972660919164967),(985,567488741313462316),(986,69823436044574059461533828),(987,8523726942),(988,77077913376038259933241399),(989,8892235973168259457064),(990,62129185456164),(991,135802304004148),(992,59379802447925),(994,38387195238944507204919318),(995,103366442246196),(997,123709823836373),(998,117112149426308),(999,118761551667401),(1002,4685936918815998140457),(1003,1085491218207924264),(1005,15100813328),(1006,4649083966364700041289),(1007,62126769537041),(1010,38085332768466318251393065),(1011,504464188006678574),(1012,49479231258628),(1014,8855482116403384385732),(1016,77077876478043212406513704),(1017,32989040255012),(1019,1153061708514517219),(1023,77077544414123640489361580),(1024,454892702644117542),(1025,8523710556),(1028,508960090381426720),(1030,77380144857960215316136109),(1033,572010484829044791),(1034,67077793128493),(1037,77380329338894157630308392),(1038,436896996302069777),(1039,40136872591401),(1046,508960089106333737),(1049,106115557081140),(1051,6174695484),(1053,101167016550452),(1057,40135865663495),(1058,30240126844950),(1061,8560320698775009263749),(1063,454903698095988777),(1067,454903698095939622),(1069,8523260544995784310824),(1071,67077793030189),(1073,574474001996506921287833665669),(1076,16949137695868661122944792735388860420),(1077,118761685950660),(1078,13825794191),(1079,40135395975206),(1080,495452589698629654),(1082,572024230469492830),(1084,77077544414117043620905126),(1085,574472188349523076264823423111),(1089,972895730301067411),(1091,109960826789897),(1093,35737148137504),(1094,6788910781414049914932),(1095,224306882338848),(1096,572013783363805225),(1097,56630687752199),(1098,69825767161901),(1101,103365100068916),(1102,67077793423420),(1104,62129185521700),(1105,118761551593565),(1106,62127306473489),(1108,1040432681274720431),(1110,69825498636335),(1111,14832099388),(1114,463918595878494230),(1115,9076843046387410083975),(1116,69826572509278),(1118,1022420481855488052),(1119,8117535783455445032993),(1122,77077913344508114606137545),(1123,405370150784114692),(1124,405371797366702084),(1125,9408924951217289035828),(1126,508966136420106257),(1129,1031425481684066356),(1131,3468379744110390091845),(1134,4685981960860659458085),(1136,224307956195425),(1142,8855473062466562695209),(1144,999917878961684551),(1147,1085494519158989007),(1150,35737685041184),(1152,62125158727697),(1153,454896551270432809),(1154,508962287257034793),(1158,59380406648868),(1159,508960089106317320),(1161,31131979875570177766735876),(1162,70126220946838673564442760),(1163,53332421566486),(1164,8412688192243150422148),(1165,218256749289476),(1166,222659628245087),(1169,508942496047636512),(1171,74357129233564152391712914),(1172,217711825920095),(1175,1842018980530036768),(1178,504452641725153296),(1179,106115490046004),(1182,15089684372816524361732),(1184,131407545245776),(1185,12953329680),(1186,105560699969577),(1187,261239018514399273),(1188,69826572566636),(1189,40134926139414),(1190,314470623664994976676645617668),(1191,572019282331623504),(1192,62129185767492),(1193,38387564227870826728734766),(1194,69826572492860),(1196,2361457992901419450412),(1200,1153061707843379407),(1203,609133602644441458771784630280),(1204,1035927981531652233),(1205,27381211229),(1208,55528558764037),(1209,279807697290302658488111005712),(1211,59380406231045),(1212,8523395679932775022793),(1213,981902929958609095),(1215,378330957209452548),(1220,688378080897443154994013593618),(1221,7248552027),(1222,3579096240094217027588),(1225,1040449725718405270),(1229,120960709206212),(1230,508960090515742793),(1234,1148550411231912081),(1237,9408924951217557602464),(1238,668502130021185303311632367622),(1240,8523395679932774531204),(1242,101167016558644),(1244,3099287214106366590982),(1246,1085494519158644788),(1247,16624685559240341772713988),(1249,255033179546539802133392408580),(1250,97927160843884165750923334),(1251,77077913394053208803508400),(1253,14698610901),(1254,67077457584181),(1257,123709890928846),(1260,4132561619849797025836),(1261,53332622778385),(1263,508962287794004021),(1269,508960090515644448),(1272,69826572550191),(1273,3221561349),(1275,6174498869),(1276,508960090515800137),(1277,1085497268072390820),(1280,224855966539780),(1281,423387848835145732),(1283,454893802491289622),(1285,53332421566496),(1286,50581897322528),(1287,47834259308599),(1292,972894625084514364),(1295,9445881521099398504670),(1300,50581561843748),(1302,14647165178680061501444),(1303,574468863618817452035002777672),(1304,8707908163812835532964),(1306,572010485164728385),(1309,53331213074449),(1311,8117549289861649940625),(1315,508963389318815791),(1316,1031448024491663561),(1320,508967235931873297),(1321,131957301805245),(1330,15100813376),(1331,106115288719412),(1336,1148518522240155798),(1338,139652204838999),(1343,123616428434603792144596998),(1344,67625804152854),(1345,9408924972109151125670),(1347,69825028612140),(1348,1148518514588811287),(1351,123709689569481),(1352,36875742649865312699301894),(1354,14832804046),(1355,67076383744045),(1357,50581092057133),(1359,7084198304777511444516),(1360,391858251249369095),(1363,125908511531209),(1364,140754602025055),(1366,69826371133527),(1368,567515133149659182),(1371,8855482116403384426692),(1372,53330676514864),(1373,123709555384530),(1375,5839044627),(1376,56630687899667),(1379,9408965501757622247476),(1380,391845057109860393),(1381,6308945939),(1382,450409446398009348),(1383,1085491219550249153),(1384,8117526774615044055237),(1389,51682885427238),(1391,1080917243191697440),(1395,53332421533776),(1399,999917878961578119),(1402,4685900884519474806828),(1403,123709689569425),(1404,124809335447748),(1405,30829305680793252013326340),(1414,495452587550908438),(1416,52782799994964),(1417,572008285671448620),(1419,217709812637783),(1420,963883583378350217),(1422,454892702644117512),(1423,9076870068535266394247),(1424,459416644847460358),(1425,3800484190580187258921),(1426,463901001410486280),(1427,508966687316852782),(1428,62125158744081),(1431,589329282504676333603024257111),(1432,463918595274367017),(1434,572008835762855980),(1438,4685909896114091376644),(1439,30225285519868054475153412),(1441,7248502869),(1442,40135395975204),(1443,38085295852459621597265964),(1445,2398315446753523138568),(1447,8523710524),(1450,69826572320815),(1451,31131979925116371476004908),(1452,53332622925904),(1453,25841275027464),(1454,378340305340129286),(1458,6107603012),(1459,55531444805705),(1463,43985364615209),(1465,26391433519112),(1467,40136536670225),(1469,7248535643),(1471,7248240693),(1474,62129789599789),(1475,47832446869511),(1476,30829748429675369062522886),(1477,222109872169004),(1479,3579096240096901709868),(1480,62127776063529),(1481,53332622925856),(1482,6913015855),(1485,319781964573900807),(1486,12885942327),(1487,432395046546055184),(1488,69276481093727),(1489,4685981933919269093382),(1491,15089900570890291265540),(1492,828724460621889588),(1495,26391433519140),(1499,8892344059559316553780),(1505,1153061709118578919),(1507,59379802349605),(1509,463924642386616327),(1512,2662693),(1514,98530110949524704778838022),(1515,9445881440274957778999),(1517,1080994217462300832),(1519,418881498482327596),(1522,8560320691626237272116),(1526,38083524775852071021019158),(1527,432397797070135340),(1528,9445818456958974992544),(1529,4169419070953859956780),(1531,3800434650984151662596),(1533,132506252427473),(1535,60480052453383),(1538,1085498917339742412),(1541,47831507533831),(1543,9408884439714383716527),(1544,29140413947945),(1545,508967235126427693),(1546,30830929138404521199083559),(1549,69826572566629),(1551,14942434709640212832309),(1552,88859811120687052333850660),(1553,1736791),(1554,123709488275657),(1555,1040457422299799716),(1556,62127776047141),(1557,423386198627762180),(1558,8560329651541592694839),(1560,38387158331941710465400836),(1563,423386197420032007),(1564,49481580167174),(1565,1031444175731146949),(1566,10804707336),(1569,76775645023141755612676297),(1570,69825095983126),(1571,70126220951342271513641092),(1572,38385424153325907069779974),(1573,454896551404675113),(1574,900799096821628960),(1575,53331213467665),(1582,572018181410316326),(1583,4685981958108659130390),(1584,14905478154053365456928),(1585,117112150016204),(1586,572019281995980887),(1587,9445881440274957803575),(1588,27447959558),(1589,26391030824967),(1591,1035875747950420009),(1592,463918595274473513),(1593,178676478173188),(1594,4649011899972488454166),(1598,495452589698629687),(1599,572013783363952695),(1601,4649043430118823370807),(1604,38387564227870826728915002),(1606,101166076035123),(1607,67076719550524),(1611,62129789771824),(1614,9664208929),(1615,12886081569),(1618,9076811512392852299977),(1619,255033179288258360753170481156),(1622,4685900884519944691758),(1623,1783476034336047136),(1624,1639371840973873193),(1625,1148550411634647175),(1629,117661972742198),(1630,463926289976598566),(1633,7969952762093124419621),(1634,495452588758982663),(1637,572010485365874732),(1640,15101255893),(1641,1824010631885045844),(1643,27179786246),(1644,628947897750361596845895565510),(1645,69826572492892),(1646,62129185398829),(1647,59379735519302),(1648,4169401060405856100425),(1653,571990691472113708),(1654,9408911456361325715622),(1655,6913040431),(1656,1787975236386856964),(1657,40134791921671),(1658,26642653190),(1666,125909182619849),(1667,8302034749398523125920),(1671,9372053999211693621403),(1672,1085494519158907076),(1676,572010485298987060),(1677,572008835762855990),(1680,1787969186388164626),(1681,1148550411634589889),(1682,990911775527501957),(1687,968389930576437382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e0118cd10025 0x1c3c05381cb0e2d 0x270a013c0230922 0x337403b81e116fe) (w 0x1c6416080b10a5e 0x179c02481a70546 0x1e540868a95048a 0x2b7c37980850e3a)) (q (w 0x4c38689db004e 0x125c24a838d08f6 0x8c24887170046 0x16340cf83008083) (w 0x10e01d80ab03f2 0x1de01184910e2d 0x250c0428043030d 0x1bcc1eb85ff0472))) (q (q (w 0x9c020807713b6 0x125c24a838d08f6 0x5a414140278046 0x21410c82a30582) (w 0xd5c0e1870e8083 0x21b414140438046 0x21408c80ab0546 0x129c38383b3046e)) (q (w 0x11ec4f58a9513b6 0x8c24b8495071a 0x10203bc28d0026 0x43408886f3152a) (w 0x4c021828d00ee 0x8c24b8495071a 0x8c2488717004e 0x23f45c986d68083)))) (q (q (q (w 0x1c3c15b80a705e2 0x276c020856f0922 0x124438b802308f6 0x1c0417d40438046) (w 0x10c14682390bfe 0x6b2013c0270082 0x10601183570922 0x1452021c2c3138d)) (q (w 0x10c38d8cef0986 0xecc11d899b072e 0x129c626846108ca 0x1c3438c80a7094a) (w 0xd5c248847b0e1e 0xe3401380410a72 0x4c0118497092a 0x17b41e2825c8087))) (q (q (w 0xa2c1d884c9158e 0xfd402085390086 0x8c24b8495071a 0x124438b8013004e) (w 0x2a5451f40418046 0x43408880a50de6 0xe3423d871d13d6 0x4c0118497092a)) (q (w 0x10e013804105ea 0x149c1cb87311065 0x12941d984611336 0x17fc465810d094e) (w 0xe3423d80430472 0x4c0118497092a 0x1c5c013804105ea 0x2ba013c0230922))))) (q (q (q (q (w 0x12438c89050bb2 0xed454a84a308ca 0x125423d80130e3a 0x1060138023092e) (w 0x1040018c3b0299 0x125c24a8013082e 0x1c62020c0270046 0x30c230804907f2)) (q (w 0x4c4a580c9094a 0x8c24a849708f6 0x349403c4043804e 0x8f404284790076) (w 0x43417186f307ae 0x124001403b871a 0xec252804308c2 0x4c20b804113b6))) (q (q (w 0x8c24a849708f6 0x124438b802706ae 0x10d43e740278046 0x12541c680130e22) (w 0x8e0138023092e 0x7944b940278e3e 0xee16b85e90af6 0x1c741da8c891339)) (q (w 0x10623483771006 0x1ca021c2d3004d 0x91c5bf82b31206 0x139203bc465035e) (w 0xccc280407d850e 0x22600682a28107 0x29615982bb0cc1 0xcf429840ab9236)))) (q (q (q (w 0x159c03a831d0716 0x2c601c836280eb 0x1eca067c34310c5 0x55c5ad40d193ee) (w 0x68c4b481aa81ab 0x2f605e8d0e81fb 0x170c240846507c1 0x120c259868681ff)) (q (w 0x12746908b168207 0x4ee07085008233 0x51e06e824517d9 0x96414684f50a41) (w 0x131c03e414d8b46 0x5c4143850680fb 0x9244e14157898e 0x14e088805282df))) (q (q (w 0x2be20bac4751189 0x2a0c28385ad15a2 0x59c2dc855502e2 0x5fe300817e82cf) (w 0x6ac272822b0a81 0x253c34a89c48303 0xed423f89290106 0x11944fb41879172)) (q (w 0x67e23f80828317 0x2a0406480db0c25 0x27dc3308b270bba 0x68623e807b093a) (w 0x6b624e8acb17ed 0x1f120dacbc71219 0x243c541b98902 0x22fc4f541c38ece)))))) (q (q (q (q (q (w 0x1e3c33683b50076 0xfd420983050f1a 0x42201dc78f115e 0x102c19081dd14a6) (w 0x131c05e84e709ca 0x2f61fa85bb050e 0x9c405e803b0f01 0xd5c21e87f30246)) (q (w 0x196416c8b3e817b 0x2f4084c78b05ae 0xeb205ec7f30032 0xec0e5c287098e) (w 0x1642e6403b87ea 0x1dec3be890f0cb2 0x48c34883050076 0x72a01dc2450fe6))) (q (q (w 0xec3ba878107ea 0x2f434889cb1876 0x6408487f30246 0xf9c1f5403b8fe6) (w 0x2bec01c830d1502 0x37421e827903d2 0xd5c265803b082e 0x91406187f30032)) (q (w 0x1e2c24d877e817b 0x2f43f980190076 0x184c05882788077 0xb64330891b00be) (w 0x2c612282d7076a 0x1fcc00c871d0e3e 0xec3f981310186 0x1e0c4aa8784817b)))) (q (q (q (w 0x2c201dc03b017a 0x30c06483b508da 0xe42bf40b18e3a 0x1c5c058871e817b) (w 0x19845c480ac8163 0xacc2288cda815b 0x2fc058803a8213 0xb3442180ac8077)) (q (w 0xbc43f981bf03ca 0xb4405640b18192 0x2c415a82af1086 0x1e12058c1130192) (w 0xee01d80b105a6 0x2fc20181870e39 0x72446e41318e3e 0x1fcc00c80c31386))) (q (q (w 0x33d43304187848a 0x151c16b8cc505b2 0x7240e08c128393 0x151c16c82d7030e) (w 0xec09887830f0a 0x28ec10d857c8077 0xed41b2800709a6 0x1734308869d0cd6)) (q (w 0x1e06182630032 0x13142ce8ae707e5 0x1bf2098c1350c92 0x15f42ce821b15ce) (w 0xdc51d84d309a2 0x1c02c890f06c6 0x98c00c80c30262 0x1a1c2e58247019a))))) (q (q (q (q (w 0x2d642fc4007876a 0x1e1da80070902 0x30c13180190fd1 0xed45aa80068033) (w 0x61e2ca885e800f 0xed40038c2904c6 0xa645aa8686800f 0x1c741da800708da)) (q (w 0x1adc4f540078076 0x11ec4b341c18226 0x70438e41c993b6 0x1e38f80070383) (w 0x72e199805906c5 0x91c43a847f0031 0x2e145aa86870b96 0x661da81cb0a8e))) (q (q (w 0x2e1400c82990d0d 0x1c741da854716aa 0xec003871f0382 0xb5c4a340078e2e) (w 0x2bc0648acc8033 0x243c4fc84650077 0xea057c5c300ce 0x170c02080af08fe)) (q (w 0x1c7c0038067121e 0x632003c7170e3a 0x98434b8619017a 0xee4fb85e10cca) (w 0x313a020c20316e5 0x1c52057ca3b0836 0x20241c180c30232 0x2f6003802313d6)))) (q (q (q (w 0xed41228a9b0101 0x4ea040c9f70226 0x20424e89f908ca 0x179c05e87150e1a) (w 0x1c52040c0070046 0xb2443c40bd8046 0x86467684fd0233 0xa3413e85af04ae)) (q (w 0x1c3c37981710b46 0x2f404880af0e36 0x1c01189eb08f6 0x462057c08106ae) (w 0x96410c80eb0096 0x11640b885af04ae 0x1c6c37985a3051a 0x2bc08981110e1e))) (q (q (w 0x12e00380230102 0x1274089807f01a1 0x146c0708cf31502 0x32406181e915f6) (w 0x20612280dd04f2 0x27da025c04b0e39 0x2e444a340af9146 0x3e439f40bd876a)) (q (w 0x3e438a40bd817a 0xc1405780bd04e2 0x10f40058403121e 0xd5c03380070046) (w 0x30c4c6404b8096 0x2be0648c0b0c3a 0xe14198812b14fd 0x128423283631406))))))) (q (q (q (q (q (q (w 0x2f60578067093a 0x1eca025c04b0e39 0x34612289f71536 0x1c74078847d0611) (w 0x12c00380230e2a 0x7a428d8c74800f 0x12e06e80c3108a 0x3382003c0070e2d)) (q (w 0x250427140e188ca 0x16f4263828702ae 0x3c6668871481d7 0x46600380f9817e) (w 0x312209dccd10e25 0x3b442289bf02b2 0x9fa0e0c0c90186 0x22403c416982d2))) (q (q (w 0x2262dc822480f3 0x4641ab81650e3d 0x1aa43768360839b 0x36c5d141d1959a) (w 0x170c42f8c450206 0x77e01781d083b7 0x77a0f3c02f1621 0x110c61541df80ce)) (q (w 0x1f042e281e683df 0x7c615b852f113a 0x14bc0da8cdf1621 0x15fa0dac32f005e) (w 0xad407141f398e6 0x1c32071c7df14a2 0xc1407541f58112 0x1be43a983b9114a)))) (q (q (q (w 0x1ffc116851e81d7 0x2c64006804f07ee 0x1c8c11a8c0f0abe 0x131c0a1828702ae) (w 0x7d2006c1710b6a 0x13e2f384990096 0x1bda0abc04b0e19 0x1d520fac73901c6)) (q (w 0x23320fbc70501c6 0x337430c8b7f040e 0x1be407580550a5e 0x15407186f280ab) (w 0x13c02581f503ee 0x55a025c4990bce 0x1c6202ac4990bce 0x1c6c006870f03e2))) (q (q (w 0x30c027804b00aa 0x1c24c83570192 0x4640e6800b082e 0x19458e8786801b) (w 0x12e033870511da 0xd5c02581010de5 0xe0c20f404b801a 0x24140ef83ef0d4e)) (q (w 0x105c0c182fd055a 0x47c30080c30192 0x2140438078809f 0x17544b0847300ab) (w 0x1c6c02784e115ee 0xd5c300804b023e 0x4640e6800b001a 0x2804355400b800e))))) (q (q (q (q (w 0xfbc353841f0b3a 0x98412f81df0b8a 0x3240338b45163a 0x3400589450186) (w 0x2c4441b400b8232 0xbc3ce88b50d4e 0x12e07781f2801b 0xfbc2a482b30151)) (q (w 0x22d4438800d0b36 0x12a006c32f005e 0x126400680c9036a 0x464003832f005e) (w 0x32c2003c71d0016 0xda45648c690dc2 0x97c0aa8a908017 0x7945a2818f04c2))) (q (q (w 0x170c06180670966 0x32c460f86de801b 0x2c033803b0d0e 0x342e180c30192) (w 0x82c57a894c8077 0xdb401d812d07f2 0x30c0648067001a 0x27dc54d872e801b)) (q (w 0x2e9c58881d10b36 0x1aa41c280c90e5a 0x72201dcac10f22 0x1c52027c111076e) (w 0x8c3a44027804e 0x16bc01540798e7e 0x6740d1809f0802 0x5c41618239051a)))) (q (q (q (w 0x324434402b8e1e 0x4b4061885700ce 0x21e064894c810b 0x2cba04fc59b0a45) (w 0x169c2d5885702a2 0x11fc54340a988f6 0x4c2071c5c30a9e 0x1ea406480c30942)) (q (w 0x196412285c30fe6 0x3be22485ea81d7 0x38c42183990dc9 0x1bac1e540e38cb2) (w 0x196416b84db0cce 0x15bc38b85c305b2 0x19dc2eb4101800e 0xaec29a8b4e8233))) (q (q (w 0x1b9c494854e8263 0x406080870c82ab 0x66438d802b0e29 0xae00381010e2e) (w 0x1a1a071c1c101c5 0x4b442781018416 0x1c320abc06706da 0xac003856f01c6)) (q (w 0x1dc4fb40e38e2e 0x14241b681990d0e 0x14b44fd407780ce 0x1dfc1058b7f0246) (w 0x14241b681570d0e 0x15bc03b878100ce 0x9c403b871682af 0xac07180070ade)))))) (q (q (q (q (q (w 0x1de1728bf08057 0x2fc24c870f0c06 0x1c01582d301c7 0x1c3a0b8c70d0e2a) (w 0xac00381838fae 0x11843e5419d82e2 0x33438982b70f52 0x676015819d0e2a)) (q (w 0xac00380e30e29 0x2c7417680848057 0xac4e682cf13b2 0xdb4284817104e2) (w 0x1c2b7819d00ce 0x2fbc043402b8b86 0x1a6c32c80dd188a 0xac003856f0e1a))) (q (q (w 0x1c6c24084ac810b 0xb0c30740878e2e 0x9c43aa875110b6 0x38c146808681c7) (w 0x21e04280070056 0x21a071cb1113ed 0x21600380850306 0x21e2b7800b02ad)) (q (w 0x21c24c802f0019 0x1c2b7802b010a 0x2160cc8716801b 0x21e0768c450ae1) (w 0x1ea460f8b8b11fa 0x21424c8157856e 0x36015800d019a 0xae3ac80230e9d)))) (q (q (q (w 0x9a027c063009d 0x8c3c24063801a 0x20438b41718eea 0x17fc13e81fb0e1a) (w 0x1c6c387871f0586 0x105c006800706ae 0x10641b0408180c6 0x330c2eb8a03028a)) (q (w 0x2dfc4fb80c90186 0x79431d82470416 0x2ae450588fd0606 0x1c5c15b81130162) (w 0xd5c21e871f0026 0x105c00680070ade 0x1c7a040c08100c6 0x1fdc28240b1801a))) (q (q (w 0x1c320a2c5550b6a 0x15542fe81450452 0x1c6c16180b10b6a 0x20603180070102) (w 0x1c62058c12d0919 0x27dc058870f0742 0x19c05780bd0222 0xd5c38d871f0e2e)) (q (w 0x34031800b082e 0x2c600380810ade 0x348c38c80a91785 0x17f4386870f0742) (w 0x2c438d871f0aaa 0x1c2b783570016 0x18c0408417001a 0x2be08980ae8153))))) (q (q (q (q (w 0x240a058c4891695 0x1cd204fc12d013e 0x4c38c847502f6 0x2c404f810d0e3e) (w 0x30c38d80af0e2e 0x2a415b800b0192 0x18c20b808100ce 0x1c2b78357001a)) (q (w 0x361228b568017 0x18e16b865905b2 0x15343db819f09f5 0x119408c816c8103) (w 0x91c1058b7f13ee 0x1aa456680e8813f 0x4c454b84650106 0x170c06180c9019a))) (q (q (w 0x334040809f0d0e 0x15bc00580630186 0x1cf2040c717000e 0x18c06680770fae) (w 0x20424c87150c06 0x9c387800b000e 0xccc127857e80ef 0x198434b861900be)) (q (w 0x206199857e80bf 0x72a041c6970c32 0x2e2c35c86190782 0x17c33240a9821e) (w 0x33405482d5059e 0x17e0cc80c30192 0x1c5405387cb0e25 0x1184066805f11fa)))) (q (q (q (w 0x2c03b82b70f52 0x17e01380070ade 0x1e4456087931871 0x2ac201dc02f0076) (w 0x1de43884fb07de 0x2a619780dd141e 0x1de19780771169 0x36c02583990ca9)) (q (w 0xec06480a900ee 0x17c017832f0ade 0x20a02fc00b000e 0x19c489866510ae) (w 0x20e06180c9019a 0x1b7c30686970101 0xacc4818cb10db6 0x3342b78083048e))) (q (q (w 0x19c06a80c30192 0x14341cc86808103 0x1e7c04081af024a 0x2d12040c06701aa) (w 0xb3c04181250412 0x9c03380d50102 0x17e02f800b000e 0x1dc06483cf0095)) (q (w 0x17c197802f0076 0x1e003856f0016 0x2e07282590501 0x7a4400403b8b7e) (w 0x258439a405f83ca 0x2a3c48a40778bfa 0x1dda040c2ef0556 0xdf2041c78b0046)))))))) (q (q (q (q (q (q (q (w 0x2a624081131596 0x3204bc245012d 0xbc43f981bf059a 0x361688113012e) (w 0xbfc156895501d5 0x179c24c856f0c0a 0x14c3a786ff046e 0x211401880f5021a)) (q (w 0x238438c409781b2 0x19643338097154e 0x1c5204bc2d905ae 0x1674260871b0cfe) (w 0x54404b871d01de 0x6cc06c86e5108a 0x91406180ad0cba 0x170c16c82d70cb2))) (q (q (w 0x1c06680c90e22 0xf8a04bc0cd0e26 0x1c3421a8993074e 0x1c388871b0e2a) (w 0x25e06680970e26 0x1aa44aa8a2d0415 0x217c0ed8b350d0e 0x22b424080c90b86)) (q (w 0x1f9c0c58148815b 0x12044568aad015a 0x25e0cc80970d36 0x2b63ae80230ecd) (w 0x342057c097004d 0x2e1c61b80f5093a 0x30c42281e915f6 0x2c612280dd0192)))) (q (q (q (w 0x1c7c387814d0e19 0x1c6c0588711017b 0x2c60038097015e 0x87206cc0130ee5) (w 0x32416680c30122 0x3a608988fd056e 0x1c3404881670e39 0x1184388871b0e3e)) (q (w 0x794074863b13ee 0xadc0898ab911fa 0x2bc01780d90162 0x9a048c007012e) (w 0xa94518406380c6 0xdc01980f4812f 0x1a1c5aa84fb093e 0x193c30981350416))) (q (q (w 0x252448e89290a5e 0x170c2a3887510be 0x130c5ca86868067 0x167c4bd40378e86) (w 0x1f3c007888301ca 0x1eec38a843500ea 0x27c01b40758e1e 0x2403a87430262)) (q (w 0x32406180330e3a 0x1c048871100c6 0xce01380bf0806 0x25c041852f013d) (w 0x2dfc06181230a5a 0x2b431d80d90416 0x23f400681e50332 0xadc08980cd1572))))) (q (q (q (q (w 0x3604880070066 0xe1405284650f51 0x2b2c0648c690c26 0xce3c988ad0902) (w 0x17142268acb01ed 0x25ac1c2847d07de 0xde33386650c7e 0x3d419a85971795)) (q (w 0x223c5008c69174e 0x108a031c0c30192 0x1d648b849d035a 0x30c0648bf710e1) (w 0x20e03180ed122e 0xdc59382bb0bc9 0x1d44fb80830a92 0x32403180ed122e))) (q (q (w 0x1c6201bc091001a 0x14a031c7110012 0x223c0648c691402 0x165c5e580f480a7) (w 0x2fdc6348ba71402 0x30c064846512d6 0x12a423e8934813f 0x14e029809f094a)) (q (w 0x1c740318bf7168d 0x18e4fb80c30192 0x1d4031829d152d 0x32402980ed122e) (w 0xdc017803301b2 0x36048800d000e 0x1c5c01bc0b90e29 0x33400680070e22)))) (q (q (q (w 0x1e140a6874080a7 0x18e3c0875f0ea2 0x1d2c3b387f10e75 0x5fc38f40918ec6) (w 0x1cea04fc70f05ca 0x1c32057c74b009a 0x39638780b1809a 0x17a414940e98e2e)) (q (w 0xdd468340eb9862 0x12b4290841508f6 0x1c6c386828d08ea 0x1c4c387843905ca) (w 0x33438b80eb02ca 0x3ae00680530192 0x1fcc09a8cd30c9d 0x11142c9885f028e))) (q (q (w 0x2bec38480d11542 0x91406e884503d2 0x24405e871a81df 0x15bc07580ef00c6) (w 0x14c06180c9019a 0x1c42031c007001a 0x3d40868717016e 0x21145c4847b0062)) (q (w 0xb5c16c87131862 0x32406680dd0cb2 0x1fc07187b28063 0x34455084450b26) (w 0xc442281e915f6 0x1c74074824501ba 0x33406480c300c6 0xc6029800d000e)))))) (q (q (q (q (q (w 0x196416b80c902dd 0x170c12284f105b2 0x151c5ff850080c7 0x18e03180e918ca) (w 0x33463486c508d5 0x5840af80d1088e 0x91406e84f1108a 0x1d9c044873a80ff)) (q (w 0x36438b809f0e96 0x18c03f856f005e 0xb9426c84b08113 0x3943a887850e82) (w 0x18c03f80890e3a 0x3400380530062 0x1cfc612873c8063 0x1d3c612874c80a7))) (q (q (w 0x5fa029c053009a 0x1343a48063823a 0x107406d833880ff 0x22624183ef188a) (w 0x1b0c04480cd08d5 0xadc3d481630d42 0x1c6418289de8123 0x10e423a8a49082a)) (q (w 0x1c5c388802f01b2 0x292438c40918122 0x10e450c809f88ea 0xf4406c87170e22) (w 0x24615b8091005e 0x1c6460f84cf1715 0x292415b87a90b86 0x2de15b87a908c2)))) (q (q (q (w 0x19ca05ec02f02ad 0x11d438f81750de2 0x34638e81b10872 0x1c5c01780d90e22) (w 0xc40068091017a 0xdc3884031800e 0x1c5c0668031000e 0x4c38f400d801a)) (q (w 0x17c09881008063 0x40205ec12d0123 0x17e38c812d00be 0x2402f81310e31) (w 0x42206dc0850e3a 0x170c42f890503d6 0x48c29684e881c7 0x27dc1058b7f08c2))) (q (q (w 0x15c59e87b681cb 0x39434385090a96 0x1dd407187770636 0x17a02bc5c310be) (w 0x36c42f8057154e 0x2142e180c90186 0x281c0558c4a80af 0x2416c87190192)) (q (w 0x6616c801880bf 0x3e400680bf00ae 0x24202bc0070e22 0x1d4a042c12d0c96) (w 0x1c740048743009a 0x10e424c8085016e 0x24624c80b6810b 0x2c9c1308203175d))))) (q (q (q (q (w 0x118408187a91006 0x1c6418d8a4901ca 0x21442f825b0122 0x21600c84390b86) (w 0x308a043c0870ad9 0x307c0434085810a 0x1c42043c2b70f52 0x1c0068057010a)) (q (w 0x2405e877e810b 0x3343c180870ed6 0x1f9c34f8088810f 0x22b4556803302aa) (w 0x17c04340338b86 0x33401987830ed6 0x1c2c2b98b9a8067 0x3cc5bf89170846))) (q (q (w 0x643438acb01da 0x22b455684810152 0x170c42f871700f6 0x15c04287110066) (w 0x9c00cc00d000e 0x2940648cf08067 0x241409681eb1142 0x17e0c38c1080af)) (q (w 0x3640a3807f0e1d 0x192c3d382bb005e 0x1fe01780d90872 0x1fc38c80090e39) (w 0xcc388802f01b2 0x1fe003800d0032 0x3421c825b013d 0x64019802f01b2)))) (q (q (q (w 0x1fe003871100fe 0x1dfa042c2b70069 0x1222010c2b70042 0x243c183870226) (w 0x1c17380850042 0x100c03f8033001a 0x184c10040218e1e 0x44406481911816)) (q (w 0x15ac38b86f300c2 0xd415680210bfe 0x4b4061820b0e3e 0x1fc0198019001a) (w 0x1c64003871d0806 0x29d2010c71d0012 0x8438840358026 0x640198035000e))) (q (q (w 0x63c0f4863a8043 0x1dfc18d80f301ca 0x85400f8923007a 0x100c02b805f056e) (w 0xcc00c807f006a 0x7e003800d0042 0x28a4076849d0f49 0x15cc2f2403d84c6)) (q (w 0x4ac076808300ea 0x17c653807b007a 0x1c6c03d803d0256 0xc6c06180f301ca) (w 0x1ec01e8123184e 0x100c02b87170e32 0x1fc01a8021000e 0xd600680330032))))))) (q (q (q (q (q (q (w 0x1b4401c81a10845 0x6440c682031226 0x30c13080ed01e6 0x51c159807b0192) (w 0x7c38b803500be 0xcc00c807f0042 0x1e0038711001a 0x310c1d183fd1949)) (q (w 0x287a006c4370b76 0xb4c38640198bde 0xf242498018803f 0x1c7a00cc5fd041e) (w 0x7c38740218b6a 0xd600381d48067 0x15741ea8c3b0376 0x16ec26389bd11ee))) (q (q (w 0x245c5584039800e 0x37419782d118fa 0x50c3e68050807b 0x1460038cb30b6a) (w 0x10e42898ab706f1 0x15e00384c70636 0xcbc07a801b0095 0x3a025c06718e2)) (q (w 0x22dc007405f8c12 0xe5c52981810f8e 0xa1c03e8143073a 0xbd42d085bb098e) (w 0x69c2ea4061800e 0x1ee003868a80eb 0x139203fcaa70e21 0x2a3c1bc4083917a)))) (q (q (q (w 0xc6c15287af0872 0x6542734085800e 0x1c2d0828700fa 0x22627d8ab0810f) (w 0x246003814b1095 0x180408f82c700e9 0x2a9c3b24075800e 0x2a605d80a58ef6)) (q (w 0x2ae3af89531291 0x2ac04b852d1291 0x151c45c82d705b2 0x1d2a04bc0070b42) (w 0x2a9c3b182d300c2 0x1d741528a2e8157 0x168426580970156 0x9c00380a90ade))) (q (q (w 0x3f40b5805e812f 0xbd411c8be50346 0x1684138827b173a 0x17e276871d000e) (w 0x1d54054c2f50ac5 0x168401c82d30157 0x1d5a01cc00700be 0xe43c682d300c2)) (q (w 0x2a43a7403980be 0x168401c805f85a6 0x28ea01cc027000e 0x25cc003866d16ba) (w 0x151c0e582d305ae 0x2aa05bc3b516aa 0x18438740ab800e 0x100c05b82d30156))))) (q (q (q (q (w 0x1c5c003856f0b42 0xe42d0805f012e 0x44c063405f800e 0x2a600380a880c3) (w 0x5c405480610055 0x168404b803900be 0x6e428c402b800e 0x17e38b803981ba)) (q (w 0x1aa2030c0bb0e39 0x3d400880590242 0x37448b803d0226 0xcbc0448c7c80b3) (w 0x1d643ab80510eaa 0x17c02c80dd122e 0x54464682788113 0x168413d82390346))) (q (q (w 0x25e00382f501ba 0x168403080a90111 0x1e02044c0070056 0x243af80511906) (w 0x17c04487850f06 0xafc56d40518056 0x37424080951026 0x1a943958c6080bf)) (q (w 0x245c08982d1111e 0x2a4387408981ba 0x14401585a10112 0x1d72015c717000e) (w 0x3c4015405199a2 0x2ec0428764812b 0x1c7c00c871a816f 0xb4c641827b017b)))) (q (q (q (w 0x6ea05fc499016e 0x9b2023c52b008e 0x226c007804704a6 0x4f42968b4f055a) (w 0x31fc3aa807d0286 0x1d52023c0070b42 0x1d6400c85fd18ce 0x9ec04b80bf008e)) (q (w 0xac04a871d016e 0x11e16980268033 0x11c66880a90e9d 0x2f6a04ac0070b42) (w 0x1684263807d010e 0x11d43ed871b000e 0x1c4464180dd16ee 0x2542b7808505a6))) (q (q (w 0x30b414940978932 0x2fe054874a816f 0xfbc5f78b1100b5 0xcbc3ce88b51502) (w 0x1c417a86f88187 0x74c0b981a5007e 0x15041ff88a5036e 0xe741cb889b060a)) (q (w 0x131c143807d010e 0xfe003856f0b42 0xfc20180c30155 0x25406e8097017e) (w 0xac24c8019010a 0x28a00cc0070b42 0x19c015c0f504ee 0x146028875e807f)))))) (q (q (q (q (q (w 0x184c1268bd5157d 0x19c33080718d3e 0xb340088c0b1116 0x1f606e80f505a2) (w 0x1c74042c2d301bd 0x21e03e81130176 0x1e142da85550445 0x2f404ac0070a22)) (q (w 0x44c637851105a6 0x1c740438b3100fa 0x11c03e8113010a 0x1c01f40478032) (w 0x3540df8372807f 0x1f603386bd164a 0x18401f81110e36 0x2f4418940878996))) (q (q (w 0x2645b7801d013a 0x56c35e8b2500fa 0x1de203ec00700ce 0x21c38b807d19a2) (w 0x132c2018061007e 0x132c015407d804e 0xae003806100ce 0x41401a80fb02f1)) (q (w 0x26f41638a950092 0x23dc26385110122 0x43438780070b76 0x1c7403e802b0e2a) (w 0x12603f87148057 0x199a030c0070551 0xa7c030896b05ae 0x112c0338041076a)))) (q (q (q (w 0x11c02487150056 0x1ca015c0270032 0x2c442e1880300b6 0x311420184cb0072) (w 0x305462e404981ba 0x1ce06e808b1026 0x1f63af8513016d 0x1f402bc0570e21)) (q (w 0x124039856f0e36 0x1f644880dd188a 0x3d45cf83b50cf5 0x12403e806700ca) (w 0x3740238019188a 0x2aa456d40498056 0x17fc3b1815b161a 0x240e1874b0742))) (q (q (w 0x37420b84cb0e3a 0x301401085048013 0x144426386531396 0x126421e871b0e3a) (w 0x245988357082e 0xac00c80470092 0x25403b871e8043 0x1c6c1ab871d082e)) (q (w 0x6401080091662 0x26024802b008e 0x152402e820d0335 0x8606e815b161a) (w 0x1fb40ee839b0215 0x131c18d851309c6 0x250c163871100bb 0x2074010871b0e1e))))) (q (q (q (q (w 0x242b7802b0032 0x8600380470092 0x93403bc0071371 0x1e0203ec15b1126) (w 0x1d8c3c7875500c6 0x174480839280c7 0x1d4461382c70246 0x15c003856f0ebe)) (q (w 0x15bc201807d00c6 0x12401580470042 0x2b32010c0190012 0x100c48b890f0036) (w 0x1c5c00dc06701ba 0x6401580090042 0x1d437940578996 0x15c38d870f0e3e))) (q (q (w 0x840328b310092 0x64023802b0012 0x196c29487e68013 0x1294456896b08ca) (w 0x1c3200cc481155a 0x27ac00c40218012 0x71c66540198902 0x1de43a7802b9172)) (q (w 0x146828aa70eea 0x1d2a023c007085e 0x11c3b180510056 0xae003842f000a) (w 0xac0568aa70e29 0xae03d80bb014a 0x2cc31786391311 0xb5416780f50cc2)))) (q (q (q (w 0x1c03380a11116 0x10bc201870f008f 0x9c003802b00f6 0x1c72015c0090042) (w 0x1ec01580bb02ba 0x2d3a024c0070042 0xf4438e405793b2 0x34143c1405d8e36)) (q (w 0xac41a740638eca 0x18c10a8923055a 0x222c02480bb00ba 0x1ec12880050142) (w 0x1c01580090042 0x1c010842f0e1e 0x284025871a8013 0x10bc3874049800e))) (q (q (w 0x14024804b800e 0xac00484cb0806 0x16003802100f6 0x1c0cb81e31005) (w 0x8600287128013 0x6ac0e781d90105 0x82015c0070b42 0x16c675404988d2)) (q (w 0x842e18c8f00b7 0xc2024c0070092 0x1c340248031800a 0x176003822e8093) (w 0x1c2e1805b0f51 0x1bba031c46900b7 0x1bc12981ab0056 0x1684163809b04ce))))))))) (q (q (q (q (q (q (q (w 0xae00382f5054a 0x2d9203ac00704dd 0x1c135407d860a 0x20e003826880ff) (w 0x9b2043c00714cd 0x1c099408b800e 0x25600382508123 0x4da04bc00704a5)) (q (w 0x1c41d4099800e 0x276003865e8137 0x25fa052c007126d 0x1c00140ab800e) (w 0x2ce00389b48007 0x2ea205bc00711a5 0x1c54440bb800e 0x2fe0038bb6817b))) (q (q (w 0x2562061c0070f7d 0x1c3e340c7800e 0x3360038cea8193 0x50206dc0071a31) (w 0x1c21740df800e 0x39600389bc81c7 0x2232074c007058d 0x1c1ce40eb800e)) (q (w 0x3be00385a081db 0x1612079c00705e9 0x1c09f40f7800e 0x28600380a081f3) (w 0x4e207dc0070515 0x1c01240fd800e 0x40600386cc804b 0x206a081c0070a4d)))) (q (q (q (w 0x1c0734105800e 0x426003831081cf 0x28a036c00700d9 0x1c0ae40a3800e) (w 0x43e0248716800f 0xbfc44381fd031d 0x180c08e80e90ad6 0x466091808a8223)) (q (w 0x15e16b80cd00ad 0x78414c81c5018d 0x5440be8b4f031a 0x37c58f85070a5a) (w 0x16ec28884c7000a 0xa60028028818f 0x17438740438086 0xb9425f405d8086))) (q (q (w 0x180c03080df88c2 0xb64387843707b2 0x10c0878049004e 0x6fc02b411f882e) (w 0x19c35e8b2501aa 0x15c088874a80af 0x10c08784cb02b6 0x121202bc05d023e)) (q (w 0xd41c68d1100fa 0x15142ac87b70376 0x23dc2dd8067018e 0x1d543a584c701ca) (w 0x133201ac4170092 0x184088846702b2 0x15c010803505b2 0x43c021805d023e))))) (q (q (q (q (w 0x1c740148417004e 0x12143f387b6806b 0xd4386404388ce 0x15e0748082806b) (w 0x1760ad80a318bd 0x242308a650971 0x179c00286070e9a 0x151c3db847b0056)) (q (w 0x43c21b80350ade 0x2607782a505a6 0xb4c004802b0ea9 0x1b04353846a8013) (w 0x14cc30b80cd00c2 0x1edc16b80491292 0xae01a82d90a8e 0x1c443328cc519ad))) (q (q (w 0x151c16b89490a66 0xd4169802b05b2 0x1d32004c71b0012 0x1416988031626) (w 0x14b41cb8541037a 0xa1c08484e501da 0x15bc0778009098e 0x343884005806a)) (q (w 0x191408b802c8013 0x8341018664801b 0x167413a80f48057 0x1aa432185c9022e) (w 0x1994093861307da 0x2d14437815902a6 0xb600680670056 0x14265805d0e35)))) (q (q (q (w 0x1abc016405d806a 0x2402e400d801a 0xd42b7810f0bce 0x1674139818e8013) (w 0x190432286ad0056 0x1040308117088a 0xb5c34182d70b86 0x194033803f0082)) (q (w 0x1416980490996 0x2401a805d09da 0xb5c062800c8057 0x13b4004802b00ca) (w 0x1402484cb00ba 0xc401482d3006a 0x2603d80058e1a 0x199466b82e918d5))) (q (q (w 0x32c330864d0132 0x222c2e184cb011a 0x28401082d5059e 0x335a006c009000a) (w 0x264006821518d6 0x32c33086650c9a 0x132c44582cf05aa 0x2400280210142)) (q (w 0xbc01040098062 0x26004870e801b 0x2404380b70049 0x3400280950e2a) (w 0xb5422a8b8a800b 0x1c642e182cf099e 0x3a004c0050142 0x3e403f400d8202)))))) (q (q (q (q (q (w 0x2600480328043 0x39c010800b001d 0x2e2df809501f6 0x2a004c0090e2d) (w 0x243a8874f0006 0x1c62004c0050066 0x3cc3994021800a 0x36064800c804b)) (q (w 0x96037816b0049 0x9423080bb0e39 0x3f40dd87190d7e 0x3e40078083012e) (w 0x3cc07480c90152 0x160c0d44025800a 0x8c4035808f0c0a 0x1c4402786f31286))) (q (q (w 0x3c110816b004a 0x3f407c80970376 0x3a406480830186 0xfd407985e70152) (w 0x3e401d800e804b 0x1c4a014c0e701e6 0xc38b8009004a 0x960318717000a)) (q (w 0x3a4386802900e9 0x38c386402981e6 0x2401280288057 0x1400140098e2e) (w 0x31449e40258e2e 0x191c49781171652 0x94004402d870a 0x119449a40098e2a)))) (q (q (q (w 0x28d425380190a3a 0x1c3c00484810226 0x222c0834019973a 0x1c3c0898009115a) (w 0x26c0a740198032 0x3e42d88918804b 0x1407980a900ae 0xe40044031887a)) (q (w 0x346a00cc0190056 0x14bc24089551316 0x245ce80210057 0xd5c02f40358032) (w 0x105c01880090032 0x1ca018c009006a 0x120400d80db08ca 0x225407f40398faa))) (q (q (w 0x120420f88030b2e 0xc416b80390a5e 0xc6004801901ba 0xac00280e30e85) (w 0xd400c80090062 0x2638b80091846 0x25c42ce83ef0dd1 0x6630c809d025e)) (q (w 0x2afc07a80670671 0x1c2015cc0b01ae 0xc606e81890022 0x141fa83e5124d) (w 0xe605c8008806b 0x1c445b382d50c79 0xee16785c3099e 0x311a01fc24f19ad))))) (q (q (q (q (w 0xd0c3da88830b5a 0x10621b8517019e 0x1994020803f0e35 0x1c3405082cf05aa) (w 0x170c26780090072 0x240788712807f 0x8401f803b0083 0x37c02d403b85a6)) (q (w 0x10dc24c870f0c06 0xfe01d800907b2 0x130c44a82d70e5d 0x12402180608093) (w 0x12643888b6705b2 0xfc02080210012 0x2c39c403f8076 0x10e1ab80528083))) (q (q (w 0x207a014c0290081 0x103c18284ab11e2 0x43407a80d310d6 0x19c1fa843317e2) (w 0xa438786030e26 0xec0048043015e 0x3cc14d4029807e 0x10e01d870e8083)) (q (w 0x10c020c0410011 0x241ab80b08093 0x153c2798110809f 0x19d437284850f6e) (w 0x2bc1838b67103e 0x170c0218049009e 0x8400484990052 0xa638a803f0076)))) (q (q (q (w 0xee04a80fb0701 0x34ba014c0290e39 0xfe4bc89b115de 0x1672021c11b00a9) (w 0x19841f78acb013a 0x130c16a863d15ea 0xcc01d82cf0e36 0x170c26782d305ce)) (q (w 0xca01dc0210052 0xc2c46440418082 0x155c1978791021a 0x24387804d017e) (w 0x8426182710052 0x180c2de81048093 0x24024870f0e36 0x6201dc03b0082))) (q (q (w 0x842618af51596 0x199433080290b86 0xac36880768033 0xbc33386a30032) (w 0xb5416780291816 0x842e184cf0142 0x16c43b6401985a6 0xb9c00c80328057)) (q (w 0x75c0a740198076 0x16c4020c06d0116 0x3a4567810b0eda 0x1424c82e508ea) (w 0x292019c0330012 0x1c6c04388a90582 0xcc04a80490e1e 0x14020810a8067))))))) (q (q (q (q (q (q (w 0x6401987128083 0x6601d8029005e 0x96002802500fd 0x15a00cc0190e39) (w 0x1407484750056 0xfa45ef80368053 0x2054010852f19b6 0x170c00c8009059e)) (q (w 0x2e005801e8057 0x11c019c0510eb5 0xb54015802117e6 0x85417881c70562) (w 0x6400484990016 0x1c5400f82710142 0x242015c70f0017 0x20a01bc6170c92))) (q (q (w 0x306c010403b812a 0x3362023c0190a8e 0x33c01f848f01ee 0x16ec17783430102) (w 0x10dc00c856f0bce 0xfe079871b0012 0x1c42024c13b0011 0xfc079804901d6)) (q (w 0x642978b4f055a 0xae023802b0042 0x12645a180cb0059 0x64297800b0012) (w 0x4a41068190805b 0xe40198067019a 0x25540048499005a 0x1c3400c802b0042)))) (q (q (q (w 0xab4052870e8057 0x2c010852f169e 0xd1a005c02b0032 0x3cc006802905de) (w 0x10e43b6400d823a 0x2e00587148053 0x5400080171359 0x15f446b83bd061e)) (q (w 0x1a6435d862905d2 0x1cac3328597195a 0xbc24c88a109ae 0x27c415c82b10012) (w 0x600c800b0a5e 0xab4000812300e9 0x3ec010852f169e 0x600f80a10032))) (q (q (w 0x198432b81191841 0xab415882d507a2 0x410a81c705e2 0x7c13880950142) (w 0x1a0a000c00b0032 0x27c4004802f0932 0xa6400c800b0a5e 0x14bc5a780dd188a)) (q (w 0x1d1200ac00b0032 0x5439c8cbb001a 0xab44a485450a8e 0x24010852f169e) (w 0x400584170032 0x5600a8020801b 0x1042d88029081d 0x1ce465d8017823a))))) (q (q (q (q (w 0x336c1568461002a 0x24006802112aa 0x400584170032 0x3ec01d400b800a) (w 0x842978b4f055a 0x2a7a006c00b0032 0x104045811b0246 0x25400c800901c6)) (q (w 0x2554156800b0002 0x340108cdb08c2 0x11d400b40018032 0x9a004c00501d2) (w 0x438f400b8002 0x25ac0c9863c801b 0x28345c7401588ca 0xb346778015094a))) (q (q (w 0x25ac6574015822a 0x5403486230c42 0x33bc07a8011007a 0x224c06e81130112) (w 0x34438b40158002 0x2c4200bc001002a 0x205400cc5e50b8a 0x14bc15080370572)) (q (w 0x25443318a47003a 0xbc26180170a5e 0x546418711002a 0xbc06c870d0002) (w 0x56000800b0042 0x16e407d809502d1 0x25400680b3002f 0x2ca00ac01501f6)))) (q (q (q (w 0x5e00b80fb012a 0x76000808900b1 0x1da427a887b001d 0x3e14489cb0f9e) (w 0x108c0a8832d1505 0x3743dc847b15b6 0x2afc15f824c803f 0x3d40088b870156)) (q (w 0x3a013c0dd0226 0xbbc01387170872 0xd5c00984030e36 0x3400580150e1a) (w 0x2b6c3d88422801f 0x37416187b908f6 0x7600e80268053 0x30ac3658b7b090d))) (q (q (w 0x37442180110242 0x2272013c0010a5e 0x14bc01382eb0032 0x1c4400287190e3a) (w 0x100c38d8029003a 0x3c00680150026 0x1e3a007c70d0016 0x541c08001002e)) (q (w 0x1c3c00780fb012a 0x17fc0748102801f 0x1c74006800f0472 0x48c37180ba802b) (w 0x3cc02b80a90b62 0x5406c800f0042 0x319c3c3400f8002 0x2fb200ac0050e86)))))) (q (q (q (q (q (w 0x18b44a882f70b32 0x79a00bc0010a5e 0x100c009401983de 0x66a007c00d001e) (w 0x3c000815b172a 0x962d88024803b 0xb44018888b0cc1 0x3c0018113059a)) (q (w 0x32f400e4027800a 0x2f5c58684ef0e32 0x145c00ec71b02b6 0x14007800301ba) (w 0xa400f801c8053 0x374013870f0bfe 0x1c34002800f0006 0x7638e8717001a))) (q (q (w 0x34c04a815114e1 0x35c0898c0b00ee 0x7e002800f0006 0x171c31e4027801a) (w 0x222c2618cef0b3a 0x2afc38c8b21001e 0x4405583f1016a 0x44c60580271416)) (q (w 0x7400780050006 0x1c5c00e80e30e1e 0x1bc463140118e22 0x10e423a8abb0362) (w 0x1c4438e800d0022 0x252a008c00101b2 0x8c0078383014e 0x3d200ec00d0022)))) (q (q (q (w 0x2840088067003e 0x740068717001e 0x1ad407489aa803b 0x2cc44a5871b021a) (w 0x8c387870d0706 0x440118715001e 0x74025801d001a 0x221c0c7401d8e3a)) (q (w 0x6ec40681fd077e 0x11ec597815102ee 0x17dc1c685a70ba2 0x2542aa85811786) (w 0x7e00780c10bfa 0x5ec011c0430719 0x327423a89a507be 0x37407a800f021a))) (q (q (w 0x1c34007835700ce 0x16dc01a40278016 0x362014c4330922 0x740068011004e) (w 0x1f7438c40278002 0x7c00280010e36 0x3400883570016 0x1c6a00fc01d004e)) (q (w 0x54007870d1646 0x274c01140158bfa 0x17f42c580c1193e 0x3d4007858117f6) (w 0xd5c01480670706 0xa438a800f002a 0x4400680d906ae 0x30f200ac001003a))))) (q (q (q (q (w 0x19c38780bf017a 0x7c00a800d001e 0x4638e801d0022 0x3c00280070005) (w 0x540428170802b 0x1e200ac001001e 0x3c00a8741000e 0xc0b840158002)) (q (w 0xe000800f000a 0x1c0e380450efd 0x284491829904e2 0x14000800f0006) (w 0x1c32003c011002a 0x4424c800b010a 0x27a00ac007001e 0xa6431d81ed192e))) (q (q (w 0x3c10a888b05e2 0x9c400880070002 0x24a00ec0150142 0x2b4042873b038e) (w 0x126400e87610c2a 0x4008856f000e 0x406c8005001e 0x6441568118800f)) (q (w 0x854007806705e2 0x5400780a1012a 0x1c3c003c011000e 0x3c4f988c6802b) (w 0x61419187bc803b 0x7410682030336 0x37448b8007002e 0x1c5c000800f0022)))) (q (q (q (w 0x5e38680210006 0x5c00ac0e30029 0x4400d8742802f 0x4002800f01b2) (w 0x6c29787e48037 0x3841da882d065e 0x6e000800f0022 0x3744bb8ba11855)) (q (w 0x6c3bf87410a5e 0x400b80030022 0xe00a8005001e 0x10e43b480251575) (w 0x24007874b052a 0x400180d9000e 0x243a94017801e 0x2ea002c005001e))) (q (q (w 0xa5406e89770032 0x5c00584990e72 0x36400180050a5e 0x40078011000e) (w 0x400180d90012 0x62018015001e 0x80130019 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h38 h39 h44 h52 h58 h59 h60 h62 h64 h76 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1188,(R Z2112 u97 97),Z3300⟩,⟨(R u78 Z284 78),(R Z1390 u95 95),Z2388,Z3603⟩,⟨(R u78 (R Z718 u74 74) 78),(R Z1657 u95 95),Z2630,Z3909⟩,⟨(R Z988 u81 81),Z1869,Z2888,Z4134⟩⟩,⟨⟨(R u65 Z64 65),Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3353⟩,⟨Z395,(R u21 Z1464 21),Z2450,Z3649⟩,⟨(R (R Z828 u76 76) u79 79),Z1755,Z2689,Z4019⟩,⟨Z1036,(R u101 Z1985 101),(R u121 Z2936 121),Z1036⟩⟩,⟨⟨(R u65 Z118 65),Z1231,Z2276,Z3470⟩,⟨(R Z455 u74 74),(R u78 Z1529 78),Z2488,Z3742⟩,⟨Z924,Z1798,(R (R Z2803 u117 117) u126 126),Z4056⟩,⟨(R u21 Z1078 21),(R (R Z2035 u38 38) u39 39),Z3105,(R u21 Z1078 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u10 Z1305 10),Z2329,Z3521⟩,⟨Z532,(R u31 (R Z1577 u15 15) 31),Z2583,Z3817⟩,⟨Z956,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2850,Z4106⟩,⟨Z1129,Z2058,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1193,Z2144,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u78 Z293 78),Z1421,(R (R Z2408 u15 15) u39 39),Z3609⟩,⟨(R u78 (R Z722 u74 74) 78),Z1727,Z2643,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1001,(R u101 Z1891 101),Z2908,Z4144⟩⟩,⟨⟨(R u65 Z71 65),Z1218,Z2218,Z3388⟩,⟨Z402,(R u85 Z1493 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨Z896,(R Z1761 u97 97),(R Z2698 u124 124),Z4025⟩,⟨Z1040,(R u101 Z1996 101),(R u121 Z2940 121),Z1040⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),(R u37 Z2287 37),Z3488⟩,⟨(R u12 (R u10 Z473 10) 12),(R u78 Z1540 78),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3752⟩,⟨Z928,Z1808,Z2813,Z4064⟩,⟨(R u21 Z1083 21),Z2045,(R u57 Z3117 57),(R u21 Z1083 21)⟩⟩,⟨⟨Z164,(R (R Z1337 u74 74) u122 122),(R u62 Z2341 62),Z3545⟩,⟨(R (R Z559 u76 76) u79 79),(R u31 Z1608 31),(R Z2592 u122 122),Z3823⟩,⟨Z967,Z1846,(R Z2855 u117 117),Z4114⟩,⟨(R u31 (R u21 Z1140 21) 31),(R u57 Z2067 57),(R u31 Z3231 31),(R u31 (R u21 Z1140 21) 31)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1197,(R (R Z2167 u74 74) u122 122),Z3319⟩,⟨Z333,(R (R Z1443 u76 76) u124 124),Z2414,Z3613⟩,⟨(R u12 Z795 12),(R (R Z1735 u33 33) u38 38),Z2674,(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u57 Z2923 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),Z1222,Z2222,Z3418⟩,⟨Z406,(R u62 Z1504 62),Z2478,Z3689⟩,⟨Z901,Z1774,Z2766,Z4035⟩,⟨(R u21 Z1050 21),Z2009,(R u121 Z2944 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R u101 Z2310 101),Z3496⟩,⟨(R (R u10 Z484 10) u14 14),(R u31 Z1558 31),Z2551,Z3757⟩,⟨Z936,(R Z1814 u97 97),(R (R Z2830 u39 39) u53 53),Z4070⟩,⟨(R u85 Z1105 85),Z2049,(R u121 Z3144 121),(R u85 Z1105 85)⟩⟩,⟨⟨Z179,Z1341,(R u78 Z2362 78),Z3553⟩,⟨(R u12 Z570 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2610,Z3868⟩,⟨Z971,Z1854,Z2862,Z4120⟩,⟨(R u85 Z1158 85),(R u57 Z2080 57),Z3258,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1202,Z2181,Z3325⟩,⟨Z373,(R u31 (R u21 Z1449 21) 31),Z2435,Z3641⟩,⟨(R u78 Z817 78),Z1751,Z2680,(R (R Z3973 u15 15) u79 79)⟩,⟨Z1026,(R u101 Z1938 101),(R u57 Z2927 57),Z1026⟩⟩,⟨⟨(R u1 Z104 1),Z1226,Z2260,Z3425⟩,⟨(R u65 Z443 65),(R u62 Z1515 62),Z2484,Z3694⟩,⟨Z920,(R (R Z1788 u33 33) u39 39),Z2791,Z4050⟩,⟨(R u85 Z1066 85),Z2030,(R u121 Z3038 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z150 12),(R u121 Z1277 121),(R u101 Z2317 101),Z3505⟩,⟨(R u12 Z520 12),(R u31 Z1571 31),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3774⟩,⟨Z944,Z1819,Z2839,Z4078⟩,⟨(R u85 Z1109 85),Z2054,(R u62 Z3168 62),(R u85 Z1109 85)⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3598⟩,⟨(R u78 Z650 78),(R Z1653 u95 95),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3903⟩,⟨Z981,Z1865,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4126⟩,⟨(R u85 Z1171 85),(R u121 Z2100 121),(R Z3262 u95 95),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1189,Z2117,Z3310⟩,⟨(R u78 Z287 78),Z1391,Z2394,Z3604⟩,⟨(R u78 (R Z719 u74 74) 78),Z1658,Z2639,Z3910⟩,⟨Z989,Z1870,Z2902,Z4137⟩⟩,⟨⟨(R u65 Z65 65),Z1215,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359⟩,⟨Z396,(R u85 Z1481 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨Z883,Z1757,Z2692,Z4022⟩,⟨Z1037,(R u101 Z1987 101),(R u121 Z2937 121),Z1037⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R u37 Z2278 37),Z3471⟩,⟨(R u12 (R u10 Z462 10) 12),(R u78 Z1532 78),(R u57 Z2490 57),Z3747⟩,⟨Z925,Z1799,(R (R Z2804 u117 117) u126 126),Z4057⟩,⟨(R u21 Z1080 21),Z2042,(R u62 (R u57 Z3106 57) 62),(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3522⟩,⟨(R Z538 u15 15),(R u31 (R Z1578 u15 15) 31),(R Z2588 u122 122),Z3818⟩,⟨(R Z957 u17 17),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2851,Z4107⟩,⟨(R u21 Z1130 21),Z2062,(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1194,Z2154,(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z296 u69 69),Z1422,Z2409,Z3610⟩,⟨(R u78 (R Z723 u74 74) 78),Z1728,Z2644,(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2909,Z4147⟩⟩,⟨⟨(R Z87 u74 74),Z1219,Z2219,Z3412⟩,⟨Z403,(R Z1496 u95 95),Z2465,Z3666⟩,⟨Z897,(R Z1762 u97 97),(R Z2699 u124 124),Z4027⟩,⟨Z1041,(R u101 Z1997 101),(R u121 Z2941 121),Z1041⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1248 57),(R u37 Z2290 37),Z3489⟩,⟨(R u12 (R u10 Z474 10) 12),(R u78 Z1543 78),Z2541,Z3753⟩,⟨Z929,Z1809,Z2815,Z4067⟩,⟨(R u21 Z1085 21),Z2046,(R u57 Z3118 57),(R u21 Z1085 21)⟩⟩,⟨⟨Z173,(R (R Z1338 u74 74) u122 122),(R (R Z2351 u14 14) u38 38),Z3546⟩,⟨(R (R Z560 u76 76) u79 79),(R u31 Z1609 31),(R Z2593 u122 122),Z3825⟩,⟨Z968,Z1849,(R Z2856 u117 117),Z4115⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1199,(R (R Z2168 u74 74) u122 122),Z3321⟩,⟨Z336,(R (R Z1444 u76 76) u124 124),Z2416,Z3632⟩,⟨(R u12 Z796 12),(R (R Z1737 u33 33) u38 38),Z2676,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1016,(R u101 Z1935 101),(R u57 Z2924 57),Z1016⟩⟩,⟨⟨(R u1 Z92 1),Z1223,Z2250,Z3420⟩,⟨(R u10 (R u1 Z408 1) 10),(R u62 Z1507 62),Z2479,Z3690⟩,⟨(R Z904 u17 17),Z1775,(R u62 Z2768 62),Z4039⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,(R (R u121 Z2945 121) u122 122),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1268 121),(R u101 Z2311 101),Z3498⟩,⟨Z512,(R u31 Z1560 31),Z2560,Z3765⟩,⟨Z941,(R Z1815 u97 97),(R (R Z2832 u39 39) u53 53),Z4071⟩,⟨(R u85 Z1106 85),Z2051,(R u121 Z3150 121),(R u85 Z1106 85)⟩⟩,⟨⟨Z180,(R u31 Z1352 31),Z2366,Z3555⟩,⟨(R u12 (R u10 Z576 10) 12),Z1649,Z2613,(R (R Z3897 u15 15) u79 79)⟩,⟨Z972,Z1855,Z2863,Z4123⟩,⟨(R u85 Z1159 85),(R Z2086 u33 33),(R Z3259 u95 95),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1203,Z2188,Z3326⟩,⟨(R Z374 u136 136),(R u21 Z1452 21),Z2437,Z3642⟩,⟨(R u78 Z818 78),Z1752,Z2683,(R (R Z3974 u15 15) u79 79)⟩,⟨Z1027,(R u101 Z1939 101),(R u57 Z2928 57),Z1027⟩⟩,⟨⟨(R u65 Z115 65),Z1227,(R (R Z2273 u76 76) u124 124),Z3427⟩,⟨(R u65 Z447 65),(R u62 Z1518 62),Z2485,Z3696⟩,⟨Z921,(R (R Z1791 u33 33) u39 39),Z2792,Z4053⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2031,(R u121 Z3039 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z151,(R Z1282 u81 81),(R u101 Z2320 101),Z3506⟩,⟨(R u12 Z521 12),(R u31 (R Z1574 u15 15) 31),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3810⟩,⟨Z945,Z1825,Z2840,Z4103⟩,⟨(R u85 Z1111 85),Z2055,(R u62 Z3178 62),(R u85 Z1111 85)⟩⟩,⟨⟨(R Z192 u76 76),Z1375,Z2382,Z3599⟩,⟨(R u78 Z651 78),(R Z1654 u95 95),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3906⟩,⟨Z982,Z1866,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4129⟩,⟨(R Z1180 u95 95),(R u121 Z2102 121),(R Z3263 u95 95),(R Z1180 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1191,(R u10 Z2135 10),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u78 Z288 78),(R Z1392 u95 95),(R (R Z2404 u15 15) u39 39),Z3606⟩,⟨(R u78 (R Z720 u74 74) 78),Z1712,Z2641,Z3911⟩,⟨Z990,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),Z2906,Z4140⟩⟩,⟨⟨(R u65 Z67 65),Z1216,Z2205,Z3372⟩,⟨Z400,(R u85 Z1482 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨Z894,Z1758,(R Z2694 u124 124),Z4023⟩,⟨Z1038,(R u101 Z1988 101),(R u121 Z2938 121),Z1038⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1239 57),(R u37 Z2281 37),Z3473⟩,⟨(R u12 (R u10 Z463 10) 12),Z1537,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3749⟩,⟨Z926,Z1800,Z2806,Z4058⟩,⟨(R u21 Z1081 21),Z2043,(R u62 (R u57 Z3111 57) 62),(R u21 Z1081 21)⟩⟩,⟨⟨Z160,Z1325,(R u62 Z2332 62),Z3524⟩,⟨Z554,(R u31 (R Z1579 u15 15) 31),(R Z2589 u122 122),Z3820⟩,⟨(R Z959 u17 17),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2852,Z4110⟩,⟨(R u31 (R u21 Z1131 21) 31),Z2063,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u31 (R u21 Z1131 21) 31)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1195,(R Z2164 u122 122),Z3317⟩,⟨(R (R (R Z326 u5 5) u15 15) u39 39),Z1425,Z2411,Z3611⟩,⟨Z777,Z1732,Z2645,(R (R Z3965 u15 15) u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2910,Z4150⟩⟩,⟨⟨Z88,Z1220,Z2220,Z3413⟩,⟨Z404,Z1500,Z2468,Z3668⟩,⟨Z898,Z1765,Z2753,Z4030⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),(R u121 Z2942 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1251 57),(R Z2299 u173 173),Z3491⟩,⟨(R u12 (R u10 Z475 10) 12),(R u31 Z1554 31),Z2547,Z3755⟩,⟨(R Z930 u81 81),Z1811,Z2824,Z4068⟩,⟨(R u85 Z1103 85),Z2047,(R u57 Z3124 57),(R u85 Z1103 85)⟩⟩,⟨⟨Z174,(R (R Z1339 u74 74) u122 122),Z2356,Z3547⟩,⟨(R u12 (R u10 Z566 10) 12),(R u31 Z1614 31),Z2594,Z3854⟩,⟨Z969,Z1852,(R Z2858 u117 117),Z4116⟩,⟨(R u31 (R u21 Z1144 21) 31),(R u57 Z2074 57),Z3240,(R u31 (R u21 Z1144 21) 31)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1200,(R (R Z2169 u74 74) u122 122),Z3322⟩,⟨(R (R Z350 u69 69) u79 79),(R (R Z1445 u76 76) u124 124),Z2420,Z3635⟩,⟨Z797,Z1749,Z2677,(R (R Z3971 u15 15) u79 79)⟩,⟨Z1020,(R u101 Z1936 101),(R u57 Z2925 57),Z1020⟩⟩,⟨⟨(R u1 Z102 1),Z1224,Z2251,Z3422⟩,⟨(R u10 (R u1 Z414 1) 10),Z1511,Z2482,Z3691⟩,⟨(R Z906 u17 17),Z1785,(R u62 Z2771 62),Z4040⟩,⟨(R u85 Z1060 85),Z2028,(R u121 Z3036 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z148,(R u121 Z1271 121),(R u101 Z2313 101),Z3500⟩,⟨(R u12 Z515 12),(R u31 Z1562 31),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3767⟩,⟨Z942,(R Z1817 u97 97),Z2837,Z4072⟩,⟨(R u85 Z1107 85),Z2052,(R (R Z3155 u117 117) u126 126),(R u85 Z1107 85)⟩⟩,⟨⟨Z183,Z1355,(R u78 Z2368 78),Z3557⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1650,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3900⟩,⟨Z979,Z1857,Z2875,Z4124⟩,⟨(R u85 Z1167 85),(R u121 Z2093 121),(R Z3260 u95 95),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1205,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z376 u136 136),(R u21 Z1456 21),Z2439,Z3644⟩,⟨(R u78 Z819 78),Z1753,Z2685,(R (R Z3977 u15 15) u79 79)⟩,⟨Z1029,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1029⟩⟩,⟨⟨(R u65 Z116 65),Z1228,(R (R Z2274 u76 76) u124 124),Z3428⟩,⟨(R u65 Z449 65),(R Z1521 u14 14),Z2486,Z3697⟩,⟨Z922,Z1796,Z2795,Z4054⟩,⟨Z1076,(R (R Z2033 u38 38) u39 39),(R u121 Z3040 121),Z1076⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R u101 Z2322 101),Z3517⟩,⟨(R u12 Z522 12),(R u31 Z1575 31),Z2574,Z3813⟩,⟨Z946,Z1831,Z2841,Z4104⟩,⟨(R u85 Z1112 85),Z2056,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u85 Z1112 85)⟩⟩,⟨⟨(R Z193 u76 76),(R Z1388 u95 95),Z2383,Z3601⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1655 u95 95),Z2626,Z3907⟩,⟨(R Z983 u81 81),Z1867,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4132⟩,⟨Z1182,(R u121 Z2106 121),Z3298,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1192,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u78 Z291 78),(R Z1393 u95 95),(R (R Z2406 u15 15) u39 39),Z3608⟩,⟨(R u78 Z721 78),Z1726,Z2642,Z3914⟩,⟨Z995,(R u101 Z1889 101),Z2907,Z4141⟩⟩,⟨⟨(R u65 Z68 65),Z1217,Z2217,Z3384⟩,⟨Z401,(R u85 Z1490 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z895,(R Z1760 u97 97),(R Z2697 u124 124),Z4024⟩,⟨Z1039,(R u101 Z1995 101),(R u121 Z2939 121),Z1039⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),(R u37 Z2284 37),Z3475⟩,⟨(R u10 Z469 10),(R u78 Z1538 78),(R u121 Z2516 121),Z3750⟩,⟨Z927,Z1801,Z2811,Z4061⟩,⟨(R u21 Z1082 21),Z2044,(R u62 (R u57 Z3112 57) 62),(R u21 Z1082 21)⟩⟩,⟨⟨(R u12 Z161 12),(R Z1336 u122 122),(R u62 Z2335 62),Z3525⟩,⟨Z558,Z1606,(R Z2591 u122 122),Z3821⟩,⟨(R Z962 u17 17),Z1845,(R Z2853 u117 117),Z4113⟩,⟨(R u21 Z1133 21),Z2064,Z3211,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1196,(R (R Z2166 u74 74) u122 122),Z3318⟩,⟨Z332,Z1431,Z2413,Z3612⟩,⟨(R u12 Z794 12),(R (R Z1734 u33 33) u38 38),Z2646,(R (R Z3966 u15 15) u79 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z2911,Z4153⟩⟩,⟨⟨(R u1 Z90 1),Z1221,Z2221,Z3415⟩,⟨Z405,Z1501,Z2475,Z3670⟩,⟨Z899,Z1773,(R u62 Z2764 62),Z4034⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),(R u121 Z2943 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z139,(R Z1256 u17 17),(R u101 Z2307 101),Z3495⟩,⟨(R u10 Z479 10),(R u31 Z1557 31),Z2548,Z3756⟩,⟨(R Z932 u81 81),(R Z1813 u97 97),(R (R Z2829 u39 39) u53 53),Z4069⟩,⟨(R u85 Z1104 85),Z2048,(R u121 Z3143 121),(R u85 Z1104 85)⟩⟩,⟨⟨Z177,(R (R Z1340 u74 74) u122 122),(R u78 Z2359 78),Z3550⟩,⟨(R u12 (R u10 Z567 10) 12),Z1620,Z2606,Z3866⟩,⟨Z970,Z1853,Z2859,Z4117⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),Z3245,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1201,Z2170,Z3323⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1446 u76 76) u124 124),Z2425,Z3639⟩,⟨(R (R Z801 u14 14) u15 15),Z1750,Z2679,(R (R Z3972 u15 15) u79 79)⟩,⟨Z1022,(R u101 Z1937 101),(R u57 Z2926 57),Z1022⟩⟩,⟨⟨(R u1 Z103 1),Z1225,Z2254,Z3424⟩,⟨(R u10 (R u1 Z415 1) 10),(R u62 Z1513 62),Z2483,Z3692⟩,⟨(R Z908 u17 17),(R (R Z1787 u33 33) u39 39),(R (R Z2776 u38 38) u53 53),Z4041⟩,⟨(R u85 Z1062 85),Z2029,(R u121 Z3037 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1274 121),(R u101 Z2316 101),Z3501⟩,⟨(R u12 Z516 12),(R u31 Z1566 31),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩,⟨Z943,Z1818,Z2838,Z4075⟩,⟨(R u85 Z1108 85),Z2053,(R u62 Z3166 62),(R u85 Z1108 85)⟩⟩,⟨⟨Z186,(R u31 Z1358 31),(R u78 Z2370 78),Z3560⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1651,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3902⟩,⟨Z980,Z1859,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4125⟩,⟨(R u85 Z1168 85),(R u121 Z2096 121),(R Z3261 u95 95),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1206,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z384,(R u31 (R u21 Z1458 21) 31),Z2444,Z3645⟩,⟨Z823,Z1754,Z2686,(R (R Z3980 u15 15) u79 79)⟩,⟨Z1035,Z1957,(R u121 Z2935 121),Z1035⟩⟩,⟨⟨(R u65 Z117 65),Z1230,(R (R Z2275 u76 76) u124 124),Z3447⟩,⟨(R u65 Z450 65),Z1527,Z2487,Z3703⟩,⟨Z923,Z1797,Z2798,Z4055⟩,⟨(R u21 Z1077 21),(R (R Z2034 u38 38) u39 39),(R u121 Z3041 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u12 Z156 12),(R u10 Z1296 10),Z2325,Z3519⟩,⟨Z528,(R u31 (R Z1576 u15 15) 31),Z2580,Z3816⟩,⟨Z954,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2849,Z4105⟩,⟨Z1128,Z2057,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1128⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R Z1389 u95 95),Z2385,Z3602⟩,⟨(R u78 Z711 78),(R Z1656 u95 95),Z2627,Z3908⟩,⟨(R Z985 u81 81),Z1868,Z2887,Z4133⟩,⟨Z1187,(R u121 Z2109 121),Z3299,Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
